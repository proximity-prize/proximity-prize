import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x0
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2862 10710 2863 = ![4099816,7822448928,0,8202420473453136,17608546151385519708,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2862 10710 10711 = ![26564716,160280494740,0,168066083719114380,1223427326077203867720,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2862 10710 13573 = ![30660238,208052712063,3909176703,218158828684322652,1809688390337166669855,49767765682582209015,47462293181835,5595010692705]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2861 10706 2862 = ![4096953,7814255022,0,8193828552566139,17583956073806934294,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2861 10706 10706 = ![26542559,160074025284,0,167849585052213827,1221285862605924019746,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2861 10706 10707 = ![26545420,160104655150,0,167881702759863547,1221629714784021922066,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2861 10706 13567 = ![30638080,207825751430,3905078320,217920843485597707,1807045913782130562371,49697158388398723345,47394956743420,5587188249500]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2861 10706 13568 = ![30638081,207825764997,3905081181,217920857711611871,1807046106786464725359,49697199089025246549,47394995558607,5587196434821]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨3517,2862,1319,431,0,10710,22158,23700826411,238404600,663424765,663544969,5936200000000000000,true,134190141449,2,⟨true,871,10912553064,139,143,427942,8945116616,19855572528,0,0⟩,⟨true,871,10912553064,139,143,427942,8945116616,35239680529,0,0⟩,30660238,208052712063,3909176703,218158828684322652,1809688390337166669855,49767765682582209015,47462293181835,5595010692705,30638081,207825764997,3905081181,217920857711611871,1807046106786464725359,49697199089025246549,47394995558607,5587196434821,24915300985,85825821572266,24908899742,85792906615928,24892866042,85722133208681,24915300985,85825821572266,24876838065,85651400045570,51053095653,218644046921573,50992291511,218297146792509,32360598417,120241550013109,32296729080,119929194378820⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14231259900 2862 14226017025 2861 15919113415 (-2638) (-1776) (-2638) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5654990921297796137877) 20325853739158644 42540777192048042 21266611557971136 (-21039343822257382) 39403220364 (-2717022952280529) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5655984819650410298597) 20325852605549647 42541174821658330 21267010374075224 (-21038515721062692) 439405394750 (-2717167440284226) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5656543679873191345460) 20325708117545950 42541574569178662 21267410121595556 (-21038246596121028) 839152915082 (-2716878312742518) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11309981834071921435086) 40651707447679207 85081554319972730 42533223083886318 (-42078687612801264) 78806440728 (-5434045900465536) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11311969630777149756526) 40651705180461213 85082349579193306 42534020716094494 (-42077031410411884) 878810789500 (-5434334876472930) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11313087351222711850252) 40651416204453819 85083149074233970 42534820211135158 (-42076493160528556) 1678305830164 (-5433756621389514) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:278295036372761<=1000000000*t+2092939255*n₀+1046283803*n₁-1035102589*n₃-133680368*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x0
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x1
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2907 11860 2908 = ![4229686,8197131468,0,8595303030492366,18742058257988604063,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2907 11860 11860 = ![30257626,200374428696,0,210107574646237542,1688870797601650850043,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2907 11860 11861 = ![30260533,200408905716,0,210143726383260171,1689299557202739229983,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 2907 11860 14767 = ![34485857,254617698521,4096450165,266985703110085134,2420633740301057260584,57188339118173969421,54539110744531,5955211787631]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2907 11860 14768 = ![34485858,254617713288,4096453072,266985718594389252,2420633968957776171090,57188384131046040447,54539153672200,5955220238280]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2906 11856 2907 = ![4226778,8188677912,0,8586438847236444,18716290077263638809,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2906 11856 11857 = ![30239953,200204931412,0,209929844070357844,1687010739648706910734,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2906 11856 14763 = ![34462371,254358146967,4092227747,266713543890710346,2417348371823184260934,57110087104378086488,54464483725893,5947031557461]:= udB_t ufaAux1 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨3912,2907,1347,565,0,11860,23488,25101273891,242153100,653167294,653289388,5936200000000000000,true,155553764590,2,⟨true,884,11079094922,145,142,427943,9085460790,20162458560,0,0⟩,⟨true,884,11079094922,145,142,427943,9085460790,35783283178,0,0⟩,34485858,254617713288,4096453072,266985718594389252,2420633968957776171090,57188384131046040447,54539153672200,5955220238280,34462371,254358146967,4092227747,266713543890710346,2417348371823184260934,57110087104378086488,54464483725893,5947031557461,32066193240,119034659093011,32058033897,118990645443998,32039517312,118901703296711,32066193240,119034659093011,32021006540,118812806618710,62293967004,284923580402897,62224681127,284501081876613,43460631295,176928536047781,43383988706,176515292071014⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15484307025 2907 15479064150 2906 17203115327 (-2694) (-1564) (-2694) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6313219647070953564237) 22509439114897623 48369805002293452 24181127597578726 (-23756438988263400) 43824838968 (-2759789891938303) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6314216081512300317782) 22509437839789896 48370223713013750 24181547678526314 (-23755417526467458) 465275583684 (-2759941304364942) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6314802411520187534346) 22509286427363257 48370644884959100 24181968850471664 (-23755173015360358) 886447529034 (-2759638323174639) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12626439284476701522731) 45018878195332875 96739609930532190 48362255158135908 (-47512877940155332) 87649677936 (-5519579779651281) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12628432153359395029821) 45018875645117421 96740447351972786 48363095320031084 (-47510835016563448) 930551167368 (-5519882604504559) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12629604813375169462949) 45018572820264143 96741289695863486 48363937663921784 (-47510345994349248) 1772895058068 (-5519276642123953) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:280542096787445<=1000000000*t+2148867626*n₀+1074266110*n₁-1055398976*n₃-122612627*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x1
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x2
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2959 12895 2960 = ![4382280,8644777680,0,9064693433417160,20119087075469386620,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2959 12895 12896 = ![33787872,241757610744,0,253500938865277752,2211558747417760873044,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2959 12895 15854 = ![38165712,302530055984,4320198440,317225396996791712,3098403990988571872464,65118355964938485220,62101771978160,6392813094360]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2959 12895 15855 = ![38165712,302530055984,4320198440,317225396996791712,3098403990988571872464,65118355964938485220,62101771978160,6392813094360]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2958 12891 2959 = ![4379320,8636019040,0,9055509346858480,20091911363342252500,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2958 12891 12891 = ![33763142,241488118962,0,253218356571241606,2208239865100412548198,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2958 12891 12892 = ![33766100,241526250540,0,253258340386269553,2208755296459937812975,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2958 12891 15850 = ![38140982,302238675002,4315820600,316919862239243406,3094447978869818318858,65032004203194566860,62019420429920,6384177075320]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4269,2959,1375,1236,0,12895,24731,26525464543,246484700,641703495,641827773,5936200000000000000,true,177329620875,2,⟨true,900,10952383086,155,141,427944,9247638085,20197924019,0,0⟩,⟨true,900,10952383086,155,141,427944,9247638085,35773128164,0,0⟩,38165712,302530055984,4320198440,317225396996791712,3098403990988571872464,65118355964938485220,62101771978160,6392813094360,38140982,302238675002,4315820600,316919862239243406,3094447978869818318858,65032004203194566860,62019420429920,6384177075320,39570322925,156709775128060,39560349905,156653582334370,39539466593,156545769673645,39570322925,156709775128060,39518589198,156438007520432,73891922050,357938774742560,73814353448,357437741531057,69913866455,332370123692020,69810896438,331716909814057⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16624108050 2959 16618865175 2958 18374891079 (-2750) (-278) (-2750) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6907839155167691353896) 24474899060893160 53595600130830648 26794027328067714 (-26527775917089384) 48343402250 (-2809214460483400) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6908848024594661977884) 24474897649676826 53596042788057580 26794471530659734 (-26526083273528246) 494090921500 (-2809374145845600) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6909466585811240285564) 24474737964314626 53596488233277580 26794916975879734 (-26526038243066006) 939536141500 (-2809054613141120) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13815678299570963558164) 48949798083645338 107191200178139882 53588054614380638 (-53055551792838748) 96686804500 (-5618428916588960) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13817696038424904806140) 48949795261212670 107192085492593746 53588943019564678 (-53052166505716472) 988181843000 (-5618748287313360) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13818933160858061421500) 48949475890488270 107192976383033746 53589833910004678 (-53052076444791992) 1879072283000 (-5618109221904400) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:282310135286726<=1000000000*t+2189819046*n₀+1094755376*n₁-1083876827*n₃-114785941*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x2
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x3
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2934 12283 2935 = ![4308580,8427582480,0,8836948085174760,19447913498448353070,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2934 12283 12283 = ![31740286,217141719918,0,227689334513769666,1894049870742865630188,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2934 12283 12284 = ![31743220,217177758240,0,227727123392958105,1894514031545937226425,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2934 12283 15218 = ![36047398,274257614298,4211637684,287579625040002798,2690406400786238656818,60724091509651466274,57911070526032,6179524853460]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2933 12279 2934 = ![4305645,8418971190,0,8827918506068655,19421420713351041000,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2933 12279 12280 = ![31722136,216962512318,0,227501421944930158,1892019250765383116065,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2933 12279 15212 = ![36023380,273984820900,4207333506,287293580755935040,2686849349294268547480,60642180488556485337,57832954002444,6171105882270]:= udB_t ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2933 12279 15213 = ![36023380,273984820900,4207333506,287293580755935040,2686849349294268547480,60642180488556485337,57832954002444,6171105882270]:= udB_s ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4065,2934,1357,562,0,12283,24019,25677372303,244402200,647165087,647288315,5936200000000000000,true,164072667589,2,⟨true,893,11179218262,147,141,427944,9169657404,20346778514,0,0⟩,⟨true,893,11179218262,147,141,427944,9169657404,36109825878,0,0⟩,36047398,274257614298,4211637684,287579625040002798,2690406400786238656818,60724091509651466274,57911070526032,6179524853460,36023380,273984820900,4207333506,287293580755935040,2686849349294268547480,60642180488556485337,57832954002444,6171105882270,35209305675,134511864126940,35200401384,134462866370306,35180854740,134365938288875,35209305675,134511864126940,35161313963,134269057894420,67148866762,314941400470523,67076058234,314486076617491,47125933162,196899924133038,47045278220,196453074635915⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15956165775 2934 15950922900 2933 17696916327 (-2714) (-1590) (-2714) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6554805684568336706110) 23312799722819640 50591686121769594 25292069004669552 (-24805754670897700) 45627279480 (-2785456654281606) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6555804848286739503842) 23312798389954580 50592115733944414 25292500063296028 (-24804703439281304) 478131923454 (-2785612325621328) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6556408620653419790687) 23312642718614858 50592547950890818 25292932280242432 (-24804450224489564) 910348869858 (-2785300823687298) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13109611359008559731154) 46625599409615900 101183372165364346 50584137970257550 (-49611509303465172) 91254558960 (-5570913304259034) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13111609686445365326618) 46625596743885780 101184231389713986 50585000087510502 (-49609406840232380) 956263846908 (-5571224646938478) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13112817231178725900308) 46625285401206336 101185095823606794 50585864521403310 (-49608900410648900) 1820697739716 (-5570601643070418) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281238326336110<=1000000000*t+2170124855*n₀+1084900539*n₁-1064040140*n₃-119488544*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x3
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x4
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2925 12235 2926 = ![4282201,8350291950,0,8755903206325275,19210451634677653350,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2925 12235 12236 = ![31518606,214815862380,0,225250498893528150,1866632631149600978475,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2925 12235 15160 = ![35796418,271327897806,4173005606,284507598098612700,2651580603003421832400,59937363079611384675,57160787004860,6104063415450]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2925 12235 15161 = ![35796418,271327897806,4173005606,284507598098612700,2651580603003421832400,59937363079611384675,57160787004860,6104063415450]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2924 12231 2925 = ![4279275,8341733400,0,8746928929038300,19184201873613251475,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2924 12231 12231 = ![31494672,214566406494,0,224988925736471622,1863706633814612620869,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2924 12231 12232 = ![31497596,214602169938,0,225026426385490496,1864165304252762468763,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2924 12231 15156 = ![35772484,271057052860,4168727794,284223596912244484,2648062146831332556160,59856249865842060169,57083431330464,6095721682050]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4049,2925,1352,608,0,12235,23935,25597387999,243652500,649153126,649275976,5936200000000000000,true,162327886084,2,⟨true,890,10777816011,152,142,427943,9141606575,19917325434,0,0⟩,⟨true,890,10777816011,152,142,427943,9141606575,35264944980,0,0⟩,35796418,271327897806,4173005606,284507598098612700,2651580603003421832400,59937363079611384675,57160787004860,6104063415450,35772484,271057052860,4168727794,284223596912244484,2648062146831332556160,59856249865842060169,57083431330464,6095721682050,34817747700,132530119520700,34808916225,132481687136625,34789509974,132385815691427,34817747700,132530119520700,34770109572,132289991599733,66413481376,310348897428900,66341204400,309898558480725,47703124228,200050240518812,47621907515,199598406485205⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15896397000 2925 15891154125 2924 17628691687 (-2704) (-1488) (-2704) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6528637965930049112224) 23221548613242188 50382581669099548 25187516566058700 (-24702272275936868) 45161532000 (-2776898524482698) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6529627894724758378312) 23221547289660280 50383007069629266 25187943402650992 (-24701185561162482) 473433754040 (-2777052767411076) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6530225634367274707856) 23221393046731902 50383435056164242 25188371389185968 (-24700950041945010) 901420289016 (-2776744123275276) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13057275921803308342972) 46443097190711892 100765163260585790 50375033093316596 (-49404544513820310) 90323064000 (-5553797044687584) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13059255779392726875148) 46443094543548076 100766014061645226 50375886766501180 (-49402371084271538) 946867508080 (-5554105530544340) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13060451258677759534236) 46442786057691320 100766870034715178 50376742739571132 (-49401900045836594) 1802840578032 (-5553488242272740) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281215929691515<=1000000000*t+2169647791*n₀+1084661362*n₁-1063765070*n₃-119589481*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x4
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x5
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2950 12522 2951 = ![4355676,8566162800,0,8982259874928600,19875495538248259650,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2950 12522 12523 = ![32597862,227061837182,0,238091319989869250,2018488886819119413600,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2950 12522 15473 = ![36949112,285829095457,4280905775,299713189278118550,2852949492770022629725,62831558723445481525,59920909991575,6315407877025]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2949 12518 2950 = ![4352725,8557457350,0,8973131562047575,19848567015249235900,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2949 12518 12518 = ![32573541,226803140278,0,237820056933735991,2015387525998056295228,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2949 12518 12519 = ![32576490,226840055860,0,237858765685784815,2015872082156203474060,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2949 12518 15467 = ![36924790,285548626836,4276551576,299419096948186215,2849231776488786634011,62747467589842434751,59840714348492,6306841720124]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2949 12518 15468 = ![36924791,285548642303,4276554525,299419113166492791,2849232027337334445003,62747515417628527375,59840759960675,6306850416725]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4149,2950,1362,672,0,12522,24322,26020641559,245735000,643659836,643783736,5936200000000000000,true,169110719915,2,⟨true,897,10955963554,152,141,427944,9219564278,20173430680,0,0⟩,⟨true,897,10955963554,152,141,427944,9219564278,35738177427,0,0⟩,36949112,285829095457,4280905775,299713189278118550,2852949492770022629725,62831558723445481525,59920909991575,6315407877025,36924791,285548642303,4276554525,299419113166492791,2849232027337334445003,62747515417628527375,59840759960675,6306850416725,37022014325,143657997468100,37012685750,143606096372450,36992560574,143504569925927,37022014325,143657997468100,36972441297,143403092417508,69917113916,332404512544390,69842331630,331930441253810,51884107781,223576511330980,51798482879,223086451269187⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16223552400 2950 16218309525 2949 17965966727 (-2724) (-1380) (-2724) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6691333063425963496435) 23766719223052809 51807116409983508 25899784656615690 (-25370464721746462) 46704069600 (-2800666098487975) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6692336083198712070057) 23766717856835542 51807552278518520 25900222014413726 (-25369286806192148) 485550694134 (-2800824331005400) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6692948527147647098532) 23766559624318117 51807990832303520 25900660568198726 (-25369064631367148) 924104479134 (-2800507704974300) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13382666116456565041422) 47533438409180827 103614232739478110 51799569272992826 (-50740929404076600) 93408139200 (-5601332192624700) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13384672156002062188666) 47533435676746293 103615104476548134 51800443988588898 (-50738573572967972) 971101388268 (-5601648657659550) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13385897043899932245616) 47533119211711443 103615981584118134 51801321096158898 (-50738129223317972) 1848208958268 (-5601015405597350) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281612005815976<=1000000000*t+2179817749*n₀+1089750100*n₁-1067478624*n₃-117846493*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x5
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x6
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2963 12479 2964 = ![4394130,8679871460,0,9101491876233770,20228065694929553825,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2963 12479 12480 = ![32594796,226431316358,0,237430171437916418,2006412634730768764955,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2963 12479 15442 = ![36984480,285547922400,4337739406,299418357947317440,2843462908864188230880,63499694682604112387,60558094863604,6427444816130]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2963 12479 15443 = ![36984480,285547922400,4337739406,299418357947317440,2843462908864188230880,63499694682604112387,60558094863604,6427444816130]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2962 12475 2963 = ![4391166,8671089128,0,9092282946848036,20200779637159623983,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2962 12475 12475 = ![32570466,226173018556,0,237159326870313472,2003324450447793164963,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2962 12475 12476 = ![32573428,226209969506,0,237198072708324481,2003807804776980502238,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2962 12475 15438 = ![36960150,285267676178,4333349722,299124498819602678,2839754957804680340150,63414987289504330337,60477311508952,6418773727002]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4131,2963,1369,604,0,12479,24331,26014460047,246817900,640840827,640965273,5936200000000000000,true,170021758494,2,⟨true,901,10672567848,156,141,427944,9260112527,19930583223,0,0⟩,⟨true,901,10672567848,156,141,427944,9260112527,35232208377,0,0⟩,36984480,285547922400,4337739406,299418357947317440,2843462908864188230880,63499694682604112387,60558094863604,6427444816130,36960150,285267676178,4333349722,299124498819602678,2839754957804680340150,63414987289504330337,60477311508952,6418773727002,36780484660,142504471741887,36771267318,142453130894733,36751179346,142352039903780,36780484660,142504471741887,36731097299,142250997853327,69846305814,331935069077001,69771565942,331461464022884,49999742514,212966479472271,49915976915,212493080894836⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16192095150 2963 16186852275 2962 17942167095 (-2738) (-1530) (-2738) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6663300155757778193620) 23685287676527272 51484818948553296 25738636112773290 (-25226995091835960) 47142864834 (-2813029612612310) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6664324389772135539088) 23685286309001722 51485260971694430 25739079622424352 (-25225873806340604) 492138587374 (-2813189946552024) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6664944963132539355128) 23685125975062008 51485705673021734 25739524323751656 (-25225625306329364) 936839914678 (-2812869116254288) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13326600301118207895284) 47370575316094394 102969637816766554 51477272185382486 (-50453990144306084) 94285729668 (-5626059220834936) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13328648769146922586220) 47370572581043294 102970521863048822 51478159204684610 (-50451747573315372) 984277174748 (-5626379888714364) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13329889915867730218300) 47370251913163866 102971411265703430 51479048607339218 (-50451250573292892) 1873679829356 (-5625738228118892) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281397910661384<=1000000000*t+2173704607*n₀+1086692991*n₁-1065091353*n₃-118773737*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x6
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x7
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2946 12786 2947 = ![4343878,8531376392,0,8945783734553204,19767945607428942539,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2946 12786 12787 = ![33337438,236609218592,0,248102464419151484,2146401021632691634499,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2946 12786 15733 = ![37676896,296357047047,4263518467,310752535118657106,3011192490099197938639,63747664502627421248,60794577328603,6281230209541]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2945 12782 2946 = ![4340931,8522694530,0,8936680155447485,19741126463383494365,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2945 12782 12782 = ![33312869,236343531452,0,247823871576996685,2143155418076251182485,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2945 12782 12783 = ![33315814,236381174442,0,247863343070900895,2143659942711334794705,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2945 12782 15727 = ![37652326,296069646890,4259176064,310451174554043935,3007320240256102660145,63662635527233528160,60713487289088,6272698839040]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2945 12782 15728 = ![37652327,296069662617,4259179009,310451191044980015,3007320499609054390305,63662684093040283760,60713533605103,6272707512065]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4241,2946,1367,673,0,12786,24570,26274048195,245401800,644531016,644654748,5936200000000000000,true,173515987953,2,⟨true,896,11135960451,151,141,427944,9207088854,20340952153,0,0⟩,⟨true,896,11135960451,151,141,427944,9207088854,36079458569,0,0⟩,37676896,296357047047,4263518467,310752535118657106,3011192490099197938639,63747664502627421248,60794577328603,6281230209541,37652327,296069662617,4259179009,310451191044980015,3007320499609054390305,63662684093040283760,60713533605103,6272707512065,38859942667,152992075607091,38850108346,152936953460305,38829462600,152831018102880,38859942667,152992075607091,38808822745,152725132701135,72600365165,349609596075712,72523701481,349117326256440,54094793746,236246063649904,54006966601,235736175842735⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16496181900 2946 16490939025 2945 18258643687 (-2734) (-1388) (-2734) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6846949776271427981213) 24267796355802307 53219324129421496 26605888874386442 (-26003080148684516) 47383823412 (-2796855530140331) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6847938627391549134459) 24267794962666208 53219760342685064 26606326615435214 (-26001890381742564) 486652221454 (-2797013119763664) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6848552181462656323960) 24267637373042875 53220199313577428 26606765586327578 (-26001667524537516) 925623113818 (-2796697779957052) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13693899541920122594798) 48535592673952287 106438648176271790 53211777707493174 (-52006160257024460) 94767646824 (-5593711055941204) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13695877244160364901290) 48535589887680089 106439520602798926 53212653189590718 (-52003780723140556) 973304442908 (-5594026235187870) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13697104352302579280292) 48535274708433423 106440398544583654 53213531131375446 (-52003335008730460) 1851246227636 (-5593395555574646) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:282209268095945<=1000000000*t+2193001925*n₀+1096345481*n₁-1071505619*n₃-115256171*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x7
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x8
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2942 12914 2943 = ![4332096,8496684288,0,8909406478947456,19660832747417298528,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2942 12914 12915 = ![33674706,241139570166,0,252852877382826402,2208732227541756086958,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2942 12914 15857 = ![38002388,301273433817,4246178303,315907734972646274,3087072061715985250941,64049403259295336975,61082338056847,6247191451905]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2941 12910 2942 = ![4329153,8488025982,0,8900327600062659,19634122685738225754,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2941 12910 12910 = ![33650025,240870599510,0,252570841528171955,2205417126754570897530,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2941 12910 12911 = ![33652966,240908567820,0,252610654144506935,2205931107631455489330,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2941 12910 15851 = ![37977706,300982808900,4241847680,315602993005594375,3083126262359225583735,63964060031131244005,61000948322300,6238694773500]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2941 12910 15852 = ![37977707,300982824751,4241850621,315603009626553759,3083126525818052779519,63964108913372792349,61000994940091,6238703422981]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4278,2942,1367,2588,0,12914,24682,26734309391,245068600,645404503,645528067,5936200000000000000,true,175699935860,2,⟨true,895,10898030697,157,142,427943,9194635699,20090569244,0,0⟩,⟨true,895,10898030697,157,142,427943,9194635699,35584920206,0,0⟩,38002388,301273433817,4246178303,315907734972646274,3087072061715985250941,64049403259295336975,61082338056847,6247191451905,37977707,300982824751,4241850621,315603009626553759,3083126525818052779519,63964108913372792349,61000994940091,6238703422981,39588012642,156722419613749,39577966745,156665972081977,39557125482,156558326469468,39588012642,156722419613749,39536290102,156450731180141,73588333281,356015656533670,73510982225,355516666292782,113255457228,638094794156733,113116000215,637043091955122⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16626205200 2942 16620962325 2941 18367916527 (-2734) 2442 (-2734) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6922802708154524734083) 24510681976679042 53796203030688366 26894328511828910 (-30798410394660616) 47721658324 (-2793045320816077) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6923788304823423853997) 24510680571503883 53796638026307168 26894765049701174 (-30796144026895610) 485801348708 (-2793202269289054) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6924396423499873985308) 24510523623030906 53797075805962924 26895202829356930 (-30796535050275038) 923581004464 (-2792888212218866) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13845605405583172951462) 49021363915380377 107592405978023446 53788656981987060 (-61596820741601142) 95443316648 (-5586090637304472) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13847576598920971191290) 49021361105030059 107593275969261050 53789530057731588 (-61592288006071130) 971602697416 (-5586404534250426) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13848792836273871453912) 49021047208084105 107594151528572562 53790405617043100 (-61593070052829986) 1847162008928 (-5585776420110050) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:282507078591950<=1000000000*t+2194806455*n₀+1097249294*n₁-1256530130*n₃-113958577*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x8
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x9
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2947 12528 2948 = ![4346826,8540064148,0,8954893493957026,19794792068392005973,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2947 12528 12528 = ![32583876,227024240918,0,238051897550324666,2018880932528381966783,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2947 12528 12529 = ![32586823,227061160934,0,238090610951760935,2019365934021575544815,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 2947 12528 15475 = ![36929227,285730656171,4267857925,299609968388521818,2852740630990003183390,62660187000687296351,59757476988471,6289752904071]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2947 12528 15476 = ![36929228,285730671646,4267860872,299609984615216996,2852740882098111062940,62660234820757985917,59757522593296,6289761588880]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2946 12524 2947 = ![4343878,8531376392,0,8945783734553204,19767945607428942539,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2946 12524 12525 = ![32565455,226839387670,0,237858065097053330,2016748394702842774190,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2946 12524 15471 = ![36904913,285450278129,4263518467,299315971037403252,2849023571056760573016,62576362356975375698,59677535490249,6281230209541]:= udB_t ufaAux1 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4141,2947,1369,579,0,12528,24316,25965202771,245485100,644313987,644437761,5936200000000000000,true,170231656312,2,⟨true,896,11005075945,151,141,427944,9210206774,20213185567,0,0⟩,⟨true,896,11005075945,151,141,427944,9210206774,35822365847,0,0⟩,36929228,285730671646,4267860872,299609984615216996,2852740882098111062940,62660234820757985917,59757522593296,6289761588880,36904913,285450278129,4263518467,299315971037403252,2849023571056760573016,62576362356975375698,59677535490249,6281230209541,36833274243,142692015105303,36823984817,142640401973791,36803922835,142539369573040,36833274243,142692015105303,36783866746,142438385966329,69833555891,331877893589935,69758834215,331404390290512,49442080236,209788811083665,49358961617,209320810562143⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16226698125 2947 16221455250 2946 17971700295 (-2738) (-1580) (-2738) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6695166407208309274194) 23778066037020350 51696911193750726 25844682199963616 (-25299055174888278) 46993192064 (-2797813613550428) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6696180467948422868411) 23778064671538569 51697348431596168 25845120922395726 (-25297964297423638) 487199774760 (-2797971363733707) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6696791745810407330435) 23777906921355290 51697788343277098 25845560834076656 (-25297710440427338) 927111455690 (-2797655702698164) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13390332804025860160405) 47556132037135787 103393822307265310 51689364359815054 (-50598110310511082) 93986384128 (-5595627222758451) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13392360925506087348839) 47556129306172225 103394696782956194 51690241804679274 (-50595928555581802) 974399549520 (-5595942723125009) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13393583481230056272887) 47555813805805667 103395576606318054 51691121628041134 (-50595420841589202) 1854222911380 (-5595311401053923) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281639244697248<=1000000000*t+2174142805*n₀+1086912710*n₁-1063966058*n₃-117670274*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x9
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x10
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2950 12566 2951 = ![4355676,8566162800,0,8982259874928600,19875495538248259650,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2950 12566 12567 = ![32727684,228690389272,0,239798978806186000,2039910634935753905050,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2950 12566 15517 = ![37078934,287649102547,4280905775,301621603021060300,2879802798977322747875,63029068157458389025,60109269845675,6315407877025]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2949 12562 2950 = ![4352725,8557457350,0,8973131562047575,19848567015249235900,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2949 12562 12562 = ![32703319,228430491520,0,239526456570990919,2036784946337266174720,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2949 12562 12563 = ![32706268,228467536858,0,239565301381937443,2037272914852376409208,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2949 12562 15511 = ![37054568,287367433034,4276551576,301326251465928843,2876058745940346195559,62944776132869819551,60028882617836,6306841720124]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2949 12562 15512 = ![37054569,287367448545,4276554525,301326267730372719,2876058998218135156195,62944824096714809875,60028928359775,6306850416725]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4153,2950,1371,658,0,12566,24366,26029753679,245735000,643659678,643783578,5936200000000000000,true,171259506503,2,⟨true,897,10959826729,152,141,427944,9219564313,20177293890,0,0⟩,⟨true,897,10959826729,152,141,427944,9219564313,35745903847,0,0⟩,37078934,287649102547,4280905775,301621603021060300,2879802798977322747875,63029068157458389025,60109269845675,6315407877025,37054569,287367448545,4276554525,301326267730372719,2876058998218135156195,62944824096714809875,60028928359775,6306850416725,37102595431,144064730729408,37093245444,144012691775542,37073096672,143910969458623,37102595431,144064730729408,37052953799,143809296127000,70283830825,334739929180475,70208790047,334263374162883,51643413366,222207797889090,51558032264,221719905778207⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16269689700 2950 16264446825 2949 18015528743 (-2742) (-1426) (-2742) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6716782081512290942141) 23850244435301961 51867854611037476 25930154021630658 (-25369348526196612) 47231087100 (-2800665219535475) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6717799236114216597637) 23850243064282908 51868293377317472 25930594278919782 (-25368175893067548) 488978948826 (-2800823452052900) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6718412231429584941112) 23850084831765483 51868734829034972 25931035730637282 (-25367946312415048) 930430666326 (-2800506826021800) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13433564152589681264710) 47700488833549353 103735709141491662 51860308002975570 (-50738697012978624) 94462174200 (-5601330434719700) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13435598461793532575702) 47700486091511247 103736586674051654 51861188517553818 (-50736351746720496) 977957897652 (-5601646899754550) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13436824452424269262652) 47700169626476397 103737469577486654 51862071420988818 (-50735892585415496) 1860861332652 (-5601013647692350) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:281693431231869<=1000000000*t+2174730525*n₀+1087207055*n₁-1063693440*n₃-117433749*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x10
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x11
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3085 15937 3086 = ![4763241,9796398990,0,10272254172739755,23769996155719793070,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3085 15937 15938 = ![44418087,386973469932,0,405770640178059555,4357895368224783350490,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3085 15937 19022 = ![49176699,467707288022,4895818646,490426093694902625,5796783941045674051215,89734610122962694135,85577685382592,7553023621290]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3085 15937 19023 = ![49176699,467707288022,4895818646,490426093694902625,5796783941045674051215,89734610122962694135,85577685382592,7553023621290]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3084 15933 3085 = ![4760155,9786878680,0,10262271418441660,23739199358710169995,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3084 15933 15933 = ![44389811,386605465968,0,405384760484932516,4352384305387941633163,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3084 15933 15934 = ![44392895,386654603340,0,405436284700023430,4353205240706985165925,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3084 15933 19018 = ![49148423,467315490998,4891060034,490015265198644698,5790426448449478982318,89624311457961153349,85472496264332,7543236742610]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5328,3085,1440,1838,0,15937,28277,30351670239,256980500,615521838,615651408,5936200000000000000,true,246988263120,2,⟨true,938,10912919230,178,139,427946,9640613962,20551436040,0,0⟩,⟨true,938,10912919230,178,139,427946,9640613962,36283671565,0,0⟩,49176699,467707288022,4895818646,490426093694902625,5796783941045674051215,89734610122962694135,85577685382592,7553023621290,49148423,467315490998,4891060034,490015265198644698,5790426448449478982318,89624311457961153349,85472496264332,7543236742610,67137663476,314916260331913,67120950374,314810522517947,67092839012,314635427623613,67137663476,314916260331913,67064733819,314460398453805,114031462916,641502242401993,113927789259,640725662191245,129249505341,760751374760445,129097165214,759551160771677⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19945993650 3085 19940750775 3084 21775086719 (-2880) 796 (-2880) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8684049399301990906554) 30251460147676784 69204395357520256 34598431358353108 (-33778438512404710) 61536124800 (-2928948875509378) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8685046925242677301415) 30251458329185133 69204898644260466 34598936725334106 (-33775836690253584) 568982890080 (-2929129844730636) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8685748583273357694247) 30251277359963875 69205405721955186 34599443803028826 (-33775976840894208) 1076060584800 (-2928767730219476) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17368098784496304053692) 60502920246205145 138408790602607402 69196862660495830 (-67556876969931056) 123072249600 (-5857897746260144) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17370093836377676843414) 60502916609221843 138409797176087822 69197873394457826 (-67551673325628804) 1137965780160 (-5858259684702660) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17371497152439037629078) 60502554670779327 138410811331477262 69198887549847266 (-67551953626910052) 2152121169600 (-5857535455680340) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:287120060416704<=1000000000*t+2287638184*n₀+1143694591*n₁-1116588699*n₃-96826071*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x11
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x12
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2978 13668 2979 = ![4438710,8812318920,0,9240372905379540,20640682977391547475,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2978 13668 13669 = ![36278875,273833934970,0,287135366552961310,2651642467433876397490,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2978 13668 16647 = ![40713117,338845096965,4403942339,355304436938419488,3653371430031354331932,69994108569035557538,66751656681393,6558572791941]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2977 13664 2978 = ![4435731,8803447458,0,9231070516548621,20612980463453070693,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2977 13664 13664 = ![36253296,273541499712,0,286828726306294224,2647843682746969910424,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2977 13664 13665 = ![36256273,273582177440,0,286871379950502048,2648426502141425617560,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2977 13664 16641 = ![40687537,338530473856,4399505120,354974531070327296,3648890780528087233568,69902821485369427336,66664598438656,6549760478976]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2977 13664 16642 = ![40687538,338530490497,4399508097,354974548519660894,3648891070902447637886,69902873432035548582,66664647978913,6549769341505]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨4543,2978,1384,739,0,13668,25580,27326618827,248067400,637612591,637737667,5936200000000000000,true,191814701500,2,⟨true,906,10862674226,161,141,427944,9306904000,20167481074,0,0⟩,⟨true,906,10862674226,161,141,427944,9306904000,35682610844,0,0⟩,40713117,338845096965,4403942339,355304436938419488,3653371430031354331932,69994108569035557538,66751656681393,6558572791941,40687538,338530490497,4399508097,354974548519660894,3648891070902447637886,69902873432035548582,66664647978913,6549769341505,45736540868,189475680802325,45724993777,189408761791319,45702372965,189285880066336,45736540868,189475680802325,45679758108,189163052436573,82761506088,416739861922877,82677869576,416178381291925,64086657258,295916637270552,63989002689,295315825476087⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17454579450 2978 17449336575 2977 19221849495 (-2768) (-1290) (-2768) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7359167334309813809355) 25942547832350309 57685223362232218 28838840206960896 (-28015050374714716) 50909410304 (-2827263524013269) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7360152978309821912539) 25942546326911403 57685674468330784 28839292986999550 (-28013725766572570) 505362948376 (-2827426305812858) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7360784392839833315548) 25942383545111814 57686128605659456 28839747124328222 (-28013514120201910) 959500277048 (-2827100578146726) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14718334657078368945790) 51885095624013080 115370446633993098 57677680368692078 (-56030100705491576) 101818820608 (-5654527043592296) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14720305945078385152158) 51885092613135268 115371348846190230 57678585928769386 (-56027451489207284) 1010725896752 (-5654852607191474) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14721568774138407958176) 51884767049536090 115372257120847574 57679494203426730 (-56027028196465964) 1919000554096 (-5654201151859210) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:283735855652648<=1000000000*t+2223575869*n₀+1111642556*n₁-1079888166*n₃-108988003*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x12
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x13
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3035 15036 3036 = ![4610166,9327902540,0,9781000741929230,22266448189001892095,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3035 15036 15036 = ![41036166,338455028540,0,354895421620029230,3598892538673314162095,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3035 15036 15037 = ![41039201,338500662800,0,354943272559604635,3599612025400769951675,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3035 15036 18071 = ![45644813,412412290261,4661645429,432445148005834430,4845846345662926572500,80916121052645423205,77167710142939,7075209472495]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3035 15036 18072 = ![45644814,412412308332,4661648464,432445166954630220,4845846688086615293590,80916178562240645855,77167764988424,7075218683720]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3034 15032 3035 = ![4607130,9318688280,0,9771338903856860,22237124510452249145,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3034 15032 15033 = ![41015061,338209735968,0,354638214011570616,3595556727947164261938,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3034 15032 18067 = ![45617639,412052731315,4657042851,432068123548069534,4840297388478781223810,80814260378965226496,77070568128637,7065899992405]:= udB_t ufaAux1 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5016,3035,1418,1011,0,15036,27176,29039526219,252815500,625650601,625778071,5936200000000000000,true,223592601679,2,⟨true,923,10868594485,171,140,427945,9484676952,20351174285,0,0⟩,⟨true,923,10868594485,171,140,427945,9484676952,35961114059,0,0⟩,45644814,412412308332,4661648464,432445166954630220,4845846688086615293590,80916178562240645855,77167764988424,7075218683720,45617639,412052731315,4657042851,432068123548069534,4840297388478781223810,80814260378965226496,77070568128637,7065899992405,57939163216,258950559409795,57924617409,258861753553470,57898779400,258709081797815,57939163216,258950559409795,57872947460,258556470914230,100695238765,542554364279565,100599877437,541869805249278,87174181468,446600309055857,87055635465,445788634265790⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18948798825 3035 18943555950 3034 20761376191 (-2836) (-814) (-2836) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8157927584690477089246) 28540291021349168 64654115301009086 32323289132237650 (-31102411181632358) 56988668460 (-2881430634383494) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8158914844410575706303) 28540289333496525 64654595100888630 32323770844129860 (-31100674239044812) 540612124230 (-2881602944968981) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8159585172116896504923) 28540117022911038 64655078377071946 32324254120313176 (-31100535527192478) 1023888307546 (-2881258153390326) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16315855156342483736829) 57080581997080697 129308230498678274 64646578212811420 (-62204822313552072) 113977336920 (-5762861264161375) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16317829675782680970943) 57080578621375411 129309190098437362 64647541636595840 (-62201348428376980) 1081224248460 (-5763205885332349) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16319170331195322568183) 57080234000204437 129310156650803994 64648508188962472 (-62201071004672312) 2047776615092 (-5762516302175039) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:285898798717905<=1000000000*t+2265362860*n₀+1132549388*n₁-1089772041*n₃-100966144*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x13
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x14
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3043 16259 3044 = ![4634490,9401835380,0,9858524832665810,22502082930559711325,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3043 16259 16260 = ![44857386,397613119428,0,416927110814215218,4565216111354944446765,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3043 16259 19302 = ![49487310,477589654950,4698601206,500788497156623880,6016321215498696362910,87602823602529480687,83544652814844,7150095806490]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3043 16259 19303 = ![49487310,477589654950,4698601206,500788497156623880,6016321215498696362910,87602823602529480687,83544652814844,7150095806490]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3042 16255 3043 = ![4631446,9392572488,0,9848812000318356,22472526781726408803,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3042 16255 16255 = ![44828956,397238251026,0,416534033242936722,4559507693174355330153,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3042 16255 16256 = ![44831998,397287698736,0,416585882870824611,4560350508875672965848,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3042 16255 19298 = ![49458880,477191636928,4693971282,500371145477183808,6009774304858237640640,87494352316195927557,83441206422912,7140703234002]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5448,3043,1420,2470,0,16259,28431,30633843407,253481900,624002145,624129951,5936200000000000000,true,246915698190,2,⟨true,926,10772263228,182,141,427944,9509657974,20279824050,0,0⟩,⟨true,926,10772263228,182,141,427944,9509657974,35805926118,0,0⟩,49487310,477589654950,4698601206,500788497156623880,6016321215498696362910,87602823602529480687,83544652814844,7150095806490,49458880,477191636928,4693971282,500371145477183808,6009774304858237640640,87494352316195927557,83441206422912,7140703234002,69813972048,331685837251185,69796235757,331573328701784,69767713080,331392750140621,69813972048,331685837251185,69739196488,331212237869448,116468559818,660916183033885,116363333778,660121603420008,158859987743,1010836744519135,158686111546,1009357011731105⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20239594650 3043 20234351775 3042 22045599039 (-2840) 2100 (-2840) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8890439601797618186098) 30861969819825152 71184590146335506 35588528273354918 (-36040099525861158) 60373850320 (-2889002535281382) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8891362979418693706098) 30861967989846592 71185072804940500 35589013042638010 (-36037154623978150) 547253361220 (-2889176212218816) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8892036677529665547690) 30861794312909158 71185559317354420 35589499555051930 (-36037514369072950) 1033765775140 (-2888828687036760) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17780879189348564728924) 61723939590191424 142369180178592474 71177056489676652 (-72080198993965242) 120747700640 (-5778005065932840) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17782725944590715768924) 61723935930234304 142370145495802462 71178026028242836 (-72074309190199226) 1094506722440 (-5778352419807708) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17784073340812659452108) 61723588576359436 142371118520630302 71178999053070676 (-72075028680388826) 2067531550280 (-5777657369443596) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:288124422947504<=1000000000*t+2306547202*n₀+1153151548*n₁-1167783513*n₃-93616072*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x14
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x15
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3067 16807 3068 = ![4707846,9625975788,0,10093552748914206,23220218098877130903,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3067 16807 16808 = ![46855296,428466263598,0,449278942916705526,5082910325251701402633,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3067 16807 19874 = ![51558540,512324320244,4810634738,537210395047718744,6653290682385712064964,92516441168071507405,88230648483068,7378310441502]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3067 16807 19875 = ![51558540,512324320244,4810634738,537210395047718744,6653290682385712064964,92516441168071507405,88230648483068,7378310441502]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3066 16803 3067 = ![4704778,9616566232,0,10083686128436284,23189957173871344129,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3066 16803 16803 = ![46826222,428072055084,0,448865585789777176,5076720508466453827909,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3066 16803 16804 = ![46829288,428123573082,0,448919606269831381,5077628214592804634524,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3066 16803 19870 = ![51529466,511906595510,4805931494,536772379405107138,6646221674407507999826,92403312822664820431,88122760768952,7368693875270]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5656,3067,1418,1563,0,16807,29075,31184087851,255481100,619124450,619253264,5936200000000000000,true,257880150803,2,⟨true,933,11026338585,181,140,427945,9584496030,20608737463,0,0⟩,⟨true,933,11026338585,181,140,427945,9584496030,36426334965,0,0⟩,51558540,512324320244,4810634738,537210395047718744,6653290682385712064964,92516441168071507405,88230648483068,7378310441502,51529466,511906595510,4805931494,536772379405107138,6646221674407507999826,92403312822664820431,88122760768952,7368693875270,76345764208,373727806746203,76326413457,373602360928006,76296426920,373406194183855,76345764208,373727806746203,76266446516,373210096803934,125050610669,727634119573957,124940196237,726779654079558,130726210384,773069145685817,130572829317,771855052390086⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20839379550 3067 20834136675 3066 22651500991 (-2836) 290 (-2836) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9215738750571663783028) 31902640183330326 74253275860228956 37122871978550254 (-35439155007195388) 62138597728 (-2911809501362398) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9216633190087737946384) 31902638276740084 74253765318344300 37123363655669336 (-35436719782757192) 556034266706 (-2911987320827676) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9217321541017940859816) 31902460457274806 74254258839143708 37123857176468744 (-35436770248565312) 1049555066114 (-2911631507877092) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18431477486259072169980) 63805280315131186 148506551600524030 74245743897139700 (-70878309957149350) 124277195456 (-5823618998021552) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18433266365291220496692) 63805276501950702 148507530516754718 74246727251377864 (-70873439508272958) 1112068533412 (-5823974636952108) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18434643067151626323556) 63804920863020146 148508517558353534 74247714292976680 (-70873540439889198) 2099110132228 (-5823263011050940) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:288921964290625<=1000000000*t+2327496264*n₀+1163630087*n₁-1110853359*n₃-91277320*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x15
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x16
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3097 16417 3098 = ![4800351,9911124698,0,10392552624643001,24141899747045691323,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3097 16417 16418 = ![46059051,412492893278,0,432529666734632561,4782794583105801703763,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3097 16417 19514 = ![50854755,496177128794,4953162948,520278854089292069,6316682824484700020369,93309832577453173770,88987286633568,7671210516252]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3097 16417 19515 = ![50854755,496177128794,4953162948,520278854089292069,6316682824484700020369,93309832577453173770,88987286633568,7671210516252]:= udB_s ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3096 16413 3097 = ![4797253,9901530192,0,10382492070311304,24110742210280425714,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3096 16413 16413 = ![46030247,412108773494,0,432126888397337826,4776883841397075602454,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3096 16413 16414 = ![46033343,412159588142,0,432180171362073366,4777758374697280020474,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3096 16413 19510 = ![50825951,495769030490,4948367244,519850932480184038,6309894716652962975016,93196139724132495006,88878860561832,7661308986060]:= udB_t ufaAux2 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5497,3097,1446,824,0,16417,28805,30710615391,257980100,613138652,613268726,5936200000000000000,true,257967677059,2,⟨true,942,10799272702,182,139,427946,9678044330,20475219880,0,0⟩,⟨true,942,10799272702,182,139,427946,9678044330,36112524746,0,0⟩,50854755,496177128794,4953162948,520278854089292069,6316682824484700020369,93309832577453173770,88987286633568,7671210516252,50825951,495769030490,4948367244,519850932480184038,6309894716652962975016,93196139724132495006,88878860561832,7661308986060,72194477690,346859498988211,72176485237,346743800731078,72147236472,346556696043106,72194477690,346859498988211,72117993900,346369659428590,120980702237,694996822944769,120872796867,694171821623966,98407647678,525388721118843,98279431485,524473398208032⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20461892550 3097 20456649675 3096 22299363623 (-2892) (-1244) (-2892) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8969623356646336321474) 31162859110423758 71725913651630552 35859191405467056 (-34332798998989988) 63358450776 (-2940347806511196) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8970606838874234704683) 31162857229863571 71726422861309080 35859702779554194 (-34331122244145636) 576896488242 (-2940530896099224) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8971316941210198352811) 31162674140275543 71726936020819896 35860215939065010 (-34330901507481924) 1090055999058 (-2940164539482120) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17939246698664462152140) 62325718170021565 143451827186278430 71718382752448968 (-68665597941984162) 126716901552 (-5880695608226688) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17941213663120258918558) 62325714408901191 143452845605635486 71719405500623244 (-68662244432295458) 1153792976484 (-5881061787402744) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17942633867792186214814) 62325348229725135 143453871924657118 71720431819644876 (-68661802958968034) 2180111998116 (-5880329074168536) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:287886620410967<=1000000000*t+2301647400*n₀+1150702869*n₁-1101721729*n₃-94360119*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x16
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x17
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 3059 16342 3060 = ![4683330,9550870980,0,10014799762418010,22978958054868123945,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3059 16342 16342 = ![45319609,403743098740,0,423354852842828689,4658994831078513934675,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3059 16342 16343 = ![45322668,403793088918,0,423407271289047828,4659851453326627104213,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3059 16342 19401 = ![50001408,485026151059,4773093061,508586219882036463,6141292961902269633964,89447130669022256581,85303522989861,7301636186999]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufc:affineMoments 1048575 3059 16342 19402 = ![50001409,485026170460,4773096120,508586240225436979,6141293356584583044880,89447192899484435025,85303582337520,7301645544480]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3058 16338 3059 = ![4680270,9541510440,0,10004984538867780,22948933286027970375,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3058 16338 16339 = ![45297150,403464324440,0,423062537135860820,4654910713272275667255,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufa:affineMoments 1048575 3058 16338 19397 = ![49972832,484624034335,4768417379,508164570406852898,6134644746572794776247,89337013719050538628,85198507169083,7292104030981]:= udB_t ufaAux1 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5443,3059,1456,1192,0,16342,28578,30446466463,254814700,620743516,620871994,5936200000000000000,true,256936779736,2,⟨true,930,10947039186,178,140,427945,9559540492,20504482526,0,0⟩,⟨true,930,10947039186,178,140,427945,9559540492,36230301454,0,0⟩,50001409,485026170460,4773096120,508586240225436979,6141293356584583044880,89447192899484435025,85303582337520,7301645544480,49972832,484624034335,4768417379,508164570406852898,6134644746572794776247,89337013719050538628,85198507169083,7292104030981,69954207284,332579334939767,69936548518,332467048433045,69907930898,332285853285532,69954207284,332579334939767,69879319395,332104724715447,118123256940,673435898417015,118017038843,672630067960807,108426520440,599451684700855,108290400933,598444649926332⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 20343403575 3059 20338160700 3058 22181827383 (-2912) (-528) (-2912) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8938058719254148583333) 31019826616231649 71048551832181428 35520510334713574 (-33728133050727218) 62880216672 (-2904216910390555) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8939050561550362281327) 31019824767236865 71049052083671334 35521012703907360 (-33726062980750966) 567366661680 (-2904393341833578) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8939738911457032850845) 31019648335793842 71049556189941638 35521516810177664 (-33725971576866790) 1071472931984 (-2904040305834115) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17876117424110128383185) 62039653182490466 142097103549904610 71041020612204142 (-67456266047118768) 125760433344 (-5808433816102369) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17878101108702555779173) 62039649484500898 142098104052884422 71042025350591714 (-67452125907166264) 1134733323360 (-5808786678988415) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17879477808515896918209) 62039296621614852 142099112265425030 71043033563132322 (-67451943099397912) 2142945863968 (-5808080606989489) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:288196010950366<=1000000000*t+2290423886*n₀+1145090550*n₁-1087308884*n₃-93630231*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x17
namespace ProximityPrize.SubmissionBinaryLower.RateCross78x18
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
set_option maxHeartbeats 9000000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcAux0:affineMoments 1048575 2852 15700 2853 = ![4071231,7740767208,0,8116771104744996,17363802585825732693,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2852 15700 15701 = ![40720151,347714476800,0,364604651387977100,3852952050269856263925,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufc:affineMoments 1048575 2852 15700 18553 = ![44787103,415433973328,3868350128,435613614727192822,5037261209247988139020,69468434552445039695,66250332905480,5517235895880]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2851 15696 2852 = ![4068378,7732630452,0,8108239109890674,17339469336501206349,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2851 15696 15696 = ![40693044,347371473814,0,364244987088893002,3847923295981446974071,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2851 15696 15697 = ![40695895,347416223110,0,364291910077883527,3848659799216642254471,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2851 15696 18547 = ![44759995,415070617035,3864280325,435232608463291002,5031522111267298429646,69377110193300447575,66163239115575,5509495134375]:= udB_t ufaAux2 (by decide +kernel)
private theorem ufa:affineMoments 1048575 2851 15696 18548 = ![44759996,415070635582,3864283176,435232627911208676,5031522471967827529324,69377165639313736149,66163291993072,5509503262576]:= udB_s ufaAux3 (by decide +kernel)
private def _cfg : UgZCore.Cfg := ⟨5152,2852,1427,1223,0,15700,27108,28636083731,237571600,665721600,665841384,5936200000000000000,true,230181764090,2,⟨true,868,10974308512,167,147,427938,8914027618,19886238978,0,0⟩,⟨true,868,10974308512,167,147,427938,8914027618,35316567342,0,0⟩,44787103,415433973328,3868350128,435613614727192822,5037261209247988139020,69468434552445039695,66250332905480,5517235895880,44759996,415070635582,3864283176,435232627911208676,5031522471967827529324,69377165639313736149,66163291993072,5509503262576,58634932010,262828753306141,58619011732,262733709651833,58593695402,262582359646051,58634932010,262828753306141,58568384775,262431068392575,100584667914,544300944507987,100489172557,543613676495183,93875972976,495472050338275,93752585762,494600441769373⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19453163400 2852 19447920525 2851 21200776447 (-2854) (-408) (-2854) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8647133712453873216420) 29797280903438034 67406367467074396 33699414942160600 (-31539073463082502) 55520266168 (-2707390077133624) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8648037889058246854500) 29797279247318182 67406793542766054 33699842891260678 (-31537196402711072) 485342352644 (-2707533055611136) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8648600791258257015626) 29797136268840670 67407223004763350 33700272353257974 (-31537135008003680) 914804349940 (-2707246948178888) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17294267411919255284242) 59594561762116072 134812734832894878 67398829833699946 (-63078146878788768) 111040532336 (-5414780150200296) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17296075765128002560402) 59594558449876368 134813586984278194 67399685731900102 (-63074392758045908) 970684705288 (-5415066107155320) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17297201569528022882654) 59594272492921344 134814445908272786 67400544655894694 (-63074269968631124) 1829608699880 (-5414493892290824) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<=t)
  (row:290249395553618<=1000000000*t+2262165050*n₀+1130956044*n₁-1058454749*n₃-90865110*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.RateCross78x18

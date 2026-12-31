import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private theorem uwF:affineMoments 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,10418633544671328420,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2510 13719 13719 = ![31291500,233600625060,0,244947737477836380,2262004442123222481600,0,0,0]:=by
 apply udB 1048575 2510 13719 2511 5604 0 2510 0 2511 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2510 13719 13720 = ![31294010,233635059750,0,244983844829754335,2262499798884184906245,0,0,0]:=by
 rw[show (13720:ℕ)=13719+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240]:=by
 apply udB 1048575 2510 13719 13720 1255 1 2510 2 2508 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,10402045566786421470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2509 13715 13716 = ![31272762,233406405544,0,244744083786419542,2259622223758989599419,0,0,0]:=by
 apply udB 1048575 2509 13715 2510 5603 0 2509 0 2510 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 apply udB 1048575 2509 13715 13716 1254 1 2508 2 2508 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 rw[show (16225:ℕ)=16224+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1221,11035071161,147,108,427897,12544191946,(if q=1 then 23577165955 else 40883332857),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4593 23759 25346414065 396164026 q (386820022*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4593 2510=41133755091∧localMoment 4593 2510=163832390029918:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4593 2509=41121034484∧localMoment 4593 2509=163765151234692:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4924 2510=47999897945∧localMoment 4924 2510=201480698365725:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uAHR:rankKerD 4592 2509=41101131012∧localMoment 4592 2509=163659292075833:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4922 2509=47941733187∧localMoment 4922 2509=201155176263573:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5712 2510=66559570143∧localMoment 5712 2510=313583537770277:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5710 2509=66487091365∧localMoment 5710 2509=313129246744205:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5447 2510=59970113268∧localMoment 5447 2510=272153336694772:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5444 2509=59878407150∧localMoment 5444 2509=271596447913185:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
  ⟨4593,2510,1121,854,327,13719,23759,25364035965,404869975,462883993,462989413,5936200000000000000,true,137837349517,2,⟨true,1248,11118467886,146,106,427899,12819452807,23935823541,0,0⟩,⟨true,1248,11118467886,146,106,427899,12819452807,41463017632,0,0⟩,34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240,34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410,41133755091,163832390029918,41121034484,163765151234692,41101131012,163659292075833,47913639675,200994129069365,47855544409,200669195961917,66610642500,313911298574385,66538125812,313456647641593,59970113268,272153336694772,59878407150,271596447913185⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uAHR, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 17017323675 2510 17012080800 2509 18265678663 (-2242) (-534) (-1588) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4609266139610898859844) 15932327483461644 36846957608892446 18421172298590548 (-17491476491713312) 315266897892538 (-1458061872647310) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4609754970045673423270) 15932326209910470 36847216218424490 18421432380979520 (-17490430702353360) 314664523083214 (-1458159329403740) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4610104910818787269135) 15932228753154040 36847477527672190 18421693690227220 (-17490368463665460) 314849607421014 (-1457964299339030) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9218532269264698927198) 31864654932502986 73693915138181042 36842344557384190 (-34982952945638116) 630533795103608 (-2916123742144570) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9219509930134248054050) 31864652385400638 73694432357245130 36842864722162134 (-34980861366918212) 629329045484960 (-2916318655657430) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9220209811680475745780) 31864457471887778 73694954975740530 36843387340657534 (-34980736889542412) 629699214160560 (-2915928595528010) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (row:1≤-289357188014732+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.uAQ4

namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
private theorem uwF:affineMoments 1048575 3108 8431 3109 = ![4834495,10017073640,0,10503647983526180,24486629361595407125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3108 8431 8431 = ![21377932,105464434742,0,110587338946689926,642863817824121130403,0,0,0]:=by
 apply udB 1048575 3108 8431 3109 2661 0 3108 0 3109 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3108 8431 8432 = ![21381040,105490638290,0,110614815327205748,643095471188250025685,0,0,0]:=by
 rw[show (8432:ℕ)=8431+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3108 8431 11540 = ![26210872,151217072232,5006120350,158562400790525976,1099757051320883269088,52415487091380401135,49987362620720,7780761949870]:=by
 apply udB 1048575 3108 8431 8432 1554 1 3108 2 3106 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3107 8427 3108 = ![4831386,10007410868,0,10493515847207666,24455138681917465613,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3107 8427 8428 = ![21363286,105355145448,0,110472740956256826,641970352943130172353,0,0,0]:=by
 apply udB 1048575 3107 8427 3108 2660 0 3107 0 3108 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3107 8427 11534 = ![26190010,151031239114,5001290518,158367540874328464,1097921150222613677954,52341318369893812175,49916629734188,7770754539002]:=by
 apply udB 1048575 3107 8427 8428 1553 1 3106 2 3106 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3107 8427 11535 = ![26190010,151031239114,5001290518,158367540874328464,1097921150222613677954,52341318369893812175,49916629734188,7770754539002]:=by
 rw[show (11535:ℕ)=11534+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x0
namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
  ⟨2741,3108,1022,69,25,8431,20863,22483632547,278822199,665310878,665441414,5939999900000000000,true,94226386149,2,⟨true,869,11241783296,128,142,427863,8925386818,20165072962,0,0⟩,⟨true,869,11241783296,128,142,427863,8925386818,35868543974,0,0⟩,26210872,151217072232,5006120350,158562400790525976,1099757051320883269088,52415487091380401135,49987362620720,7780761949870,26190010,151031239114,5001290518,158367540874328464,1097921150222613677954,52341318369893812175,49916629734188,7770754539002,15115570679,46551577219731,15111812768,46533033181583,15099538570,46486167569065,15424398004,47734427392806,15395735670,47620116673395,30851782538,114327242990995,30807374413,114110782255503,15976861960,49867244583255,15934889880,49700118222846⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 12099506925 3108 12094264050 3107 12381190247 (-2044) (-1906) (-1994) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4721637320132662884912) 17424347411929626 32566838920457216 16234617853624148 (-16366083707859544) (-85807468984112) (-3213294046908386) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4722767173442248594434) 17424346442899256 32567203179876506 16234983021334090 (-16365646629955482) (-85483142973070) (-3213479094657552) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4723205678142799495264) 17424161395150090 32567568450411002 16235348291868586 (-16365306020543178) (-85126807627774) (-3213108820455436) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9443274633168596810738) 34848694797669242 65133677791964392 32469235682846652 (-32732167391119746) (-171614937839218) (-6426588088986940) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9445534339787768229782) 34848692859608502 65134406310802972 32469966018266536 (-32731293235311622) (-170966285817134) (-6426958184485272) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9446411349188870031442) 34848322764110170 65135136851871964 32470696559335528 (-32730612016487014) (-170253615126542) (-6426217636081040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤277927577+(-1)*t+(-2042)*n₀+(-2042)*n₁+(-1904)*n₃+(-1992)*E+(-3107)*tau)
  (row:0≤-271072203754803+1000000000*t+1869103988*n₀+931772192*n₁+(-939230618)*n₃+(-4885543)*E+(-184405349)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x0

namespace ProximityPrize.SubmissionBinaryLower.Companion77x7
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
private theorem uwF:affineMoments 1048575 3158 9589 3159 = ![4991220,10508181840,0,11018611518787080,26100336035126895750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3158 9589 9589 = ![25300375,139948582840,0,146746547934282820,964534634223743492905,0,0,0]:=by
 apply udB 1048575 3158 9589 3159 3215 0 3158 0 3159 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3158 9589 9590 = ![25303533,139978864902,0,146778300942459567,964839113819150319888,0,0,0]:=by
 rw[show (9590:ℕ)=9589+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3158 9589 12748 = ![30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220]:=by
 apply udB 1048575 3158 9589 9590 1579 1 3158 2 3156 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3157 9585 3158 = ![4988061,10498205718,0,11008150811648991,26067301121984810688,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3157 9585 9586 = ![25284471,139816783640,0,146608346623400255,963324591447667817940,0,0,0]:=by
 apply udB 1048575 3157 9585 3158 3214 0 3157 0 3158 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3157 9585 12742 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 apply udB 1048575 3157 9585 9586 1578 1 3156 2 3156 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3157 9585 12743 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 rw[show (12743:ℕ)=12742+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x7
namespace ProximityPrize.SubmissionBinaryLower.Companion77x7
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
  ⟨3127,3158,1219,89,28,9589,22221,23857533561,284829263,657806821,657939457,5939999900000000000,true,125606970467,2,⟨true,879,5376329757,284,160,427845,9027281745,14398616540,0,0⟩,⟨true,879,5376329757,284,160,427845,9027281745,24286135192,0,0⟩,30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220,30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502,20545528228,68540422583002,20540637600,68514785911026,20525875033,68453050334903,20961523430,70285626846665,20926673302,70133786492939,43241567580,177008994041067,43186501424,176710560136627,21884935395,74196223112647,21833807282,73973020344454⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13366185525 3158 13360942650 3157 14347387895 (-2438) (-2260) (-2382) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5445352000057469473118) 19910169058004717 38834542720845460 19412831773959228 (-19394021716857352) 3444811612784 (-3280088810408206) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5446624188910274500970) 19910167938096302 38834990585322818 19413280730866544 (-19393470203238592) 3842044049902 (-3280282934964072) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5447212425883705518907) 19909973813540436 38835440395918110 19413730541461836 (-19393053233613752) 4281522654490 (-3279894501352506) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10890703991837120747216) 39820338085741639 77669085382654212 38825663518406882 (-38788043404231602) 6889623220372 (-6560177615829930) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10893248369542730802920) 39820335845924809 77669981111608928 38826561432221514 (-38786940376994082) 7684088094608 (-6560565864941662) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10894424843489592838794) 39819947596813077 77670880732799512 38827461053412098 (-38786106437744402) 8563045303784 (-6559788997718530) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤977508385+(-1)*t+(-2436)*n₀+(-2436)*n₁+(-2258)*n₃+(-2380)*E+(-3157)*tau)
  (row:0≤-273592393453084+1000000000*t+1950552863*n₀+975076301*n₁+(-974036704)*n₃+215508*E+(-164736147)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x7

namespace ProximityPrize.SubmissionBinaryLower.Companion77x8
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
private theorem uwF:affineMoments 1048575 3142 9265 3143 = ![4940796,10349320688,0,10852033765759256,25575530577453126578,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3142 9265 9265 = ![24179181,129694643566,0,135994525483864102,864901768512020559383,0,0,0]:=by
 apply udB 1048575 3142 9265 3143 3061 0 3142 0 3143 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3142 9265 9266 = ![24182323,129723754196,0,136025050157781841,865184579615868411218,0,0,0]:=by
 rw[show (9266:ℕ)=9265+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3142 9265 12408 = ![29118405,180628744658,5172190732,189402740192026538,1418498507167404703505,58769629384259174582,56047151202232,8126804070252]:=by
 apply udB 1048575 3142 9265 9266 1571 1 3142 2 3140 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3141 9261 3142 = ![4937653,10339445382,0,10841678771707959,25542995186143951404,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3141 9261 9262 = ![24163633,129569361882,0,135863158276099599,863786732233116865884,0,0,0]:=by
 apply udB 1048575 3141 9261 3142 3060 0 3141 0 3142 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3141 9261 12402 = ![29096573,180420573872,5167254650,189184457558937489,1416284445320647630959,58689160429169065785,55970409938520,8116464624870]:=by
 apply udB 1048575 3141 9261 9262 1570 1 3140 2 3140 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3141 9261 12403 = ![29096573,180420573872,5167254650,189184457558937489,1416284445320647630959,58689160429169065785,55970409938520,8116464624870]:=by
 rw[show (12403:ℕ)=12402+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x8
namespace ProximityPrize.SubmissionBinaryLower.Companion77x8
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
  ⟨3016,3142,1095,87,27,9265,21833,23455342965,282883575,657809119,657941083,5939999900000000000,true,110750317720,2,⟨true,879,5285709161,284,160,427845,9027280211,14246455651,0,0⟩,⟨true,879,5285709161,284,160,427845,9027280211,24012582795,0,0⟩,29118405,180628744658,5172190732,189402740192026538,1418498507167404703505,58769629384259174582,56047151202232,8126804070252,29096573,180420573872,5167254650,189184457558937489,1416284445320647630959,58689160429169065785,55970409938520,8116464624870,18871890128,61546977622858,18867340492,61523537898186,18853317600,61466376393630,19252921022,63105079703269,19219916742,62964812650311,37993208768,149633297518318,37942503066,149369525672074,20115830512,66667033557944,20067346250,66460606649325⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13009670025 3142 13004427150 3141 13499493439 (-2190) (-2016) (-2136) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5221143223457670199564) 19139810514089023 36878725993624386 18430067964112338 (-18423262037777634) (-6133513199406) (-3246948851677378) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5222322903232285891658) 19139809437515822 36879124128597472 18430467136779432 (-18422765379493666) (-5782475056272) (-3247140040099428) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5222813408953227592779) 19139618249093772 36879524099321932 18430867107503892 (-18422397187265122) (-5392366623648) (-3246757480620294) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10442286438978368338580) 38279620999081473 73757451931185520 36860135900207208 (-36846524047548036) (-12267026389452) (-6493897698418674) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10444645798527599722768) 38279618845935071 73758248201131692 36860934245541396 (-36845530730980100) (-11564950103184) (-6494280075262774) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10445626809969483125010) 38279236469090971 73759048142580612 36861734186990316 (-36844794346523012) (-10784733237936) (-6493514956304506) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤486111669+(-1)*t+(-2188)*n₀+(-2188)*n₁+(-2014)*n₃+(-2134)*E+(-3141)*tau)
  (row:0≤-272879761549004+1000000000*t+1926868606*n₀+962969645*n₁+(-962526767)*n₃+(-281591)*E+(-169635392)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x8

namespace ProximityPrize.SubmissionBinaryLower.Companion77x9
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
private theorem uwF:affineMoments 1048575 3140 9287 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3140 9287 9287 = ![24236024,130259528922,0,136586850076047170,870600530488206893595,0,0,0]:=by
 apply udB 1048575 3140 9287 3141 3073 0 3140 0 3141 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3140 9287 9288 = ![24239164,130288690102,0,136617427755437440,870884505396704331085,0,0,0]:=by
 rw[show (9288:ℕ)=9287+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 9287 12428 = ![29168964,181234064412,5162321710,190037463302830500,1425767541697568810160,58771166172225130855,56048616769280,8106135048510]:=by
 apply udB 1048575 3140 9287 9288 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3139 9283 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3139 9283 9284 = ![24220458,130133885268,0,136455103315634178,869479998686824832613,0,0,0]:=by
 apply udB 1048575 3139 9283 3140 3072 0 3139 0 3140 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3139 9283 12422 = ![29147118,181025461958,5157391910,189818728033493768,1423545233523440395038,58690706580724988455,55971884435420,8095815334890]:=by
 apply udB 1048575 3139 9283 9284 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 9283 12423 = ![29147118,181025461958,5157391910,189818728033493768,1423545233523440395038,58690706580724988455,55971884435420,8095815334890]:=by
 rw[show (12423:ℕ)=12422+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x9
namespace ProximityPrize.SubmissionBinaryLower.Companion77x9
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
  ⟨3024,3140,1102,84,27,9287,21847,23469132639,282713575,657809164,657941044,5939999900000000000,true,111482168735,2,⟨true,879,5288781046,284,160,427845,9027280263,14244150781,0,0⟩,⟨true,879,5288781046,284,160,427845,9027280263,24010661458,0,0⟩,29168964,181234064412,5162321710,190037463302830500,1425767541697568810160,58771166172225130855,56048616769280,8106135048510,29147118,181025461958,5157391910,189818728033493768,1423545233523440395038,58690706580724988455,55971884435420,8095815334890,18975171600,61958598263100,18970597800,61935018799500,18956531664,61877593902852,19357372566,63523853272845,19324257100,63382912326500,38289464471,151128465272815,38238512310,150862778307885,20179088860,66919765029145,20130514020,66712783853790⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13030641525 3140 13025398650 3139 13552478847 (-2204) (-2036) (-2150) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5231670882833842892584) 19173060182538922 36994103423339416 18488552059921192 (-18479882861972506) (-4605917093640) (-3242816676242690) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5232852194747127947910) 19173059104095556 36994503592253932 18488953269729772 (-18479387348372782) (-4252900773182) (-3243007499743360) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5233347660619371108820) 19172868280594886 36994905607584332 18489355285060172 (-18479015976679182) (-3860735183182) (-3242625670339420) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10463341757714711547698) 38346120335930726 73988206790440186 36977104091736010 (-36959765695851706) (-9211834180242) (-6485633347555580) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10465704381541281658350) 38346118179043994 73989007128269218 36977906511353170 (-36958774668652258) (-8505801539326) (-6486014994556920) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10466695313285767980170) 38345736532042654 73989811158930018 36978710542013970 (-36958031925265058) (-7721470359326) (-6485251335749040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤518126857+(-1)*t+(-2202)*n₀+(-2202)*n₁+(-2034)*n₃+(-2148)*E+(-3139)*tau)
  (row:0≤-272955956505186+1000000000*t+1929544903*n₀+964350178*n₁+(-963810619)*n₃+(-201241)*E+(-169125709)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x9

namespace ProximityPrize.SubmissionBinaryLower.Companion77x10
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
private theorem uwF:affineMoments 1048575 3140 9311 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3140 9311 9311 = ![24311396,130960375470,0,137321740126801070,877433909470650317355,0,0,0]:=by
 apply udB 1048575 3140 9311 3141 3085 0 3140 0 3141 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3140 9311 9312 = ![24314536,130989612010,0,137352396826803340,877719354004371453325,0,0,0]:=by
 rw[show (9312:ℕ)=9311+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 9311 12452 = ![29244336,182053301520,5162321710,190896494735036400,1435169529755844123840,58901080127914648855,56172512490320,8106135048510]:=by
 apply udB 1048575 3140 9311 9312 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3139 9307 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3139 9307 9308 = ![24295806,130834282608,0,137189522338184826,876306794555227930113,0,0,0]:=by
 apply udB 1048575 3139 9307 3140 3084 0 3139 0 3140 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3139 9307 12446 = ![29222466,181844099138,5157391910,190677130396272416,1432936459225902796698,58820496474053666455,56095661841260,8095815334890]:=by
 apply udB 1048575 3139 9307 9308 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 9307 12447 = ![29222466,181844099138,5157391910,190677130396272416,1432936459225902796698,58820496474053666455,56095661841260,8095815334890]:=by
 rw[show (12447:ℕ)=12446+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x10
namespace ProximityPrize.SubmissionBinaryLower.Companion77x10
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
  ⟨3032,3140,1110,82,27,9311,21871,23492367463,282713575,657809075,657940955,5939999900000000000,true,112428782195,2,⟨true,879,5294038694,284,160,427845,9027280352,14249408518,0,0⟩,⟨true,879,5294038694,284,160,427845,9027280352,24021176932,0,0⟩,29244336,182053301520,5162321710,190896494735036400,1435169529755844123840,58901080127914648855,56172512490320,8106135048510,29222466,181844099138,5157391910,190677130396272416,1432936459225902796698,58820496474053666455,56095661841260,8095815334890,19087946904,62419502987418,19083348876,62395774097586,19069233400,62338047696470,19471483290,63992947147815,19438244276,63851245243786,38626063263,152846018503327,38574828110,152578123738045,20266763160,67284539795235,20218057160,67076740688410⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13055807325 3140 13050564450 3139 13609658559 (-2220) (-2056) (-2166) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5246321203131391385022) 19222621367689948 37125096201332530 18554635345569170 (-18544455306484916) (-3421629401202) (-3242816119175290) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5247507447636709570840) 19222620286458706 37125499279167806 18555039467949670 (-18543958875138968) (-3065796950064) (-3243006942675960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5248008752929737702950) 19222429462958036 37125904212939806 18555444401721670 (-18543583855393368) (-2670712918464) (-3242625113272020) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10492642398287537678686) 38445242706157430 74250192346227270 37109270662931502 (-37088910584778358) (-6843258797166) (-6485632233420780) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10495014887298174050322) 38445240543694946 74250998501897822 37110078907692502 (-37087917722086462) (-6131593894890) (-6486013880422120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10496017497884230314542) 38444858896693606 74251808369441822 37110888775236502 (-37087167682595262) (-5341425831690) (-6485250221614240) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤550142049+(-1)*t+(-2218)*n₀+(-2218)*n₁+(-2054)*n₃+(-2164)*E+(-3139)*tau)
  (row:0≤-273014904017442+1000000000*t+1931384842*n₀+965301921*n₁+(-964684612)*n₃+(-138813)*E+(-168689623)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x10

namespace ProximityPrize.SubmissionBinaryLower.Companion77x11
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
private theorem uwF:affineMoments 1048575 3140 9329 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3140 9329 9329 = ![24367925,131487197490,0,137874152437686170,882582117641401490925,0,0,0]:=by
 apply udB 1048575 3140 9329 3141 3094 0 3140 0 3141 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3140 9329 9330 = ![24371065,131516490550,0,137904868403147440,882868666883189678755,0,0,0]:=by
 rw[show (9330:ℕ)=9329+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 9329 12470 = ![29300865,182668916460,5162321710,191542013082010500,1442248105186984952850,58998515594681787355,56265434281100,8106135048510]:=by
 apply udB 1048575 3140 9329 9330 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3139 9325 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3139 9325 9326 = ![24352317,131360767344,0,137741580981556137,881450050545132042819,0,0,0]:=by
 apply udB 1048575 3139 9325 3140 3093 0 3139 0 3140 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3139 9325 12464 = ![29278977,182459263754,5157391910,191322176544814727,1440006943066568569524,58917838894050174955,56188494895640,8095815334890]:=by
 apply udB 1048575 3139 9325 9326 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 9325 12465 = ![29278977,182459263754,5157391910,191322176544814727,1440006943066568569524,58917838894050174955,56188494895640,8095815334890]:=by
 rw[show (12465:ℕ)=12464+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x11
namespace ProximityPrize.SubmissionBinaryLower.Companion77x11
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
  ⟨3038,3140,1118,80,28,9329,21889,23510476883,283299263,657808962,657940842,5939999900000000000,true,113304805081,2,⟨true,879,5298114849,284,160,427845,9027280421,14272009044,0,0⟩,⟨true,879,5298114849,284,160,427845,9027280421,24057115833,0,0⟩,29300865,182668916460,5162321710,191542013082010500,1442248105186984952850,58998515594681787355,56265434281100,8106135048510,29278977,182459263754,5157391910,191322176544814727,1440006943066568569524,58917838894050174955,56188494895640,8095815334890,19172787620,62766767290010,19168171379,62742925943992,19154018856,62684972768901,19571655656,64405408610375,19538308380,64263038759850,38921906216,154359802500185,38870423025,154089967156515,20325337780,67528503513550,20276544260,67320157994845⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13074681675 3140 13069438800 3139 13660931951 (-2236) (-2076) (-2180) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5257311633879982291864) 19259790892412212 37223393450289166 18604196541237280 (-18592979307505944) (-2558840928820) (-3242815473371490) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5258503109099833225192) 19259789809090063 37223799440067806 18604603578302622 (-18592482005776658) (-2202051724874) (-3243006296872160) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5259010324062359666502) 19259598985589393 37224207292281406 18605011430516222 (-18592103337979058) (-1804414056874) (-3242624467468220) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10514623259768011865388) 38519581755545447 74446786843991100 37208393054192374 (-37185958586746642) (-5117681853714) (-6485630941813180) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10517006210207713732044) 38519579588901149 74447598823548380 37209207128323058 (-37184963983288070) (-4404103445822) (-6486012588814520) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10518020640132766614664) 38519197941899809 74448414527975580 37210022832750258 (-37184206647692870) (-3608828109822) (-6485248930006640) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤582542051+(-1)*t+(-2234)*n₀+(-2234)*n₁+(-2074)*n₃+(-2178)*E+(-3139)*tau)
  (row:0≤-273059267035936+1000000000*t+1932761676*n₀+966012712*n₁+(-965342009)*n₃+(-93479)*E+(-168364012)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x11

namespace ProximityPrize.SubmissionBinaryLower.Companion77x12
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
private theorem uwF:affineMoments 1048575 3140 9347 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3140 9347 9347 = ![24424454,132015037032,0,138427631696702420,887750231862008143995,0,0,0]:=by
 apply udB 1048575 3140 9347 3141 3103 0 3140 0 3141 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3140 9347 9348 = ![24427594,132044386612,0,138458406927622690,888037887945419907685,0,0,0]:=by
 rw[show (9348:ℕ)=9347+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 9347 12488 = ![29357394,183285548922,5162321710,192188598377115750,1449349938485280465360,59095951061448925855,56358356071880,8106135048510]:=by
 apply udB 1048575 3140 9347 9348 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3139 9343 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3139 9343 9344 = ![24408828,131888269278,0,138294706233320298,886613199846744832023,0,0,0]:=by
 apply udB 1048575 3139 9343 3140 3102 0 3139 0 3140 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3139 9343 12482 = ![29335488,183075445568,5157391910,191968289301749888,1447100667769129174848,59015181314046683455,56281327950020,8095815334890]:=by
 apply udB 1048575 3139 9343 9344 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 9343 12483 = ![29335488,183075445568,5157391910,191968289301749888,1447100667769129174848,59015181314046683455,56281327950020,8095815334890]:=by
 rw[show (12483:ℕ)=12482+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x12
namespace ProximityPrize.SubmissionBinaryLower.Companion77x12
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
  ⟨3044,3140,1126,79,28,9347,21907,23528195843,283299263,657808895,657940775,5939999900000000000,true,114181658983,2,⟨true,879,5302131929,284,160,427845,9027280489,14276026192,0,0⟩,⟨true,879,5302131929,284,160,427845,9027280489,24065150129,0,0⟩,29357394,183285548922,5162321710,192188598377115750,1449349938485280465360,59095951061448925855,56358356071880,8106135048510,29335488,183075445568,5157391910,191968289301749888,1447100667769129174848,59015181314046683455,56281327950020,8095815334890,19257850780,63115394507305,19253216290,63091440373325,19239026684,63033259870147,19657759744,64760440154368,19624319555,64617496209760,39218980245,155883819200755,39167248624,155612035097657,20398696890,67834338028215,20349793880,67625308228660⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13093556025 3140 13088313150 3139 13712205343 (-2252) (-2094) (-2196) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5268304960149875732784) 19296961752778240 37321740635415082 18653759023247546 (-18641588793059312) (-1773192080364) (-3242815054338490) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5269501666528490302576) 19296960667365184 37322149537404966 18654168975268274 (-18641089542548240) (-1413563231646) (-3243005877839160) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5270014791160515053086) 19296769843864514 37322560308060166 18654579745923474 (-18640707591503840) (-1013007122046) (-3242624048435220) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10536609912291087274618) 38593923476220992 74643481214093418 37307518018137558 (-37283177557779478) (-3546384157996) (-6485630103747180) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10539003325048316414202) 38593921305394880 74644299018073186 37308337922179014 (-37282179056757334) (-2827126460560) (-6486011750748520) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10540029574312365915222) 38593539658393540 74645120559383586 37309159463489414 (-37281415154668534) (-2026014241360) (-6485248091940640) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤614942053+(-1)*t+(-2250)*n₀+(-2250)*n₁+(-2092)*n₃+(-2194)*E+(-3139)*tau)
  (row:0≤-273103559114048+1000000000*t+1934135515*n₀+966720646*n₁+(-966001271)*n₃+(-52285)*E+(-168039675)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x12

namespace ProximityPrize.SubmissionBinaryLower.Companion77x13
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
private theorem uwF:affineMoments 1048575 3140 9359 3141 = ![4934511,10329576360,0,10831330366898820,25510490846638445805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3140 9359 9359 = ![24462140,132367495350,0,138797210618341670,891206719226965732875,0,0,0]:=by
 apply udB 1048575 3140 9359 3141 3109 0 3140 0 3141 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3140 9359 9360 = ![24465280,132396882610,0,138828025359567940,891495114390102393805,0,0,0]:=by
 rw[show (9360:ℕ)=9359+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 9359 12500 = ![29395080,183697202520,5162321710,192620247989481000,1454097434022752407200,59160908039293684855,56420303932400,8106135048510]:=by
 apply udB 1048575 3140 9359 9360 1570 1 3140 2 3138 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3139 9355 3140 = ![4931370,10319713620,0,10820988549234690,25478017539173077605,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3139 9355 9356 = ![24446502,132240502344,0,138664048961381322,890066370182918495769,0,0,0]:=by
 apply udB 1048575 3139 9355 3140 3108 0 3139 0 3140 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3139 9355 12494 = ![29373162,183486798554,5157391910,192399623699924912,1451842748122704802674,59080076260711022455,56343216652940,8095815334890]:=by
 apply udB 1048575 3139 9355 9356 1569 1 3138 2 3138 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 9355 12495 = ![29373162,183486798554,5157391910,192399623699924912,1451842748122704802674,59080076260711022455,56343216652940,8095815334890]:=by
 rw[show (12495:ℕ)=12494+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x13
namespace ProximityPrize.SubmissionBinaryLower.Companion77x13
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
  ⟨3048,3140,1134,78,28,9359,21919,23540008483,283299263,657808850,657940730,5939999900000000000,true,114985716615,2,⟨true,879,5304790291,284,160,427845,9027280534,14278684599,0,0⟩,⟨true,879,5304790291,284,160,427845,9027280534,24070466943,0,0⟩,29395080,183697202520,5162321710,192620247989481000,1454097434022752407200,59160908039293684855,56420303932400,8106135048510,29373162,183486798554,5157391910,192399623699924912,1451842748122704802674,59080076260711022455,56343216652940,8095815334890,19314683240,63348571469990,19310036564,63324541959502,19295822216,63266209596106,19715286716,64997895322145,19681784525,64854567842875,39474594963,157198289755607,39422650090,156924828767525,20442787516,68018308750120,20393818764,67808867706327⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13106138925 3140 13100896050 3139 13757572415 (-2268) (-2112) (-2212) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5275635391784073829064) 19321742311792498 37387331775854212 18686800731536188 (-18674040640032858) (-1275669320368) (-3242814773339890) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5276837626843367040506) 19321741224985504 37387743592681304 18687213600225032 (-18673539481197502) (-913174050570) (-3243005596840560) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5277356731393603438216) 19321550401484834 37388157281778104 18687627289321832 (-18673154246906302) (-509699499370) (-3242623767436620) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10551270775548340348978) 38643484594211834 74774663494871962 37373601434664610 (-37348081251677234) (-2551338638760) (-6485629541749980) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10553675245666926771862) 38643482420597846 74775487128526146 37374427172042298 (-37347078934006522) (-1826348099164) (-6486011188751320) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10554713454767399567282) 38643100773596506 74776314506719746 37375254550235898 (-37346308465424122) (-1019398996764) (-6485247529943440) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤647726865+(-1)*t+(-2266)*n₀+(-2266)*n₁+(-2110)*n₃+(-2210)*E+(-3139)*tau)
  (row:0≤-273133285052199+1000000000*t+1935049937*n₀+967191193*n₁+(-966441638)*n₃+(-26167)*E+(-167824144)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x13

namespace ProximityPrize.SubmissionBinaryLower.Companion77x19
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
private theorem uwF:affineMoments 1048575 3304 14365 3305 = ![5463165,12033531440,0,12618054212932280,31270692853199422910,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3304 14365 14365 = ![42010935,334914808270,0,351183228697169050,3412976153854786620290,0,0,0]:=by
 apply udB 1048575 3304 14365 3305 5530 0 3304 0 3305 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3304 14365 14366 = ![42014239,334962270230,0,351232996116419494,3413691062832319248350,0,0,0]:=by
 rw[show (14366:ℕ)=14365+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3304 14365 17670 = ![47472447,419383463114,6014034964,439754936422146422,4786316168480018014304,101007433155931445234,96328300844440,9936688586580]:=by
 apply udB 1048575 3304 14365 14366 1652 1 3304 2 3302 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3303 14361 3304 = ![5459860,12022611720,0,12606604072993140,31232861590840504350,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3303 14361 14362 = ![41989963,334674749232,0,350931508844304579,3409808967808984126074,0,0,0]:=by
 apply udB 1048575 3303 14361 3304 5529 0 3303 0 3304 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3303 14361 17664 = ![47444867,419021202332,6008576756,439375078891938471,4780834486267829130648,100887409004774681562,96213836767776,9924665974860]:=by
 apply udB 1048575 3303 14361 14362 1651 1 3302 2 3302 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3303 14361 17665 = ![47444867,419021202332,6008576756,439375078891938471,4780834486267829130648,100887409004774681562,96213836767776,9924665974860]:=by
 rw[show (17665:ℕ)=17664+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x19
namespace ProximityPrize.SubmissionBinaryLower.Companion77x19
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
  ⟨4817,3304,1156,714,0,14365,27581,29645635655,280839999,660496889,660635657,5939999900000000000,true,191722710398,2,⟨true,875,10841820459,175,147,427858,8989996261,19829719568,0,0⟩,⟨true,875,10841820459,175,147,427858,8989996261,35165546126,0,0⟩,47472447,419383463114,6014034964,439754936422146422,4786316168480018014304,101007433155931445234,96328300844440,9936688586580,47444867,419021202332,6008576756,439375078891938471,4780834486267829130648,100887409004774681562,96213836767776,9924665974860,56403007417,251220590469338,56390257923,251140054570202,56363888560,250986775487742,56403007417,251220590469338,56337525804,250833560043906,91313050839,474447847977042,91223638870,473828472293162,76922232514,377749231537370,76811212428,377024353868150⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18527271675 3304 18522028800 3303 19073987143 (-2312) (-884) (-2312) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8866974523077445732846) 31336767841536963 69658240236481430 34824782552777840 (-34142526595473928) 52547635392 (-3605044987780236) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8867991323598437201232) 31336766086076884 69658703545478364 34825247813107636 (-34141067640117552) 519758809132 (-3605267305120208) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8868568073785995249148) 31336543768736912 69659170462423516 34825714730052788 (-34140889113050288) 986675754284 (-3604822468486568) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17733949032730734145880) 62673535635629059 139316480367498622 69649565052830168 (-68285053139255150) 105095270784 (-7210089970102264) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17735982633772717082652) 62673532124708901 139317406985492490 69650495573489760 (-68282135228542398) 1039517618264 (-7210534604782208) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17737136134147833178484) 62673087490028957 139318340819382794 69651429407380064 (-68281778174407870) 1973351508568 (-7209644931514928) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤543291883+(-1)*t+(-2310)*n₀+(-2310)*n₁+(-882)*n₃+(-2310)*E+(-3303)*tau)
  (row:0≤-283010414358389+1000000000*t+2222937275*n₀+1111345124*n₁+(-1089491204)*n₃+31488*E+(-115035732)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x19

namespace ProximityPrize.SubmissionBinaryLower.Companion77x25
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
private theorem uwF:affineMoments 1048575 3028 13601 3029 = ![4588935,9263530120,0,9713501463813940,22061790199687411225,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3028 13601 13601 = ![36606237,275471390242,0,288852359925047866,2655654226517150860873,0,0,0]:=by
 apply udB 1048575 3028 13601 3029 5286 0 3028 0 3029 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3028 13601 13602 = ![36609265,275512574070,0,288895544252910088,2656241576560404942295,0,0,0]:=by
 rw[show (13602:ℕ)=13601+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3028 13601 16630 = ![41193657,342494361012,4629471350,359130962241257916,3684888167915959946778,73374671296036195855,69975616249660,7010176418310]:=by
 apply udB 1048575 3028 13601 13602 1514 1 3028 2 3026 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3027 13597 3028 = ![4585906,9254358308,0,9703884135631946,22032668929952333393,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3027 13597 13598 = ![36586581,275259971888,0,288630671970257681,2653023368218238082983,0,0,0]:=by
 apply udB 1048575 3027 13597 3028 5285 0 3027 0 3028 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3027 13597 16624 = ![41167945,342177665154,4624886958,358798882941461079,3680380720972153496324,73280188178462810735,69885510027928,7000922060002]:=by
 apply udB 1048575 3027 13597 13598 1513 1 3026 2 3026 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3027 13597 16625 = ![41167945,342177665154,4624886958,358798882941461079,3680380720972153496324,73280188178462810735,69885510027928,7000922060002]:=by
 rw[show (16625:ℕ)=16624+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x25
namespace ProximityPrize.SubmissionBinaryLower.Companion77x25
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
  ⟨4567,3028,1071,720,204,13601,25713,27632028603,376860351,497533529,497660705,5939999900000000000,true,154607913516,2,⟨true,1161,11192632956,158,114,427891,11933900196,23124436000,0,0⟩,⟨true,1161,11192632956,158,114,427891,11933900196,40283023181,0,0⟩,41193657,342494361012,4629471350,359130962241257916,3684888167915959946778,73374671296036195855,69975616249660,7010176418310,41167945,342177665154,4624886958,358798882941461079,3680380720972153496324,73280188178462810735,69885510027928,7000922060002,46864083048,195843567060927,46852466990,195775426537311,46829396683,195649157511723,51698323170,222784935291087,51636814669,222432351729307,75055978563,365362104856275,74977570498,364853174560833,65051255328,301900945169727,64952452274,301290303319777⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17436753675 3028 17431510800 3027 17979181303 (-2142) (-702) (-1734) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5813876343563215001108) 20482090615190971 45906516227576942 22950266436543768 (-22428328924768110) 167773396090616 (-2280821752876818) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5814642511596762463796) 20482089091977006 45906876399586992 22950628315756536 (-22427114723559476) 167554217035144 (-2280992873694264) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5815093474712727241930) 20481917971159560 45907239730990560 22950991647160104 (-22426995648561668) 167848342457080 (-2280650462436868) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11627752675441638810436) 40964181189213997 91813032362884766 45900532826959032 (-44856657804456626) 335546791843816 (-4561643501169244) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11629285011508733735812) 40964178142786067 91813752706904866 45901256585384568 (-44854229402039358) 335108433732872 (-4561985742804136) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11630186937740663292080) 40963835901151175 91814479369712002 45901983248191704 (-44853991252043742) 335696684576744 (-4561300920289344) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤538964043+(-1)*t+(-2140)*n₀+(-2140)*n₁+(-700)*n₃+(-1732)*E+(-3027)*tau)
  (row:0≤-283913794095803+1000000000*t+2241355542*n₀+1120549717*n₁+(-1094964864)*n₃+8194900*E+(-111349325)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x25

namespace ProximityPrize.SubmissionBinaryLower.Companion77x52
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
private theorem uwF:affineMoments 1048575 2956 12847 2957 = ![4373403,8618519512,0,9037159788035644,20037642540022031659,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2956 12847 12847 = ![33613188,239656683162,0,251297959028240874,2184172157859838546669,0,0,0]:=by
 apply udB 1048575 2956 12847 2957 4945 0 2956 0 2957 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2956 12847 12848 = ![33616144,239694658894,0,251337779427055284,2184683730523407271939,0,0,0]:=by
 rw[show (12848:ℕ)=12847+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2956 12847 15804 = ![37985112,300129864584,4307073794,314708616623666936,3063505847807733638464,64696971819456473281,61699908321008,6366931289490]:=by
 apply udB 1048575 2956 12847 12848 1478 1 2956 2 2954 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2955 12843 2956 = ![4370446,8609778620,0,9027994311577190,20010549391610841635,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2955 12843 12844 = ![33594430,239464642700,0,251096590243131590,2181906171493940522675,0,0,0]:=by
 apply udB 1048575 2955 12843 2956 4944 0 2955 0 2956 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2955 12843 15798 = ![37960442,299840039642,4302704826,314404713490545600,3059583440803476604810,64611042442997951705,61617959591188,6358321510870]:=by
 apply udB 1048575 2955 12843 12844 1477 1 2954 2 2954 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2955 12843 15799 = ![37960442,299840039642,4302704826,314404713490545600,3059583440803476604810,64611042442997951705,61617959591188,6358321510870]:=by
 rw[show (15799:ℕ)=15798+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x52
namespace ProximityPrize.SubmissionBinaryLower.Companion77x52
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
  ⟨4273,2956,1099,611,205,12847,24671,26410303435,371326039,504947331,505071483,5939999900000000000,true,145909081185,2,⟨true,1144,10975676496,154,115,427890,11758901079,22732480423,0,0⟩,⟨true,1144,10975676496,154,115,427890,11758901079,39586609256,0,0⟩,37985112,300129864584,4307073794,314708616623666936,3063505847807733638464,64696971819456473281,61699908321008,6366931289490,37960442,299840039642,4302704826,314404713490545600,3059583440803476604810,64611042442997951705,61617959591188,6358321510870,39623947665,156972673945017,39613948361,156916348332113,39593058148,156808443057407,44032440275,180184713813277,43977054766,179883573373755,66162548012,308761315972543,66090429505,308312602535225,53496813256,232822546501319,53409536761,232317818031825⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16570630725 2956 16565387850 2955 17228392775 (-2198) (-976) (-1788) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5418037884933463459774) 19167723879598892 42187467862150658 21090769243078768 (-20631202424109810) 151036660226064 (-2206038299987686) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5418841427364476802048) 19167722475062538 42187820331930870 21091123258734742 (-20630154484446610) 150849299035026 (-2206197500066248) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5419281707208003773578) 19167563274983976 42188175642622438 21091478569426310 (-20629996712274194) 151138332482034 (-2205878938257308) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10836075759137529716702) 38335447721237342 84374935640752286 42181538444388932 (-41262404807361008) 302073320152828 (-4412076595606404) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10837682843999556401250) 38335444912164634 84375640580312710 42182246475700880 (-41260308928034608) 301698597770752 (-4412394995763528) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10838563403686610344310) 38335126512007510 84376351201695846 42182957097084016 (-41259993383689776) 302276664664768 (-4411757872145648) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤654251425+(-1)*t+(-2196)*n₀+(-2196)*n₁+(-974)*n₃+(-1786)*E+(-2955)*tau)
  (row:0≤-282732199576595+1000000000*t+2201020261*n₀+1100374281*n₁+(-1076296586)*n₃+7885082*E+(-115083820)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x52

namespace ProximityPrize.SubmissionBinaryLower.Companion77x59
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
private theorem uwF:affineMoments 1048575 2890 13491 2891 = ![4180386,8054210360,0,8445439601131820,18307601695353502805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2890 13491 13491 = ![34819686,259005399660,0,271586538655249320,2474386259009856769305,0,0,0]:=by
 apply udB 1048575 2890 13491 2891 5300 0 2890 0 2891 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2890 13491 13492 = ![34822576,259044388650,0,271627421531263965,2474937809890170345000,0,0,0]:=by
 rw[show (13492:ℕ)=13491+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2890 13491 16382 = ![38998626,319408494910,4025015710,334923706206986650,3391906881059016431690,63038894608671343355,60118640376120,5817153432510]:=by
 apply udB 1048575 2890 13491 13492 1445 1 2890 2 2888 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2889 13487 2890 = ![4177495,8045855370,0,8436678771670065,18282282898209030855,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2889 13487 13488 = ![34800416,258801646628,0,271372888362872436,2471882662894480121958,0,0,0]:=by
 apply udB 1048575 2889 13487 2890 5299 0 2889 0 2890 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2889 13487 16376 = ![38973576,319105895208,4020839660,334606407780139776,3387667656843448774368,62954517568284037830,60038172071560,5809107577140]:=by
 apply udB 1048575 2889 13487 13488 1444 1 2888 2 2888 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2889 13487 16377 = ![38973576,319105895208,4020839660,334606407780139776,3387667656843448774368,62954517568284037830,60038172071560,5809107577140]:=by
 rw[show (16377:ℕ)=16376+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x59
namespace ProximityPrize.SubmissionBinaryLower.Companion77x59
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
  ⟨4483,2890,1130,568,251,13491,25051,26752161257,392657687,477548120,477669500,5939999900000000000,true,155358330805,2,⟨true,1210,10975203013,156,110,427895,12433369430,23406475291,0,0⟩,⟨true,1210,10975203013,156,110,427895,12433369430,40597365469,0,0⟩,38998626,319408494910,4025015710,334923706206986650,3391906881059016431690,63038894608671343355,60118640376120,5817153432510,38973576,319105895208,4020839660,334606407780139776,3387667656843448774368,62954517568284037830,60038172071560,5809107577140,43399389566,176538547333063,43388069059,176474451529377,43366336407,176358331028898,49038640200,207364604855490,48979370782,207030921630898,71658297921,343702296703773,71582313439,343216344856505,56681173546,251246857106015,56591050644,250714852501122⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17176707075 2890 17171464200 2889 17978579799 (-2260) (-1124) (-1758) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5297091262204274959304) 18611438686687608 41507605243462796 20751063447896490 (-20166093307527222) 211310296434258 (-1994204466595790) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5297847799413423095664) 18611437244665296 41507951491534796 20751411304184738 (-20165085942746080) 210958528692342 (-1994353237663210) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5298283776314080518899) 18611288473597876 41508300692835796 20751760505485738 (-20164912269178680) 211230164040642 (-1994055541014520) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10594182513316882871854) 37222877334401640 83015210400006542 41502126852339234 (-40332186572825504) 422620592425752 (-3988408929015530) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10595695587735179144574) 37222874450357016 83015902896150542 41502822564915730 (-40330171843263220) 421917056941920 (-3988706471150370) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10596567541536493991044) 37222576908222176 83016601298752542 41503520967517730 (-40329824496128420) 422460327638520 (-3988111077852990) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤798395699+(-1)*t+(-2258)*n₀+(-2258)*n₁+(-1122)*n₃+(-1756)*E+(-2889)*tau)
  (row:0≤-284681508841295+1000000000*t+2230276583*n₀+1115010179*n₁+(-1083476745)*n₃+11349363*E+(-107142127)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x59

namespace ProximityPrize.SubmissionBinaryLower.Companion77x60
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
private theorem uwF:affineMoments 1048575 2934 11931 2935 = ![4308580,8427582480,0,8836948085174760,19447913498448353070,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2934 11931 11931 = ![30707342,204636383294,0,214576552678329522,1735288792857901716444,0,0,0]:=by
 apply udB 1048575 2934 11931 2935 4498 0 2934 0 2935 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2934 11931 11932 = ![30710276,204671388848,0,214613258622812361,1735726731481526468553,0,0,0]:=by
 rw[show (11932:ℕ)=11931+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2934 11931 14866 = ![35014454,260236174250,4211637684,272877095056741854,2490042146753846610210,59169582779107360674,56428574061264,6179524853460]:=by
 apply udB 1048575 2934 11931 11932 1467 1 2934 2 2932 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2933 11927 2934 = ![4305645,8418971190,0,8827918506068655,19421420713351041000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2933 11927 11928 = ![30689544,204464534958,0,214396356848706222,1733390914590338974593,0,0,0]:=by
 apply udB 1048575 2933 11927 2934 4497 0 2933 0 2934 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2933 11927 14860 = ![34990788,259972805652,4207333506,272600933381301504,2486686159317828397944,59089260423225494937,56351972608332,6171105882270]:=by
 apply udB 1048575 2933 11927 11928 1466 1 2932 2 2932 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2933 11927 14861 = ![34990788,259972805652,4207333506,272600933381301504,2486686159317828397944,59089260423225494937,56351972608332,6171105882270]:=by
 rw[show (14861:ℕ)=14860+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x60
namespace ProximityPrize.SubmissionBinaryLower.Companion77x60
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
  ⟨3929,2934,1120,555,181,11931,23667,25280953477,355399527,527551532,527674760,5939999900000000000,true,136408296080,2,⟨true,1095,10644591670,152,119,427886,11255326816,21897821334,0,0⟩,⟨true,1095,10644591670,152,119,427886,11255326816,38169076056,0,0⟩,35014454,260236174250,4211637684,272877095056741854,2490042146753846610210,59169582779107360674,56428574061264,6179524853460,34990788,259972805652,4207333506,272600933381301504,2486686159317828397944,59089260423225494937,56351972608332,6171105882270,32604132855,121758253790020,32595916860,121713602326010,32577168128,121623051955195,36095212890,138924677914555,36046457258,138676052256595,57292551015,254909161437540,57226930943,254520116061932,43917939945,179480922755975,43840685400,179062933720482⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15587067375 2934 15581824500 2933 16300586119 (-2240) (-1130) (-1878) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5183496988620176641520) 18459183702518412 39557175150025396 19775511821442034 (-19426686156206138) 113750503363934 (-2270620137419472) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5184369471939092952580) 18459182407859256 39557529349877138 19775867408699944 (-19425726997563196) 113670989006256 (-2270775808759194) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5184809652929464167937) 18459026736519534 39557886080149778 19776224138972584 (-19425547039881016) 113970069118764 (-2270464306825164) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10366993967415184376886) 36918367370046036 79114350225067598 39551023605398338 (-38853372275587630) 227501006512116 (-4541240270534766) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10368738934053016999006) 36918364780727724 79115058624771082 39551734779914158 (-38851453958301746) 227341977796760 (-4541551613214210) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10369619296033759429720) 36918053438048280 79115772085316362 39552448240459438 (-38851094042937386) 227940138021776 (-4540928609346150) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤709953079+(-1)*t+(-2238)*n₀+(-2238)*n₁+(-1128)*n₃+(-1876)*E+(-2933)*tau)
  (row:0≤-280882366793441+1000000000*t+2143011384*n₀+1071358683*n₁+(-1052359609)*n₃+6174305*E+(-123000089)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x60

namespace ProximityPrize.SubmissionBinaryLower.Companion77x61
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
private theorem uwF:affineMoments 1048575 2936 12797 2937 = ![4314453,8444822672,0,8855025710881064,19500980371787823194,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2936 12797 12797 = ![33268343,236210600822,0,247684484037444034,2144221154806343674334,0,0,0]:=by
 apply udB 1048575 2936 12797 2937 4930 0 2936 0 2937 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2936 12797 12798 = ![33271279,236248172814,0,247723881084646854,2144725318819398161874,0,0,0]:=by
 rw[show (12798:ℕ)=12797+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2936 12797 15734 = ![37581327,295624111914,4220254844,309983997990228246,3004595375675038927704,63127340814915692406,60202989874248,6196388635580]:=by
 apply udB 1048575 2936 12797 12798 1468 1 2936 2 2934 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2935 12793 2936 = ![4311516,8436199640,0,8845983819413180,19474433378438115770,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2935 12793 12794 = ![33249675,236020353560,0,247484995556562155,2141985824223761445350,0,0,0]:=by
 apply udB 1048575 2935 12793 2936 4929 0 2935 0 2936 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2935 12793 15728 = ![37556787,295337182172,4215944796,309683130690807575,3000729544026816830720,63042977030653727310,60122534211168,6187952435940]:=by
 apply udB 1048575 2935 12793 12794 1467 1 2934 2 2934 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2935 12793 15729 = ![37556787,295337182172,4215944796,309683130690807575,3000729544026816830720,63042977030653727310,60122534211168,6187952435940]:=by
 rw[show (15729:ℕ)=15728+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x61
namespace ProximityPrize.SubmissionBinaryLower.Companion77x61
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
  ⟨4234,2936,1131,544,214,12797,24541,26207902167,374897231,500144718,500268030,5939999900000000000,true,148739381713,2,⟨true,1155,10891572530,154,114,427891,11871811337,22761286715,0,0⟩,⟨true,1155,10891572530,154,114,427891,11871811337,39587766324,0,0⟩,37581327,295624111914,4220254844,309983997990228246,3004595375675038927704,63127340814915692406,60202989874248,6196388635580,37556787,295337182172,4215944796,309683130690807575,3000729544026816830720,63042977030653727310,60122534211168,6187952435940,38617493211,151702812901684,38607684665,151647985425640,38587135431,151542757990398,43151321500,175392438533842,43096677711,175097327277540,65624511015,305423903158470,65552792686,304978870352558,50669899435,216653556356052,50585573440,216174756973430⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16497230475 2936 16491987600 2935 17247437263 (-2262) (-1174) (-1834) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5309994395186278718698) 18783533155691746 41104110275148408 20549139206320740 (-20080662684132984) 160662073376964 (-2155588369897412) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5310826983805541850484) 18783531766090627 41104468216143040 20549498667958688 (-20079679220890230) 160459678596934 (-2155744359854864) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5311273838775984042392) 18783375776133175 41104828941300352 20549859393116000 (-20079492001025206) 160752149834118 (-2155432220468184) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10619988779756148313904) 37567066273826705 82208220468111622 41098278371554754 (-40161325328115784) 321324146432500 (-4311176735484776) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10621653956994674577476) 37567063494624467 82208936350100886 41098997294830650 (-40159358401630276) 320919356872440 (-4311488715399680) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10622547666935558961292) 37566751514709563 82209657800415510 41099718745145274 (-40158983961900228) 321504299346808 (-4310864436626320) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤746689923+(-1)*t+(-2260)*n₀+(-2260)*n₁+(-1172)*n₃+(-1832)*E+(-2935)*tau)
  (row:0≤-282764913196121+1000000000*t+2188363215*n₀+1094045871*n₁+(-1069002651)*n₃+8558174*E+(-114751988)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x61

namespace ProximityPrize.SubmissionBinaryLower.Companion77x68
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
private theorem uwF:affineMoments 1048575 2984 15625 2985 = ![4456605,8865672880,0,9296318507309560,20807484898985622670,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2984 15625 15625 = ![42180685,359869378400,0,377349972748045640,3972023615473989420590,0,0,0]:=by
 apply udB 1048575 2984 15625 2985 6320 0 2984 0 2985 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2984 15625 15626 = ![42183669,359916003400,0,377398862552970004,3972787518675932608090,0,0,0]:=by
 rw[show (15626:ℕ)=15625+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2984 15625 18610 = ![46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260]:=by
 apply udB 1048575 2984 15625 15626 1492 1 2984 2 2982 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2983 15621 2984 = ![4453620,8856765640,0,9286978602580180,20779614623273152750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2983 15621 15622 = ![42159093,359611931382,0,377080020292209639,3968408950314393688084,0,0,0]:=by
 apply udB 1048575 2983 15621 2984 6319 0 2983 0 2984 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2983 15621 18604 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 apply udB 1048575 2983 15621 15622 1491 1 2982 2 2982 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2983 15621 18605 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 rw[show (18605:ℕ)=18604+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x68
namespace ProximityPrize.SubmissionBinaryLower.Companion77x68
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
  ⟨5312,2984,1060,953,293,15625,27561,29674122999,425246583,440974128,441099456,5939999900000000000,true,176700207010,2,⟨true,1310,11106026431,171,105,427900,13463833450,24567762729,0,0⟩,⟨true,1310,11106026431,171,105,427900,13463833450,42404713908,0,0⟩,46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260,46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620,65001270212,301557200284918,64984447928,301452833484382,64957201860,301284487838802,73243697455,353680387222370,73166567678,353183761379770,97246748462,518093083504698,97153566909,517431755958516,93687447925,492593573956890,93563655603,491722900999632⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19512932175 2984 19507689300 2983 20133148159 (-2120) (-214) (-1534) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5931933183811502645820) 20552592944092826 48053351842066540 24024066595868836 (-23123617895110652) 293873463444256 (-1963199271887628) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5932519074400683032076) 20552591219588057 48053697306608854 24024414076620182 (-23122100385846574) 293226948161664 (-1963363039687600) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5932964774024685650648) 20552427451788085 48054046531529174 24024763301540502 (-23122065133897070) 293479642042688 (-1963035339358920) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11863866354172090910628) 41105185841577415 96106703575160742 48048133137257470 (-46247235737782926) 587746926221644 (-3926398539323128) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11865038135350451683140) 41105182392567877 96107394504245370 48048828098760162 (-46244200719254770) 586453895656460 (-3926726074923072) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11865929534598456920284) 41104854856967933 96108092954086010 48049526548600802 (-46244130215355762) 586959283418508 (-3926070674265712) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤616871599+(-1)*t+(-2118)*n₀+(-2118)*n₁+(-212)*n₃+(-1532)*E+(-2983)*tau)
  (row:0≤-288674982665414+1000000000*t+2338121353*n₀+1168950990*n₁+(-1125027497)*n₃+14279069*E+(-95513410)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x68

namespace ProximityPrize.SubmissionBinaryLower.Companion77x74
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
private theorem uwF:affineMoments 1048575 3074 9369 3075 = ![4729350,9692014600,0,10162799363187700,23432874631670039275,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3074 9369 9369 = ![24080253,130083659188,0,136402438349548828,875817088353459258988,0,0,0]:=by
 apply udB 1048575 3074 9369 3075 3147 0 3074 0 3075 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3074 9369 9370 = ![24083327,130112459494,0,136432637625689577,876100025371621936369,0,0,0]:=by
 rw[show (9370:ℕ)=9369+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3074 9369 12444 = ![28808065,179222173210,4843643394,187927846002880690,1413950628895814447835,55391996238288973769,52825985174836,7445890216450]:=by
 apply udB 1048575 3074 9369 9370 1537 1 3074 2 3072 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3073 9365 3074 = ![4726275,9682562050,0,10152887660297725,23402406056986256125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3073 9365 9366 = ![24064737,129958128032,0,136270809551160341,874691519641725893933,0,0,0]:=by
 apply udB 1048575 3073 9365 3074 3146 0 3073 0 3074 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3073 9365 12438 = ![28786401,179015430048,4838918656,187711060339471893,1411744599463365703725,55315131189102125312,52752680867840,7436207654400]:=by
 apply udB 1048575 3073 9365 9366 1536 1 3072 2 3072 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3073 9365 12439 = ![28786401,179015430048,4838918656,187711060339471893,1411744599463365703725,55315131189102125312,52752680867840,7436207654400]:=by
 rw[show (12439:ℕ)=12438+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x74
namespace ProximityPrize.SubmissionBinaryLower.Companion77x74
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
  ⟨3031,3074,1231,106,38,9369,21665,23190414217,283546143,657812661,657941769,5939999900000000000,true,120716186965,2,⟨true,879,5225984635,284,160,427845,9027279200,14207685998,0,0⟩,⟨true,879,5225984635,284,160,427845,9027279200,23924565547,0,0⟩,28808065,179222173210,4843643394,187927846002880690,1413950628895814447835,55391996238288973769,52825985174836,7445890216450,28786401,179015430048,4838918656,187711060339471893,1411744599463365703725,55315131189102125312,52752680867840,7436207654400,18770558660,60806742304490,18765963664,60783335394866,18752054405,60726874317865,19303759365,62980630914300,19270770688,62840785847567,40558198472,162418743663728,40505463274,162139061400896,20280045347,67007142881603,20231460005,66800402062840⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13047418725 3074 13042175850 3073 14114216183 (-2462) (-2250) (-2386) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5176932469972629843784) 18935879911847409 36589284532240920 18290024215012596 (-18264009035963184) 5950642198712 (-3107943371318840) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5178160709860150221270) 18935878846750572 36589713105022766 18290453817079608 (-18263463109381128) 6312771892008 (-3108122411309112) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5178722767992310272121) 18935699806760300 36590143500306138 18290884212362980 (-18263069774942628) 6729881212124 (-3107764156513262) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10353864932075548993228) 37871759794908417 73178569008858904 36580048402220774 (-36528018044161380) 11901284388410 (-6215886737912942) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10356321411850589748200) 37871757664714743 73179426154422596 36580907606354798 (-36526926190997268) 12625543775002 (-6216244817893486) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10357445528114909849902) 37871399584734199 73180286944989340 36581768396921542 (-36526139522120268) 13459762415234 (-6215528308301786) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤1063088113+(-1)*t+(-2460)*n₀+(-2460)*n₁+(-2248)*n₃+(-2384)*E+(-3073)*tau)
  (row:0≤-273490065233892+1000000000*t+1932336968*n₀+965947493*n₁+(-964477957)*n₃+355677*E+(-164121894)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x74

namespace ProximityPrize.SubmissionBinaryLower.Companion77x75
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
private theorem uwF:affineMoments 1048575 3030 10645 3031 = ![4594996,9281891920,0,9732755179068040,22120119333226887910,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3030 10645 10645 = ![27669223,167051920936,0,175166428402833940,1270161202973830469305,0,0,0]:=by
 apply udB 1048575 3030 10645 3031 3807 0 3030 0 3031 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3030 10645 10646 = ![27672253,167084175286,0,175200249503296255,1270521228588251812480,0,0,0]:=by
 rw[show (10646:ℕ)=10645+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3030 10645 13676 = ![32262703,220588164756,4638649220,231303185989092000,1926884087056897978615,59147099577350460610,56407133603320,7028712656420]:=by
 apply udB 1048575 3030 10645 10646 1515 1 3030 2 3028 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3029 10641 3030 = ![4591965,9272707990,0,9723125144260255,22090940327759299360,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3029 10641 10642 = ![27652519,166903126760,0,175010406586568159,1268669868946406452340,0,0,0]:=by
 apply udB 1048575 3029 10641 3030 3806 0 3029 0 3030 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3029 10641 13670 = ![32239939,220351921750,4634058770,231055467529677289,1924112063296655664555,59066700854624959885,56330459320000,7019439948430]:=by
 apply udB 1048575 3029 10641 10642 1514 1 3028 2 3028 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3029 10641 13671 = ![32239939,220351921750,4634058770,231055467529677289,1924112063296655664555,59066700854624959885,56330459320000,7019439948430]:=by
 rw[show (13671:ℕ)=13670+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x75
namespace ProximityPrize.SubmissionBinaryLower.Companion77x75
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
  ⟨3491,3030,1138,238,102,10645,22765,24382853565,317290175,590819385,590946645,5939999900000000000,true,126110314431,2,⟨true,978,10762063392,145,130,427875,10050364076,20810330316,0,0⟩,⟨true,978,10762063392,145,130,427875,10050364076,36596573676,0,0⟩,32262703,220588164756,4638649220,231303185989092000,1926884087056897978615,59147099577350460610,56407133603320,7028712656420,32239939,220351921750,4634058770,231055467529677289,1924112063296655664555,59066700854624959885,56330459320000,7019439948430,25549332626,89481026708390,25543130849,89448020968080,25526567815,89374196007335,27271003631,97238098192828,27230032199,97046171394180,48330642245,203924901059920,48271736617,203594572416768,29664656195,108287967108820,29603459909,107996185450815⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14339263125 3030 14334020250 3029 15082599511 (-2276) (-1800) (-2072) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5276802251427526820958) 19047760451536009 39135629525764918 19564254184962500 (-19445652976426972) 39395974663540 (-2712073346474230) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5277829674752175678490) 19047759258658266 39136013879758482 19564639764620580 (-19445001276978180) 39567091314046 (-2712244806648720) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5278315594931145896235) 19047587798483776 39136400450733882 19565026335595980 (-19444695553008180) 39919013572846 (-2711901716453090) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10553604493924013856848) 38095520870832079 78271258985289818 39128508336811050 (-38891305919940608) 78791949260372 (-5424146688358010) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10555659340573311571912) 38095518485076593 78272027693276946 39129279496127210 (-38890002521043024) 79134182561384 (-5424489608706990) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10556631180931252007402) 38095175564727613 78272800835227746 39130052638078010 (-38889391073103024) 79838027078984 (-5423803428315730) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤739700641+(-1)*t+(-2274)*n₀+(-2274)*n₁+(-1798)*n₃+(-2070)*E+(-3029)*tau)
  (row:0≤-277112271107250+1000000000*t+2054665295*n₀+1027166288*n₁+(-1020847703)*n₃+2096074*E+(-142374954)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x75

namespace ProximityPrize.SubmissionBinaryLower.Companion77x80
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
private theorem uwF:affineMoments 1048575 3122 9299 3123 = ![4878126,10153006248,0,10646183449993476,24930700094022222423,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3122 9299 9299 = ![24162686,129919767672,0,136230585211786484,869147706166772673639,0,0,0]:=by
 apply udB 1048575 3122 9299 3123 3088 0 3122 0 3123 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3122 9299 9300 = ![24165808,129948799150,0,136261026888958453,869430783322794813370,0,0,0]:=by
 rw[show (9300:ℕ)=9299+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3122 9299 12422 = ![29039250,180341001150,5074064842,189101019957850650,1418572234188203146050,57782355317779792777,55105612090760,7921883125002]:=by
 apply udB 1048575 3122 9299 9300 1561 1 3122 2 3120 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3121 9295 3122 = ![4875003,10143256242,0,10635959842327029,24898781990887574889,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3121 9295 9296 = ![24147144,129794345184,0,136099070360325912,868028594890407737556,0,0,0]:=by
 apply udB 1048575 3121 9295 3122 3087 0 3121 0 3122 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3121 9295 12416 = ![29017464,180133160984,5069191400,188883084004298432,1416358939904051127936,57702938192918816980,55029873931760,7911739868760]:=by
 apply udB 1048575 3121 9295 9296 1560 1 3120 2 3120 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3121 9295 12417 = ![29017464,180133160984,5069191400,188883084004298432,1416358939904051127936,57702938192918816980,55029873931760,7911739868760]:=by
 rw[show (12417:ℕ)=12416+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x80
namespace ProximityPrize.SubmissionBinaryLower.Companion77x80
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
  ⟨3034,3122,1138,88,26,9299,21787,23416195849,280597887,661102990,661234114,5939999900000000000,true,113581344111,2,⟨true,874,11183767308,134,142,427863,8982130982,20163801138,0,0⟩,⟨true,874,11183767308,134,142,427863,8982130982,35837630023,0,0⟩,29039250,180341001150,5074064842,189101019957850650,1418572234188203146050,57782355317779792777,55105612090760,7921883125002,29017464,180133160984,5069191400,188883084004298432,1416358939904051127936,57702938192918816980,55029873931760,7911739868760,19033328730,62108016860730,19028724635,62084333396050,19014651426,62026868066199,19401475080,63615854602335,19368330751,63474823366724,39095078715,155138707201436,39043480475,154867984997140,20296262490,67315724925036,20247549920,67107973266100⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13024350075 3122 13019107200 3121 13733005391 (-2276) (-2100) (-2224) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5238934528996245348076) 19183351963386520 37201853328293596 18594287273949150 (-18583400271870112) (-1491759643112) (-3221796690463022) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5240118924409048661188) 19183350889740352 37202261876488148 18594696863561168 (-18582892955021082) (-1128281154702) (-3221984250544822) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5240640143672692740867) 19183163329658552 37202672278785852 18595107265858872 (-18582514288577682) (-727255359406) (-3221608950063868) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10477869050068156603478) 38366703897755576 74403706600314498 37188574519772024 (-37166800515630304) (-2983519283930) (-6443593376052602) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10480237840893763229702) 38366701750463240 74404523696703602 37189393698996060 (-37165785881932244) (-2256562307110) (-6443968496216202) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10481280279421051389060) 38366326630299640 74405344501299010 37190214503591468 (-37165028549045444) (-1454510716518) (-6443217895254294) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤704946451+(-1)*t+(-2274)*n₀+(-2274)*n₁+(-2098)*n₃+(-2222)*E+(-3121)*tau)
  (row:0≤-273189585565607+1000000000*t+1939339876*n₀+969345248*n₁+(-968688723)*n₃+(-37887)*E+(-167939386)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x80

namespace ProximityPrize.SubmissionBinaryLower.Companion77x99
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
private theorem uwF:affineMoments 1048575 3230 17273 3231 = ![5221296,11243190720,0,11789323087628640,28562582510552287560,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3230 17273 17273 = ![50583977,476278718502,0,499413878382248390,5809028384839178187345,0,0,0]:=by
 apply udB 1048575 3230 17273 3231 7021 0 3230 0 3231 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3230 17273 17274 = ![50587207,476334510292,0,499472380253232805,5810038887656691987640,0,0,0]:=by
 rw[show (17274:ℕ)=17273+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3230 17273 20504 = ![55803657,572057236662,5618985520,599844826823899350,7655060347142290000185,111288189870474780760,106132802595680,9076065708720]:=by
 apply udB 1048575 3230 17273 17274 1615 1 3230 2 3228 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3229 17269 3230 = ![5218065,11232754590,0,11778380027831955,28527236427408995010,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3229 17269 17270 = ![50560245,475967432010,0,499087471209892635,5804208690439884848130,0,0,0]:=by
 apply udB 1048575 3229 17269 3230 7020 0 3229 0 3230 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3229 17269 20498 = ![55773465,571608297260,5613769070,599374080267086465,7647216527388570105435,111158385140005007035,106009011023960,9064832954130]:=by
 apply udB 1048575 3229 17269 17270 1614 1 3228 2 3228 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3229 17269 20499 = ![55773465,571608297260,5613769070,599374080267086465,7647216527388570105435,111158385140005007035,106009011023960,9064832954130]:=by
 rw[show (20499:ℕ)=20498+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x99
namespace ProximityPrize.SubmissionBinaryLower.Companion77x99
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
  ⟨5779,3230,1316,1243,411,17273,30193,32247605717,277677320,667996297,668131957,5939999900000000000,true,264459081026,2,⟨true,865,10977832176,188,150,427855,8889006586,19864741610,0,0⟩,⟨true,865,10977832176,188,150,427855,8889006586,35286090009,0,0⟩,55803657,572057236662,5618985520,599844826823899350,7655060347142290000185,111288189870474780760,106132802595680,9076065708720,55773465,571608297260,5613769070,599374080267086465,7647216527388570105435,111158385140005007035,106009011023960,9064832954130,83368343570,420220967056020,83348392285,420086670335150,83316280559,419870992250857,97116712790,515364167567885,97023643074,514705600745637,131237346780,773763065209600,131123485594,772869220885652,128288866998,750263580073357,128136616305,749072058789990⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 277677321 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21498933225 3230 21493690350 3229 22586015703 (-2632) (-146) (-1810) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10751715610390486617128) 37255896259467985 85792628837032574 42892032333537724 (-40819150384618246) 687108905848940 (-3484473565975730) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10752675857451401155850) 37255894195849780 85793132455213160 42892538327986034 (-40816830940157510) 685861388599104 (-3484681275431320) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10753321373120484877695) 37255686486394190 85793640453979960 42893046326752834 (-40816802760894610) 686210734255604 (-3484265663511490) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21503431204686346132684) 74511792463162505 171585257545631162 85784064602864914 (-81638300708128974) 1374217810668736 (-6968947126735010) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21505351698808175210128) 74511788335926095 171586264781992334 85785076591761534 (-81633661819207502) 1371722776169064 (-6969362545646190) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21506642730146342653818) 74511372917014915 171587280779525934 85786092589295134 (-81633605460681702) 1372421467482064 (-6968531321806530) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤1083812813+(-1)*t+(-2630)*n₀+(-2630)*n₁+(-144)*n₃+(-1808)*E+(-3229)*tau)
  (row:0≤-288636125343061+1000000000*t+2302834761*n₀+1151316435*n₁+(-1095584569)*n₃+18418100*E+(-93522902)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,822*(exceptionalCount f:ℤ)+3230*G_val f.WF f.k (Az z)≤277677321)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x99

namespace ProximityPrize.SubmissionBinaryLower.Companion77x170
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
private theorem uwF:affineMoments 1048575 3124 15889 3125 = ![4884375,10172525000,0,10666650315612500,24994628352058990625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3124 15889 15889 = ![44765493,389302376458,0,408212672023847218,4372018560276599342033,0,0,0]:=by
 apply udB 1048575 3124 15889 3125 6382 0 3124 0 3125 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3124 15889 15890 = ![44768617,389352013694,0,408264720383707792,4372845556666424002319,0,0,0]:=by
 rw[show (15890:ℕ)=15889+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3124 15889 19014 = ![49648305,471969197420,5083821094,494895023646434180,5842342992545292480170,93028547337408898919,88719032256316,7942198893750]:=by
 apply udB 1048575 3124 15889 15890 1562 1 3124 2 3122 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3123 15885 3124 = ![4881250,10162762500,0,10656413607056250,24962648874529265625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3123 15885 15886 = ![44743357,389032161672,0,407929331609120001,4368147307201867537623,0,0,0]:=by
 apply udB 1048575 3123 15885 3124 6381 0 3123 0 3124 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3123 15885 19008 = ![49619921,471575322218,5078941406,494482016025635703,5835951987942520595580,92915288784301131687,88611020365560,7932036131250]:=by
 apply udB 1048575 3123 15885 15886 1561 1 3122 2 3122 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3123 15885 19009 = ![49619921,471575322218,5078941406,494482016025635703,5835951987942520595580,92915288784301131687,88611020365560,7932036131250]:=by
 rw[show (19009:ℕ)=19008+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x170
namespace ProximityPrize.SubmissionBinaryLower.Companion77x170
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
  ⟨5298,3124,1251,1072,359,15889,28385,30304481835,280577847,661116683,661247891,5939999900000000000,true,222019825965,2,⟨true,874,10656482001,182,148,427857,8981642818,19636027667,0,0⟩,⟨true,874,10656482001,182,148,427857,8981642818,34782340301,0,0⟩,49648305,471969197420,5083821094,494895023646434180,5842342992545292480170,93028547337408898919,88719032256316,7942198893750,49619921,471575322218,5078941406,494482016025635703,5835951987942520595580,92915288784301131687,88611020365560,7932036131250,66938050449,313751722534527,66921649173,313647490468255,66893430693,313472172868147,77474977597,381086042555963,77394848574,380560562484311,107142470775,589076609061675,107043095068,588348550680647,100790245865,542400217158415,100659957298,541462695964247⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 280577848 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19936556475 3124 19931313600 3123 20892915983 (-2502) (-358) (-1784) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9417796899096473767340) 32804085808440141 74613926017518426 37302861084662802 (-35738182186154624) 518085951063060 (-3225960532330866) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9418702388177324169500) 32804083972503064 74614373905575218 37303311060887114 (-35736294683805994) 517197737817778 (-3226148453162888) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9419269250490931381826) 32803896051671042 74614825637812130 37303762793124026 (-35736230047458746) 517519836263282 (-3225772430950388) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18835593783948338263700) 65608171567260361 149227851922175426 74605722112901138 (-71476364318251388) 1036171901342064 (-6451921059782044) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18837404762110039068020) 65608167895386207 149228747698289010 74606622065349762 (-71472589313554128) 1034395474851500 (-6452296901446088) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18838538486737253492672) 65607792053722163 149229651162762834 74607525529823586 (-71472460040859632) 1035039671742508 (-6451544857021088) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤953012883+(-1)*t+(-2500)*n₀+(-2500)*n₁+(-356)*n₃+(-1782)*E+(-3123)*tau)
  (row:0≤-287139146539343+1000000000*t+2274573382*n₀+1137175776*n₁+(-1089388613)*n₃+15775520*E+(-98334883)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,718*(exceptionalCount f:ℤ)+3124*G_val f.WF f.k (Az z)≤280577848)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x170

namespace ProximityPrize.SubmissionBinaryLower.Companion77x195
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
private theorem uwF:affineMoments 1048575 3088 10025 3089 = ![4772505,9824996960,0,10302241274833520,23862566352833140700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3088 10025 10025 = ![26194341,150277266428,0,157576946662281428,1079521130324148723860,0,0,0]:=by
 apply udB 1048575 3088 10025 3089 3468 0 3088 0 3089 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3088 10025 10026 = ![26197429,150308223628,0,157609407603505100,1079846551259916035660,0,0,0]:=by
 rw[show (10026:ℕ)=10025+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3088 10025 13114 = ![30965301,203016253428,4910113000,212877720135580428,1693477064451060802800,59565680057089603940,56806324228880,7582441403880]:=by
 apply udB 1048575 3088 10025 10026 1544 1 3088 2 3086 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3087 10021 3088 = ![4769416,9815458128,0,10292239098838536,23831679633360630108,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3087 10021 10022 = ![26178141,150138947874,0,157431909320234763,1078203597079263963690,0,0,0]:=by
 apply udB 1048575 3087 10021 3088 3467 0 3087 0 3088 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3087 10021 13108 = ![30942925,202792193466,4905345128,212642776510940691,1690956390835452978918,59484693638124910740,56729089473440,7572625945752]:=by
 apply udB 1048575 3087 10021 10022 1543 1 3086 2 3086 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3087 10021 13109 = ![30942925,202792193466,4905345128,212642776510940691,1690956390835452978918,59484693638124910740,56729089473440,7572625945752]:=by
 rw[show (13109:ℕ)=13108+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x195
namespace ProximityPrize.SubmissionBinaryLower.Companion77x195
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
  ⟨3272,3088,1134,150,64,10025,22377,23982103119,250928861,739107690,739237386,5939999900000000000,true,120927235905,2,⟨true,782,10658658532,144,158,427847,8034384893,18690946273,0,0⟩,⟨true,782,10658658532,144,158,427847,8034384893,33365794418,0,0⟩,30965301,203016253428,4910113000,212877720135580428,1693477064451060802800,59565680057089603940,56806324228880,7582441403880,30942925,202792193466,4905345128,212642776510940691,1690956390835452978918,59484693638124910740,56729089473440,7572625945752,22377737068,75928639860212,22372365420,75900373475956,22356927148,75834279463028,23378855820,80244644814132,23341598059,80077611875942,43863834085,179919673149362,43808380974,179618085372152,24763950793,86310684303962,24708963054,86062302694572⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 250928862 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13749963975 3088 13744721100 3087 14419080255 (-2268) (-1968) (-2140) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6290236513960375696468) 22869950902628084 45632827764333296 22811868964841968 (-22748562977560838) 19021285291968 (-3523918156873752) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6291354252632736235372) 22869949757739859 45633225808714472 22812268151655272 (-22747994374937078) 19295073815234 (-3524099654643488) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6291853013061230082084) 22869768259970123 45633625909461224 22812668252402024 (-22747647197569526) 19672593920194 (-3523736482692752) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12580473019410375405076) 45739901774313243 91265655466925854 45623737898819742 (-45497125924343032) 38042570558208 (-7047836308979632) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12582708496755096482884) 45739899484536793 91266451555688206 45624536272446350 (-45495988719095512) 38590147604740 (-7048199304519104) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12583706017612084176308) 45739536488997321 91267251757181710 45625336473939854 (-45495294364360408) 39345187814660 (-7047472960617632) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤665445495+(-1)*t+(-2266)*n₀+(-2266)*n₁+(-1966)*n₃+(-2138)*E+(-3087)*tau)
  (row:0≤-275116963838768+1000000000*t+1995370400*n₀+997504410*n₁+(-994659420)*n₃+860885*E+(-154078173)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,128*(exceptionalCount f:ℤ)+3088*G_val f.WF f.k (Az z)≤250928862)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x195

namespace ProximityPrize.SubmissionBinaryLower.Companion77x197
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
private theorem uwF:affineMoments 1048575 3110 10309 3111 = ![4840716,10036417840,0,10523931818369080,24549701949300471370,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3110 10309 10309 = ![27230095,160257958040,0,168042448523696180,1182784257776622429125,0,0,0]:=by
 apply udB 1048575 3110 10309 3111 3599 0 3110 0 3111 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3110 10309 10310 = ![27233205,160290019030,0,168076066871450935,1183130829323626198420,0,0,0]:=by
 rw[show (10310:ℕ)=10309+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3110 10309 13420 = ![32069255,215160647820,5015789340,225612026428181000,1838668231947311589175,62399195553355150670,59508578072200,7800805766140]:=by
 apply udB 1048575 3110 10309 10310 1555 1 3110 2 3108 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3109 10305 3110 = ![4837605,10026742630,0,10513786639880935,24518150444202340420,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3109 10305 10306 = ![27213567,160113509544,0,167890983478888647,1181372735636398943944,0,0,0]:=by
 apply udB 1048575 3109 10305 3110 3598 0 3109 0 3110 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3109 10305 13414 = ![32046507,214927909534,5010953290,225367982931329257,1835988602790878495139,62315387797079065145,59428652676960,7790779023510]:=by
 apply udB 1048575 3109 10305 10306 1554 1 3108 2 3108 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3109 10305 13415 = ![32046507,214927909534,5010953290,225367982931329257,1835988602790878495139,62315387797079065145,59428652676960,7790779023510]:=by
 rw[show (13415:ℕ)=13414+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x197
namespace ProximityPrize.SubmissionBinaryLower.Companion77x197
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
  ⟨3378,3110,1079,153,72,10309,22749,24401572725,247380871,749682914,749813534,5939999900000000000,true,120037282560,2,⟨true,771,10770278443,145,160,427845,7921046254,18689227545,0,0⟩,⟨true,771,10770278443,145,160,427845,7921046254,33419027080,0,0⟩,32069255,215160647820,5015789340,225612026428181000,1838668231947311589175,62399195553355150670,59508578072200,7800805766140,32046507,214927909534,5010953290,225367982931329257,1835988602790878495139,62315387797079065145,59428652676960,7790779023510,24176003576,83843209080463,24170260399,83812492729547,24154087112,83741544615238,25357091540,89064342469855,25317844704,88883980301607,45255642143,187514477684392,45199038655,187203452400320,26724363926,95204332966330,26666683624,94937532202247⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 247380872 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14070827925 3110 14065585050 3109 14501428495 (-2158) (-1852) (-2014) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6621900922400507492954) 24024503695185836 48489776661561036 24240244832939314 (-24164090047214916) 24505135146416 (-3625449190456960) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6622973477339206943126) 24024502509465077 48490160630553098 24240629998754614 (-24163527982989250) 24743162877900 (-3625634595728690) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6623439443081491648591) 24024317104193347 48490546769801398 24241016138002914 (-24163196597499050) 25103535651800 (-3625263606251380) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13243801835968291698088) 48049007358325165 96979553258441362 48480489633544492 (-48328180062197180) 49010270260144 (-7250898376077870) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13245946945845690598432) 48049004986883647 96980321196425486 48481259965175092 (-48327055933745848) 49486325723112 (-7251269186621330) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13246878877330260009362) 48048634176340187 96981093474922086 48482032243671692 (-48326393162765448) 50207071270912 (-7250527207666710) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤426946745+(-1)*t+(-2156)*n₀+(-2156)*n₁+(-1850)*n₃+(-2012)*E+(-3109)*tau)
  (row:0≤-275697549131436+1000000000*t+2018395741*n₀+1009021070*n₁+(-1005780126)*n₃+1045512*E+(-150899570)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,144*(exceptionalCount f:ℤ)+3110*G_val f.WF f.k (Az z)≤247380872)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x197

namespace ProximityPrize.SubmissionBinaryLower.Companion77x198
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
private theorem uwF:affineMoments 1048575 3126 10075 3127 = ![4890628,10192068752,0,10687143395594024,25058679476819087774,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3126 10075 10075 = ![26613550,153574217150,0,161034045704529650,1109057306596685727500,0,0,0]:=by
 apply udB 1048575 3126 10075 3127 3474 0 3126 0 3127 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3126 10075 10076 = ![26616676,153605711600,0,161067069992554025,1109390026298531305625,0,0,0]:=by
 rw[show (10076:ℕ)=10075+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3126 10075 13202 = ![31502614,207925126794,5093589844,218025040597307262,1745401588488743282306,62160008347323113906,59280471390800,7962553712500]:=by
 apply udB 1048575 3126 10075 10076 1563 1 3126 2 3124 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3125 10071 3126 = ![4887501,10182293750,0,10676893577759375,25026638546267975000,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3125 10071 10072 = ![26597224,153433902702,0,160886915518587150,1107712974884689023825,0,0,0]:=by
 apply udB 1048575 3125 10071 3126 3473 0 3125 0 3126 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3125 10071 13196 = ![31480036,207697406260,5088703906,217786258589392000,1742822629894080563000,62076370943315894825,59200708456076,7952371418750]:=by
 apply udB 1048575 3125 10071 10072 1562 1 3124 2 3124 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3125 10071 13197 = ![31480036,207697406260,5088703906,217786258589392000,1742822629894080563000,62076370943315894825,59200708456076,7952371418750]:=by
 rw[show (13197:ℕ)=13196+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x198
namespace ProximityPrize.SubmissionBinaryLower.Companion77x198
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
  ⟨3292,3126,1081,169,59,10075,22579,24213986397,241787358,766988397,767119689,5939999900000000000,true,118349722024,2,⟨true,753,10990742303,141,163,427842,7742356319,18731001470,0,0⟩,⟨true,753,10990742303,141,163,427842,7742356319,33591919541,0,0⟩,31502614,207925126794,5093589844,218025040597307262,1745401588488743282306,62160008347323113906,59280471390800,7962553712500,31480036,207697406260,5088703906,217786258589392000,1742822629894080563000,62076370943315894825,59200708456076,7952371418750,22894491917,78353513707463,22889057778,78324632974307,22873363861,78256904930960,23831704852,82424045274426,23793943950,82253549040150,43520240005,178300848239992,43465001881,178001020217480,25637172637,90404679258056,25580893111,90147490542943⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 241787359 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13842238575 3126 13836995700 3125 14255845343 (-2162) (-1824) (-2044) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6637397684920657199562) 24144614525815888 48138386414615846 24064417511291778 (-24003683848778402) 17021833426608 (-3747403439932130) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6638505696129412386846) 24144613361054556 48138775159526468 24064807417552258 (-24003100610352206) 17294634829168 (-3747591721976652) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6638975418558824261419) 24144425079010034 48139166005250840 24065198263276630 (-24002770868168462) 17664148548232 (-3747214977107902) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13274795361187669031962) 48289229020151740 96276772766468526 48128834991208224 (-48007367666260560) 34043666831032 (-7494806874978322) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13277011383605179406530) 48289226690629076 96277550256289770 48129614803729184 (-48006201189408168) 34589269636152 (-7495183439067366) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13277950828464003155676) 48288850126540032 96278331947738514 48130396495177928 (-48005541705040680) 35328297074280 (-7494429949329866) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤409939183+(-1)*t+(-2160)*n₀+(-2160)*n₁+(-1822)*n₃+(-2042)*E+(-3125)*tau)
  (row:0≤-274969528700286+1000000000*t+1993801819*n₀+996719712*n₁+(-994132365)*n₃+732243*E+(-155199821)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,118*(exceptionalCount f:ℤ)+3126*G_val f.WF f.k (Az z)≤241787359)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x198

namespace ProximityPrize.SubmissionBinaryLower.Companion77x199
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
private theorem uwF:affineMoments 1048575 3114 10131 3115 = ![4853170,10075180920,0,10564577795598540,24676212586069289805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3114 10131 10131 = ![26704502,154785628844,0,162304301710444872,1123561176662092706769,0,0,0]:=by
 apply udB 1048575 3114 10131 3115 3508 0 3114 0 3115 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3114 10131 10132 = ![26707616,154817176778,0,162337382080491981,1123896313891039968048,0,0,0]:=by
 rw[show (10132:ℕ)=10131+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3114 10131 13246 = ![31556114,208972474670,5035164654,219123263502113514,1760905078133895515610,61710999560407796739,58852262660664,7841009550990]:=by
 apply udB 1048575 3114 10131 10132 1557 1 3114 2 3112 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3113 10127 3114 = ![4850055,10065480810,0,10554406507605345,24644539195258480575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3113 10127 10128 = ![26688144,154644550788,0,162156370824259812,1122203479385285205678,0,0,0]:=by
 apply udB 1048575 3113 10127 3114 3507 0 3113 0 3114 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3113 10127 13240 = ![31533528,208744070712,5030316156,218883764872781184,1758309639279861242784,61627840365200102862,58772955781992,7830944070180]:=by
 apply udB 1048575 3113 10127 10128 1556 1 3112 2 3112 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3113 10127 13241 = ![31533528,208744070712,5030316156,218883764872781184,1758309639279861242784,61627840365200102862,58772955781992,7830944070180]:=by
 rw[show (13241:ℕ)=13240+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x199
namespace ProximityPrize.SubmissionBinaryLower.Companion77x199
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
  ⟨3314,3114,1071,192,63,10131,22587,24226384821,241720975,767199096,767329884,5939999900000000000,true,117488746767,2,⟨true,753,10996334709,141,163,427842,7740235049,18734472606,0,0⟩,⟨true,753,10996334709,141,163,427842,7740235049,33599922472,0,0⟩,31556114,208972474670,5035164654,219123263502113514,1760905078133895515610,61710999560407796739,58852262660664,7841009550990,31533528,208744070712,5030316156,218883764872781184,1758309639279861242784,61627840365200102862,58772955781992,7830944070180,23175274830,79502437191050,23169761775,79473134764570,23153972438,79404761928615,24182782107,83895060689033,24144686589,83722395171501,43665213075,179004367190585,43609877733,178703746335165,26322913134,93413877517450,26265752253,93150662494765⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 241720976 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13888375875 3114 13883133000 3113 14278871823 (-2142) (-1758) (-2016) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6656509243868970634552) 24192285305085864 48444468925275280 24217475651583182 (-24149516129550118) 19337800471248 (-3719709132108414) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6657592553074920099760) 24192284138345328 48444851071546036 24217858966264876 (-24148915058208910) 19595387195790 (-3719895253806186) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6658053025290992458291) 24192098016647556 48445235334406528 24218243229125368 (-24148599682808002) 19957046358606 (-3719522831016216) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13313018479061762914750) 48384570578638200 96888937787405666 48434951271600144 (-48299032227622502) 38675600917296 (-7439418259368330) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13315185097473661845166) 48384568245157128 96889702079947178 48435717900963532 (-48297830084940086) 39190774366380 (-7439790502763874) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13316106041905806562228) 48384196001761584 96890470605668162 48436486426684516 (-48297199334138270) 39914092692012 (-7439045657183934) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤386831883+(-1)*t+(-2140)*n₀+(-2140)*n₁+(-1756)*n₃+(-2014)*E+(-3113)*tau)
  (row:0≤-275216251519012+1000000000*t+2002524443*n₀+1001081800*n₁+(-998201277)*n₃+825553*E+(-153749309)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,126*(exceptionalCount f:ℤ)+3114*G_val f.WF f.k (Az z)≤241720976)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x199

namespace ProximityPrize.SubmissionBinaryLower.Companion77x200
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
private theorem uwF:affineMoments 1048575 3114 10177 3115 = ![4853170,10075180920,0,10564577795598540,24676212586069289805,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3114 10177 10177 = ![26847769,156240290340,0,163829623165582164,1139048554656633072330,0,0,0]:=by
 apply udB 1048575 3114 10177 3115 3531 0 3114 0 3115 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3114 10177 10178 = ![26850883,156271981518,0,163862853737706573,1139386742189143182723,0,0,0]:=by
 rw[show (10178:ℕ)=10177+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3114 10177 13292 = ![31699381,210650310318,5035164654,220882599793684206,1781630565758980480803,61953867958152927039,59083880234748,7841009550990]:=by
 apply udB 1048575 3114 10177 10178 1557 1 3114 2 3112 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3113 10173 3114 = ![4850055,10065480810,0,10554406507605345,24644539195258480575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3113 10173 10174 = ![26831365,156098315560,0,163680751997172025,1137676737072196997335,0,0,0]:=by
 apply udB 1048575 3113 10173 3114 3530 0 3113 0 3114 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3113 10173 13286 = ![31676749,210420723148,5030316156,220641860477972197,1779012568545688024153,61870474898310877062,59004350325168,7830944070180]:=by
 apply udB 1048575 3113 10173 10174 1556 1 3112 2 3112 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3113 10173 13287 = ![31676749,210420723148,5030316156,220641860477972197,1779012568545688024153,61870474898310877062,59004350325168,7830944070180]:=by
 rw[show (13287:ℕ)=13286+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x200
namespace ProximityPrize.SubmissionBinaryLower.Companion77x200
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
  ⟨3331,3114,1068,200,65,10177,22633,24278150373,242276039,765445249,765576037,5939999900000000000,true,117706874350,2,⟨true,755,10715781417,145,163,427842,7757972717,18471656982,0,0⟩,⟨true,755,10715781417,145,163,427842,7757972717,33065422488,0,0⟩,31699381,210650310318,5035164654,220882599793684206,1781630565758980480803,61953867958152927039,59083880234748,7841009550990,31676749,210420723148,5030316156,220641860477972197,1779012568545688024153,61870474898310877062,59004350325168,7830944070180,23444706334,80671475645775,23439133235,80641797839337,23423238039,80572721676186,24491485899,85252450868690,24453084215,85077747297690,43980364660,180686610925435,43924775568,180383918720987,26749658034,95341857761975,26691932028,95074738612890⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 242276040 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13936610325 3114 13931367450 3113 14316492631 (-2136) (-1736) (-2006) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6674397250326663511732) 24246606478385357 48657836698395630 24324170457635892 (-24252716542760506) 20501796842404 (-3711205385405700) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6675474447606702008974) 24246605306345644 48658217752609832 24324552688094598 (-24252107379771786) 20753487122256 (-3711391507103472) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6675933015794560008013) 24246419184647872 48658600939103768 24324935874588534 (-24251795951048250) 21113352340812 (-3711019084313502) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13348794491933901473796) 48493212925093965 97315673333222930 48648340883493846 (-48505433053836328) 41003593658028 (-7422410765962902) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13350948886493978468280) 48493210581014539 97316435441651334 48649105344411258 (-48504214727858888) 41506974217732 (-7422783009358446) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13351866022869694466358) 48492838337618995 97317201814639206 48649871717399130 (-48503591870411816) 42226704654844 (-7422038163778506) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤376220961+(-1)*t+(-2134)*n₀+(-2134)*n₁+(-1734)*n₃+(-2004)*E+(-3113)*tau)
  (row:0≤-275337086562661+1000000000*t+2006837910*n₀+1003239343*n₁+(-1000221069)*n₃+871384*E+(-153054130)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,130*(exceptionalCount f:ℤ)+3114*G_val f.WF f.k (Az z)≤242276040)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x200

namespace ProximityPrize.SubmissionBinaryLower.Companion77x207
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
private theorem uwF:affineMoments 1048575 3196 10529 3197 = ![5112003,10891974392,0,11421046602104204,27379103966894303039,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3196 10529 10529 = ![28548741,171726590750,0,180068167003644998,1294813137154847128871,0,0,0]:=by
 apply udB 1048575 3196 10529 3197 3666 0 3196 0 3197 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3196 10529 10530 = ![28551937,171760241434,0,180103452264514688,1295184655666544094881,0,0,0]:=by
 rw[show (10530:ℕ)=10529+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3196 10529 13726 = ![33659145,230977466460,5443431994,242197143114394260,2018189596838142657150,69220470213216548681,66013860010436,8699964545610]:=by
 apply udB 1048575 3196 10529 10530 1598 1 3196 2 3194 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3195 10525 3196 = ![5108806,10881756780,0,11410332674710110,27344862254942778615,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3195 10525 10526 = ![28531821,171575353020,0,179909582939656485,1293302656490207374965,0,0,0]:=by
 apply udB 1048575 3195 10525 3196 3665 0 3195 0 3196 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3195 10525 13720 = ![33635833,230733404106,5438324786,241941225485613375,2015315558357146236360,69129864070742594145,65927451161480,8689082788830]:=by
 apply udB 1048575 3195 10525 10526 1597 1 3194 2 3194 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3195 10525 13721 = ![33635833,230733404106,5438324786,241941225485613375,2015315558357146236360,69129864070742594145,65927451161480,8689082788830]:=by
 rw[show (13721:ℕ)=13720+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x207
namespace ProximityPrize.SubmissionBinaryLower.Companion77x207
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
  ⟨3453,3196,1108,202,69,10529,23313,25019049307,261234912,709997286,710131518,5939999900000000000,true,129227178470,2,⟨true,814,10819037129,148,153,427852,8363624586,19180564563,0,0⟩,⟨true,814,10819037129,148,153,427852,8363624586,34180413129,0,0⟩,33659145,230977466460,5443431994,242197143114394260,2018189596838142657150,69220470213216548681,66013860010436,8699964545610,33635833,230733404106,5438324786,241941225485613375,2015315558357146236360,69129864070742594145,65927451161480,8689082788830,25923746355,92097236225877,25917749871,92064342192493,25900787358,91988157926287,27109854837,97462918036653,27068796940,97269870979395,48650091137,206559692474101,48590674110,206225193980665,29481999080,108414047006665,29420470858,108120110341687⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 261234913 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14391691875 3196 14386449000 3195 14844550311 (-2216) (-1812) (-2078) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6579582058879261294776) 23881119274401800 48164013116703140 24077489233456220 (-24003508598005734) 21557837917746 (-3626044606919670) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6580745220020850139616) 23881118029875979 48164429591050642 24077906963029684 (-24002848536579586) 21828055889360 (-3626245824936752) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6581252878884250987522) 23880916811858897 48164848341248978 24078325713228020 (-24002506128926434) 22220728683648 (-3625843199935892) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13159164108491710816460) 47762238515167767 96328026165569010 48154978433000196 (-48007017162203310) 43115675805132 (-7252089208732132) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13161490430774888506140) 47762236026116125 96328859114264014 48155813892147124 (-48005697039351014) 43656111748360 (-7252491644766296) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13162505748501690201952) 47761833590081961 96329696614660686 48156651392543796 (-48005012224044710) 44441457336936 (-7251686394764576) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤449216611+(-1)*t+(-2214)*n₀+(-2214)*n₁+(-1810)*n₃+(-2076)*E+(-3195)*tau)
  (row:0≤-275586550863591+1000000000*t+2016877492*n₀+1008267567*n₁+(-1005090725)*n₃+931143*E+(-151829947)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,138*(exceptionalCount f:ℤ)+3196*G_val f.WF f.k (Az z)≤261234913)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x207

namespace ProximityPrize.SubmissionBinaryLower.Companion77x218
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
private theorem uwF:affineMoments 1048575 3296 15593 3297 = ![5436753,11946358592,0,12526646987427104,30969003014666657864,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3296 15593 15593 = ![45970517,394767495764,0,413943254108045836,4357652394639615703184,0,0,0]:=by
 apply udB 1048575 3296 15593 3297 6148 0 3296 0 3297 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3296 15593 15594 = ![45973813,394818890292,0,413997145119813276,4358492717186105395104,0,0,0]:=by
 rw[show (15594:ℕ)=15593+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3296 15593 18890 = ![51405621,485487534180,5970461744,509070006449179548,5948902276176666109656,107938432281752435256,102938222864352,9840812890160]:=by
 apply udB 1048575 3296 15593 15594 1648 1 3296 2 3294 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3295 15589 3296 = ![5433456,11935491680,0,12515252220610160,30931445863238010440,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3295 15589 15590 = ![45948333,394497220826,0,413659850621744435,4353819930840747076070,0,0,0]:=by
 apply udB 1048575 3295 15589 3296 6147 0 3295 0 3296 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3295 15589 18884 = ![51376845,485087324330,5965029936,508650356478819875,5942439012166758503150,107812085520062392920,102817729070784,9828877398480]:=by
 apply udB 1048575 3295 15589 15590 1647 1 3294 2 3294 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3295 15589 18885 = ![51376845,485087324330,5965029936,508650356478819875,5942439012166758503150,107812085520062392920,102817729070784,9828877398480]:=by
 rw[show (18885:ℕ)=18884+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x218
namespace ProximityPrize.SubmissionBinaryLower.Companion77x218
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
  ⟨5177,3296,1320,972,324,15593,28777,30722143687,251584841,737140567,737278999,5939999900000000000,true,239330718220,2,⟨true,784,10984390107,179,162,427843,8055447965,19037740920,0,0⟩,⟨true,784,10984390107,179,162,427843,8055447965,34048865030,0,0⟩,51405621,485487534180,5970461744,509070006449179548,5948902276176666109656,107938432281752435256,102938222864352,9840812890160,51376845,485087324330,5965029936,508650356478819875,5942439012166758503150,107812085520062392920,102817729070784,9828877398480,66206391157,309869861715688,66191217883,309771382019912,66162526436,309594763151920,75851828227,370780582231696,75772615590,370264858250400,109836590737,607648656799128,109735580640,606903578016120,97219022671,515894184433984,97090769341,514985932542950⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 251584842 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19806533175 3296 19801290300 3295 20824990599 (-2640) (-696) (-1992) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10792571383403291711040) 37871471361139405 84588157034434874 42289251482441536 (-40886560081938814) 463581196967880 (-4003915365743056) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10793715529133630806880) 37871469460196140 84588683719974492 42289780291148232 (-40884624529499928) 462890092293240 (-4004136071850688) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10794383175013755324784) 37871248754088508 84589214298979932 42290310870153672 (-40884484649580312) 463290438270072 (-4003694458658528) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21585142752166049721004) 75742942670901965 169176313954117142 84578502907513360 (-81773120108410666) 927162393306552 (-8007830726054304) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21587431043626727912684) 75742938869015435 169177367325196378 84579560524926752 (-81769249003532894) 925780183957272 (-8008272138269568) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21588766335386976948492) 75742497456800171 169178428483207258 84580621682937632 (-81768969243693662) 926580875910936 (-8007388911885248) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤1015091439+(-1)*t+(-2638)*n₀+(-2638)*n₁+(-694)*n₃+(-1990)*E+(-3295)*tau)
  (row:0≤-285028844686785+1000000000*t+2233601109*n₀+1116687469*n₁+(-1079564167)*n₃+12232940*E+(-105718419)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,648*(exceptionalCount f:ℤ)+3296*G_val f.WF f.k (Az z)≤251584842)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x218

namespace ProximityPrize.SubmissionBinaryLower.Companion77x249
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
private theorem uwF:affineMoments 1048575 3386 18913 3387 = ![5737578,12951626072,0,13580744832634364,34491696688683125969,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3386 18913 18913 = ![58316377,599178949404,0,628283971392722316,7995636438694826629134,0,0,0]:=by
 apply udB 1048575 3386 18913 3387 7763 0 3386 0 3387 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3386 18913 18914 = ![58319763,599242988822,0,628351121519720861,7996906449046750110719,0,0,0]:=by
 rw[show (18914:ℕ)=18913+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3386 18913 22300 = ![64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430]:=by
 apply udB 1048575 3386 18913 18914 1693 1 3386 2 3384 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3385 18909 3386 = ![5734191,12940157690,0,13568719379712905,34450978505091065795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3385 18909 18910 = ![58290693,598813767616,0,627901050969125905,7989476910739757206235,0,0,0]:=by
 apply udB 1048575 3385 18909 3386 7762 0 3385 0 3386 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3385 18909 22294 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 apply udB 1048575 3385 18909 18910 1692 1 3384 2 3384 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3385 18909 22295 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 rw[show (22295:ℕ)=22294+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x249
namespace ProximityPrize.SubmissionBinaryLower.Companion77x249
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
  ⟨6519,3386,1297,1396,471,18913,32457,35187627033,375059581,499875517,500017729,5939999900000000000,true,293768572658,2,⟨true,1156,11148543088,202,120,427885,11877146403,23023592339,0,0⟩,⟨true,1156,11148543088,202,120,427885,11877146403,40109727168,0,0⟩,64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430,64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740,113028277336,630975695589439,113002115985,630784515641505,112963706641,630496804419518,131876484040,776579388425870,131762364086,775683726716158,168558908217,1083505362187606,168424168825,1082353473886910,173265588690,1124989361198995,173080438268,1123380213536302⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 375059582 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 23382173925 3386 23376931050 3385 24691662327 (-2594) 198 (-1652) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9340024980607286176628) 32001219253775945 76791712111496182 38392506461953212 (-36858808840581590) 506183380015032 (-2865420515504196) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9340801045725083145902) 32001216885043160 76792257003291764 38393054196040250 (-36856096242699230) 504343367735980 (-2865659802370248) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9341580723351152752549) 32000977598177108 76792807196984808 38393604389733294 (-36856138238979578) 504693760943732 (-2865181016535718) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18680049942531402872836) 64002438443532085 153583424069368530 76785012847101278 (-73717617607426024) 1012366759016472 (-5730841025275894) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18681602072766996811384) 64002433706066515 153584513852959694 76786108315275354 (-73712192411661304) 1008686734458368 (-5731319599007998) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18683161428019136024678) 64001955132334411 153585614240345782 76787208702661442 (-73712276404222000) 1009387520873872 (-5730362027338938) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤1306337137+(-1)*t+(-2592)*n₀+(-2592)*n₁+200*n₃+(-1650)*E+(-3385)*tau)
  (row:0≤-291916263622007+1000000000*t+2399704450*n₀+1199765389*n₁+(-1151716762)*n₃+15768989*E+(-89533873)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,942*(exceptionalCount f:ℤ)+3386*G_val f.WF f.k (Az z)≤375059582)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x249

namespace ProximityPrize.SubmissionBinaryLower.Companion77x331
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
private theorem uwF:affineMoments 1048575 3306 15335 3307 = ![5469778,12055390712,0,12640975288140044,31346458470765274109,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 3306 15335 15335 = ![45240360,382737103250,0,401328486281842490,4156875747936738793835,0,0,0]:=by
 apply udB 1048575 3306 15335 3307 6014 0 3306 0 3307 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 3306 15335 15336 = ![45243666,382787800760,0,401381646417927575,4157690958623603572310,0,0,0]:=by
 rw[show (15336:ℕ)=15335+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 3306 15335 18642 = ![50708484,472615746084,6024961294,495572972141581452,5709440295272013552036,107325356676177775931,102353548019280,9960766575790]:=by
 apply udB 1048575 3306 15335 15336 1653 1 3306 2 3304 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 3305 15331 3306 = ![5466471,12044457770,0,12629511283948865,31308558472909236335,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 3305 15331 15332 = ![45218414,382472941622,0,401051493058910440,4153183403726120055290,0,0,0]:=by
 apply udB 1048575 3305 15331 3306 6013 0 3305 0 3306 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 3305 15331 18636 = ![50679926,472222878570,6019496476,495161021160628100,5703176184942440510780,107199605888887010030,102233622591576,9948722118020]:=by
 apply udB 1048575 3305 15331 15332 1652 1 3304 2 3304 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3305 15331 18637 = ![50679926,472222878570,6019496476,495161021160628100,5703176184942440510780,107199605888887010030,102233622591576,9948722118020]:=by
 rw[show (18637:ℕ)=18636+1 by decide,momentsNext,ulT]
 decide +kernel
end ProximityPrize.SubmissionBinaryLower.Companion77x331
namespace ProximityPrize.SubmissionBinaryLower.Companion77x331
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
  ⟨5096,3306,1291,919,272,15335,28559,30518840045,259257691,715368518,715507370,5939999900000000000,true,230485636949,2,⟨true,808,10851130482,180,158,427847,8300560495,19149593825,0,0⟩,⟨true,808,10851130482,180,158,427847,8300560495,34150014188,0,0⟩,50708484,472615746084,6024961294,495572972141581452,5709440295272013552036,107325356676177775931,102353548019280,9960766575790,50679926,472222878570,6019496476,495161021160628100,5703176184942440510780,107199605888887010030,102233622591576,9948722118020,64049155297,296721750921666,64034565196,296627491228810,64006338705,296455836968325,71974161305,345972609695682,71897581201,345482587865290,106013594422,579347876201423,105914930550,578628921200695,92791208380,484723183612635,92666558398,483854843304762⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 259257692 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19546486575 3306 19541243700 3305 20464149823 (-2582) (-744) (-2038) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10311113865487798933490) 36254351129371394 80759287704962164 40374945169274386 (-39157044663906616) 397153029803048 (-3909268931319218) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10312249149763373593892) 36254349254214132 80759805945769708 40375465498842264 (-39155198651548464) 396696887343070 (-3909491652688830) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10312901886098454036015) 36254126532844520 80760328021692520 40375987574765076 (-39155048216038560) 397108967409178 (-3909046007751340) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20622227716562479280418) 72508702208062862 161518575297031586 80749890282109012 (-78314089273075816) 794306059050672 (-7818537857173618) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20624498285113628601222) 72508698457748338 161519611778646674 80750930941244768 (-78310397248359512) 793393774130716 (-7818983299912842) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20625803757783789485468) 72508253015009114 161520655930492298 80751975093090392 (-78310096377339704) 794217934262932 (-7818092010037862) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (width:0≤914284303+(-1)*t+(-2580)*n₀+(-2580)*n₁+(-742)*n₃+(-2036)*E+(-3305)*tau)
  (row:0≤-284461870669106+1000000000*t+2227618867*n₀+1113694603*n₁+(-1080015223)*n₃+10953310*E+(-107823314)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,width]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,544*(exceptionalCount f:ℤ)+3306*G_val f.WF f.k (Az z)≤259257692)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x331

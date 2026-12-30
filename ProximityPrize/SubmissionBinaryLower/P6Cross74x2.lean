import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
import ProximityPrize.SubmissionBinaryLower.FlatSums70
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
 ⟨true,1274,10886949401,149,105,427980,13087224561,(if q=1 then 23972076810 else 41401638259),0,0⟩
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
  ⟨4593,2510,1120,854,327,13719,23759, 25357394145, 400550305,413764094,413869514,5936200000000000000,true,137734786000,2,⟨true,1288,9015889465,180,108,427977,13232034762,22245827075,0,0⟩, ⟨true,1288,9015889465,180,108,427977,13232034762,37876733710,0,0⟩,34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240,34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410,41133755091,163832390029918,41121034484,163765151234692,41101131012,163659292075833,47913639675,200994129069365,47855544409,200669195961917,66585103811,313747389487358,66512606079,313292918529390,59970113268,272153336694772,59878407150,271596447913185⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uAHR, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 17017323675 2510 17012080800 2509 18262219239 (-2240) (-532) (-1586) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4112950457677375782934) 14241605725672146 32936824512775256 16466352271252014 (-15635308819498660) 281793234454766 (-1303331734802360) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4113437862978363550392) 14241604452120972 32937082889025926 16466612120359612 (-15634263263420082) 281190626364068 (-1303429191558790) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4113787400549210261857) 14241506995364542 32937343965169926 16466873196503612 (-15634201257835882) 281375477598168 (-1303234161494080) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8225900905415112052418) 28483211416923990 65873648945946662 32932704502707122 (-31270617601208812) 563586468228064 (-2606663466454670) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8226875716017087587334) 28483208869821642 65874165698448002 32933224200922318 (-31268526489051656) 562381252046668 (-2606858379967530) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8227574791158781010264) 28483013956308782 65874687850736002 32933746353210318 (-31268402477883256) 562750954514868 (-2606468319838110) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (row:1≤-288858995181457+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨2741,3108,1021,69,25,8431,20863,22477558287,272433699,664299104,664429640,5939999900000000000,true,94150696158,2,⟨true,866,10500455372,137,144,427941,8939000740,19437358960,0,0⟩,⟨true,866,10500455372,137,144,427941,8939000740,34406308999,0,0⟩,26210872,151217072232,5006120350,158562400790525976,1099757051320883269088,52415487091380401135,49987362620720,7780761949870,26190010,151031239114,5001290518,158367540874328464,1097921150222613677954,52341318369893812175,49916629734188,7770754539002,15115570679,46551577219731,15111812768,46533033181583,15099538570,46486167569065,15424398004,47734427392806,15395735670,47620116673395,30833219353,114239227783507,30788828076,114022888874825,15976861960,49867244583255,15934889880,49700118222846⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 12099506925 3108 12094264050 3107 12377434503 (-2042) (-1904) (-1992) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4708379174937113679180) 17397849040751886 32517312517735232 16209928879716668 (-16341194758157860) (-85676969018492) (-3208407348466418) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4709507853419279454430) 17397848071721516 32517676419598436 16210293689870524 (-16340758037809884) (-85353000563536) (-3208592396215584) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4709945686954165819964) 17397663023972350 32518041332725364 16210658602997452 (-16340417785805148) (-84997022625808) (-3208222122013468) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9416758342786647637994) 34795698055313762 65034624986520424 32419857735031692 (-32682389491716378) (-171353937907978) (-6416814692103004) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9419015699750979188494) 34795696117253022 65035352790246832 32420587355339404 (-32681516051020426) (-170706000998066) (-6417184787601336) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9419891366820751919562) 34795326021754690 65036082616500688 32421317181593260 (-32680835547010954) (-169994045122610) (-6416444239197104) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤277927577+(-1)*t+(-2042)*n₀+(-2042)*n₁+(-1904)*n₃+(-1992)*E+(-3107)*tau)
  (row:0≤-270722894362147+1000000000*t+1869103988*n₀+931772192*n₁+(-939230618)*n₃+(-4885543)*E+(-184405349)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3127,3158,1218,89,28,9589,22221,23851386861,278320063,650266663,650399299,5939999900000000000,true,125525065631,2,⟨true,885,11142153269,137,141,427944,9131733224,20271789341,0,0⟩,⟨true,885,11142153269,137,141,427944,9131733224,35978806138,0,0⟩,30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220,30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502,20545528228,68540422583002,20540637600,68514785911026,20525875033,68453050334903,20961523430,70285626846665,20926673302,70133786492939,43219101959,176889702804716,43164053967,176591416412244,21884935395,74196223112647,21833807282,73973020344454⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13366185525 3158 13360942650 3157 14343693911 (-2436) (-2258) (-2380) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5375706835917418741206) 19681945101393107 38389396589107900 19190309817552840 (-19171714495064932) 3405607334120 (-3242489948264050) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5376977690294530035778) 19681943981484692 38389844084435518 19190758405310416 (-19171163350595912) 3802470621498 (-3242684072819916) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5377565245728526255059) 19681749856928826 38390293526031142 19191207846906040 (-19170746749970740) 4241580226418 (-3242295639208350) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10751413663568136393792) 39363890172518419 76778793119179092 38380619605594106 (-38343428960646762) 6811214663044 (-6484979891541618) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10753955372322358982936) 39363887932701589 76779688109834328 38381516781109258 (-38342326671708722) 7604941237800 (-6485368140653350) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10755130483190351421498) 39363499683589857 76780586993025576 38382415664300506 (-38341493470458378) 8483160447640 (-6484591273430218) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤977508385+(-1)*t+(-2436)*n₀+(-2436)*n₁+(-2258)*n₃+(-2380)*E+(-3157)*tau)
  (row:0≤-273225972573395+1000000000*t+1950552863*n₀+975076301*n₁+(-974036704)*n₃+215508*E+(-164736147)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3016,3142,1094,87,27,9265,21833,23449215745,276413275,654746655,654878619,5939999900000000000,true,110667683987,2,⟨true,879,10954297434,137,142,427943,9069301854,20021502136,0,0⟩,⟨true,879,10954297434,137,142,427943,9069301854,35509446647,0,0⟩,29118405,180628744658,5172190732,189402740192026538,1418498507167404703505,58769629384259174582,56047151202232,8126804070252,29096573,180420573872,5167254650,189184457558937489,1416284445320647630959,58689160429169065785,55970409938520,8116464624870,18871890128,61546977622858,18867340492,61523537898186,18853317600,61466376393630,19252921022,63105079703269,19219916742,62964812650311,37972308786,149527099900815,37921620730,149263465130087,20115830512,66667033557944,20067346250,66460606649325⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13009670025 3142 13004427150 3141 13495781695 (-2188) (-2014) (-2134) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5189938587683460758284) 19050703306753151 36707034276346634 18344265450686362 (-18337490924342810) (-6104874841190) (-3231832278251330) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5191116981595247833418) 19050702230179950 36707432045894770 18344664257928506 (-18336994631483792) (-5754202123006) (-3232023466673380) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5191606809421697895243) 19050511041757900 36707831651349162 18345063863382898 (-18336626804525316) (-5364458960450) (-3231640907194246) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10379877167440484705940) 38101406584409729 73414068496630016 36688530873355256 (-36674981820678388) (-12209749673020) (-6463664551566578) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10382233955264058856208) 38101404431263327 73414864035726288 36689328487839544 (-36673989234960352) (-11508404236652) (-6464046928410678) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10383213610916958979858) 38101022054419227 73415663246635072 36690127698748328 (-36673253581043400) (-10728917911540) (-6463281809452410) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤486111669+(-1)*t+(-2188)*n₀+(-2188)*n₁+(-2014)*n₃+(-2134)*E+(-3141)*tau)
  (row:0≤-272517981296589+1000000000*t+1926868606*n₀+962969645*n₁+(-962526767)*n₃+(-281591)*E+(-169635392)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3024,3140,1101,84,27,9287,21847,23463017679,276247275,655139511,655271391,5939999900000000000,true,111399653063,2,⟨true,878,10960787890,137,142,427943,9063865071,20022555809,0,0⟩,⟨true,878,10960787890,137,142,427943,9063865071,35514272410,0,0⟩,29168964,181234064412,5162321710,190037463302830500,1425767541697568810160,58771166172225130855,56048616769280,8106135048510,29147118,181025461958,5157391910,189818728033493768,1423545233523440395038,58690706580724988455,55971884435420,8095815334890,18975171600,61958598263100,18970597800,61935018799500,18956531664,61877593902852,19357372566,63523853272845,19324257100,63382912326500,38268480435,151021559291695,38217545944,150756009960347,20179088860,66919765029145,20130514020,66712783853790⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13030641525 3140 13025398650 3139 13548768383 (-2202) (-2034) (-2148) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5203514372624298566194) 19095247491528868 36843965727104298 18413517768027690 (-18404883509554968) (-4587154301106) (-3229655820883290) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5204694397367555475856) 19095246413085502 36844365531059102 18413918612876558 (-18404388360914956) (-4234502940360) (-3229846644383960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5205189186441517830366) 19095055589584832 36844767181584302 18414320263401758 (-18404017354026556) (-3842702155560) (-3229464814980020) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10407028737306192863558) 38190494953910618 73687931397969950 36827035507949006 (-36809766991016630) (-9174308595174) (-6459311636836780) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10409388786792706682882) 38190492797023886 73688731005879558 36827837197646742 (-36808776693736606) (-8469005873682) (-6459693283838120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10410378364940631391902) 38190111150022546 73689534306929958 36828640498697142 (-36808034679959806) (-7685404304082) (-6458929625030240) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤518126857+(-1)*t+(-2202)*n₀+(-2202)*n₁+(-2034)*n₃+(-2148)*E+(-3139)*tau)
  (row:0≤-272593560325548+1000000000*t+1929544903*n₀+964350178*n₁+(-963810619)*n₃+(-201241)*E+(-169125709)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3032,3140,1109,82,27,9311,21871,23486258383,276247275,655139393,655271273,5939999900000000000,true,112346307895,2,⟨true,878,10971686957,137,142,427943,9063865160,20033454965,0,0⟩,⟨true,878,10971686957,137,142,427943,9063865160,35536070722,0,0⟩,29244336,182053301520,5162321710,190896494735036400,1435169529755844123840,58901080127914648855,56172512490320,8106135048510,29222466,181844099138,5157391910,190677130396272416,1432936459225902796698,58820496474053666455,56095661841260,8095815334890,19087946904,62419502987418,19083348876,62395774097586,19069233400,62338047696470,19471483290,63992947147815,19438244276,63851245243786,38604978731,152738281721775,38553761280,152470525256475,20266763160,67284539795235,20218057160,67076740688410⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13055807325 3140 13050564450 3139 13605949375 (-2218) (-2054) (-2164) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5218079060435599203426) 19144606676214136 36974425223074710 18479332031708614 (-18469193061968688) (-3407671781926) (-3229655120851690) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5219264015038648086972) 19144605594982894 36974827935950570 18479735789129698 (-18468696995582156) (-3052204290204) (-3229845944352360) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5219764643766870740682) 19144414771482224 36975232504917370 18480140358096498 (-18468322340641756) (-2657485063804) (-3229464114948420) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10436158112906562889894) 38289213323205806 73948850389711630 36958664035210390 (-36938386095745902) (-6815343558614) (-6459310236773580) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10438528022112660656986) 38289211160743322 73949655815463350 36959471550052558 (-36937393962972838) (-6104408575170) (-6459691883774920) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10439529279569105964406) 38288829513741982 73950464953396950 36960280687986158 (-36936644653092038) (-5314970122370) (-6458928224967040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤550142049+(-1)*t+(-2218)*n₀+(-2218)*n₁+(-2054)*n₃+(-2164)*E+(-3139)*tau)
  (row:0≤-272652087224752+1000000000*t+1931384842*n₀+965301921*n₁+(-964684612)*n₃+(-138813)*E+(-168689623)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3038,3140,1117,80,28,9329,21889,23504364163,276826063,653771633,653903513,5939999900000000000,true,113222433022,2,⟨true,880,10980136796,137,142,427943,9082821708,20060861352,0,0⟩,⟨true,880,10980136796,137,142,427943,9082821708,35581405257,0,0⟩,29300865,182668916460,5162321710,191542013082010500,1442248105186984952850,58998515594681787355,56265434281100,8106135048510,29278977,182459263754,5157391910,191322176544814727,1440006943066568569524,58917838894050174955,56188494895640,8095815334890,19172787620,62766767290010,19168171379,62742925943992,19154018856,62684972768901,19571655656,64405408610375,19538308380,64263038759850,38900733750,154251336130235,38849268289,153981639670487,20325337780,67528503513550,20276544260,67320157994845⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13074681675 3140 13069438800 3139 13657223727 (-2234) (-2074) (-2178) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5218089782397196557844) 19141582029479779 36994932151393598 18490012025403846 (-18478863236250250) (-2543016487406) (-3222912248867290) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5219279965661224068260) 19141580946157630 36995337776213192 18490418697510142 (-18478366299480010) (-2186592242506) (-3223103072367960) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5219786504234051527170) 19141390122656960 36995745263621592 18490826184918542 (-18477987996487610) (-1789319379706) (-3222721242964020) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10436179556813079716388) 38283164029680581 73989864246199964 36980024022525506 (-36957726444235254) (-5086032970886) (-6445824492804780) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10438559923341134737220) 38283161863036283 73990675495839152 36980837366738098 (-36956732570694774) (-4373184481086) (-6446206139806120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10439573000486789655040) 38282780216034943 73991490470655952 36981652341554898 (-36955975964709974) (-3578638755486) (-6445442480998240) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤582542051+(-1)*t+(-2234)*n₀+(-2234)*n₁+(-2074)*n₃+(-2178)*E+(-3139)*tau)
  (row:0≤-272696312733366+1000000000*t+1932761676*n₀+966012712*n₁+(-965342009)*n₃+(-93479)*E+(-168364012)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3044,3140,1125,79,28,9347,21907,23522084083,276826063,653771544,653903424,5939999900000000000,true,114099389625,2,⟨true,880,10988341712,137,142,427943,9082821775,20069066335,0,0⟩,⟨true,880,10988341712,137,142,427943,9082821775,35597815223,0,0⟩,29357394,183285548922,5162321710,192188598377115750,1449349938485280465360,59095951061448925855,56358356071880,8106135048510,29335488,183075445568,5157391910,191968289301749888,1447100667769129174848,59015181314046683455,56281327950020,8095815334890,19257850780,63115394507305,19253216290,63091440373325,19239026684,63033259870147,19657759744,64760440154368,19624319555,64617496209760,39197719845,155774620780255,39146005982,155502976145803,20398696890,67834338028215,20349793880,67625308228660⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13093556025 3140 13088313150 3139 13708498079 (-2250) (-2092) (-2194) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5228995995191079938214) 19178524090965952 37092674451165796 18539269678945672 (-18527173739666506) (-1762188086872) (-3222911721378690) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5230191407556302423014) 19178523005552896 37093082988197004 18539679266007724 (-18526674854114110) (-1402924196830) (-3223102544879360) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5230703855973734687124) 19178332182052226 37093493394047004 18540089671857724 (-18526293267874910) (-1002732892430) (-3222720715475420) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10457991982384164783718) 38357048152596416 74185348845594846 37078539329533810 (-37054347450993866) (-3524376171012) (-6445823437827580) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10460382807114609753318) 38357045981770304 74186165919657262 37079358503657914 (-37053349679889074) (-2805848390928) (-6446205084828920) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10461407703949474281538) 38356664334768964 74186986731357262 37080179315357914 (-37052586507410674) (-2005465782128) (-6445441426021040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤614942053+(-1)*t+(-2250)*n₀+(-2250)*n₁+(-2092)*n₃+(-2194)*E+(-3139)*tau)
  (row:0≤-272740288903115+1000000000*t+1934135515*n₀+966720646*n₁+(-966001271)*n₃+(-52285)*E+(-168039675)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3048,3140,1133,78,28,9359,21919,23533897363,276826063,653771485,653903365,5939999900000000000,true,114903610811,2,⟨true,880,10993852476,137,142,427943,9082821820,20074577144,0,0⟩,⟨true,880,10993852476,137,142,427943,9082821820,35608836841,0,0⟩,29395080,183697202520,5162321710,192620247989481000,1454097434022752407200,59160908039293684855,56420303932400,8106135048510,29373162,183486798554,5157391910,192399623699924912,1451842748122704802674,59080076260711022455,56343216652940,8095815334890,19314683240,63348571469990,19310036564,63324541959502,19295822216,63266209596106,19715286716,64997895322145,19681784525,64854567842875,39453259191,157088461903535,39401332100,156815140885915,20442787516,68018308750120,20393818764,67808867706327⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13106138925 3140 13100896050 3139 13753865791 (-2266) (-2110) (-2210) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5236268335004446960594) 19203152135594368 37157862207477502 18572108185385518 (-18559426002377008) (-1267717461208) (-3222911371362890) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5237469274676819182852) 19203151048787374 37158273659346362 18572520689116130 (-18558925208499884) (-905587149642) (-3223102194863560) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5237987703129200758162) 19202960225286704 37158686983637962 18572934013407730 (-18558540339013884) (-502477403642) (-3222720365459620) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10472536661999775582278) 38406304241815574 74315724358118542 37144216342363270 (-37118851976365534) (-2535434920440) (-6445822737795980) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10474938541344520026794) 38406302068201586 74316547261856262 37145041349824494 (-37117850388611286) (-1811174297308) (-6446204384797320) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10475975398249283177414) 38405920421200246 74317373910439462 37145867998407694 (-37117080649639286) (-1004954805308) (-6445440725989440) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤647726865+(-1)*t+(-2266)*n₀+(-2266)*n₁+(-2110)*n₃+(-2210)*E+(-3139)*tau)
  (row:0≤-272769804419788+1000000000*t+1935049937*n₀+967191193*n₁+(-966441638)*n₃+(-26167)*E+(-167824144)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4817,3304,1155,714,0,14365,27581,29638024015,274231999,659906956,660045724,5939999900000000000,true,191581215980,2,⟨true,872,13845489351,137,143,427942,8997905277,22841297476,0,0⟩,⟨true,872,13845489351,137,143,427942,8997905277,41184747419,0,0⟩,47472447,419383463114,6014034964,439754936422146422,4786316168480018014304,101007433155931445234,96328300844440,9936688586580,47444867,419021202332,6008576756,439375078891938471,4780834486267829130648,100887409004774681562,96213836767776,9924665974860,56403007417,251220590469338,56390257923,251140054570202,56363888560,250986775487742,56403007417,251220590469338,56337525804,250833560043906,91279035142,474212094490778,91189645029,473592947966516,76922232514,377749231537370,76811212428,377024353868150⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18527271675 3304 18522028800 3303 19070563559 (-2310) (-882) (-2310) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8845027902470892087706) 31308778548813052 69596023364341184 34793677995482952 (-34112031400169422) 52509811200 (-3601825010760172) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8846042502524344893852) 31308776793352973 69596486269218938 34794142851693568 (-34110572848932226) 519316865760 (-3602047328100144) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8846618561306460575304) 31308554476013001 69596952782256698 34794609364731328 (-34110394725772354) 985829903520 (-3601602491466504) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17690055791538883313200) 62617557050181237 139192046623218130 69587355938240392 (-68224062748646138) 105019622400 (-7203650016062136) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17692084991645788925492) 62617553539261079 139192972432973638 69588285650661624 (-68221145646171746) 1038633731520 (-7204094650742080) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17693237109210020288396) 62617108904581135 139193905459049158 69589218676737144 (-68220789399852002) 1971659807040 (-7203204977474800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤543291883+(-1)*t+(-2310)*n₀+(-2310)*n₁+(-882)*n₃+(-2310)*E+(-3303)*tau)
  (row:0≤-282562344905316+1000000000*t+2222937275*n₀+1111345124*n₁+(-1089491204)*n₃+31488*E+(-115035732)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4567,3028,1070,720,204,13601,25713,27624926203,369396751,490137023,490264199,5939999900000000000,true,154484576095,2,⟨true,1175,12904985563,137,111,427974,12113837588,25016725999,0,0⟩,⟨true,1175,12904985563,137,111,427974,12113837588,43977634470,0,0⟩,41193657,342494361012,4629471350,359130962241257916,3684888167915959946778,73374671296036195855,69975616249660,7010176418310,41167945,342177665154,4624886958,358798882941461079,3680380720972153496324,73280188178462810735,69885510027928,7000922060002,46864083048,195843567060927,46852466990,195775426537311,46829396683,195649157511723,51698323170,222784935291087,51636814669,222432351729307,75026415103,365169600294227,74948027396,364660870080655,65051255328,301900945169727,64952452274,301290303319777⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17436753675 3028 17431510800 3027 17975717719 (-2140) (-700) (-1732) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5718240900373703013580) 20177591662990801 45224047110251410 22609076647512920 (-22094897469693370) 165277664198296 (-2246913269942466) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5719005243500553337356) 20177590139776836 45224406942818354 22609438187282582 (-22093683607927842) 165058145699718 (-2247084390759912) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5719455619114727221154) 20177419018959390 45224769934976914 22609801179441142 (-22093564872175042) 165351931876646 (-2246741979502516) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11436481789081403108020) 40355183284813657 90448094128233702 45218153248897336 (-44189794894307146) 330555328059176 (-4493826535300540) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11438010475335103755572) 40355180238385727 90448813793367590 45218876328436660 (-44187367170776090) 330116291062020 (-4494168776935432) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11438911226563451523168) 40354837996750835 90449539777684710 45219602312753780 (-44187129699270490) 330703863415876 (-4493483954420640) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤538964043+(-1)*t+(-2140)*n₀+(-2140)*n₁+(-700)*n₃+(-1732)*E+(-3027)*tau)
  (row:0≤-283458236897257+1000000000*t+2241355542*n₀+1120549717*n₁+(-1094964864)*n₃+8194900*E+(-111349325)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4273,2956,1098,611,205,12847,24671,26403542375,363999539,497403913,497528065,5939999900000000000,true,145797045195,2,⟨true,1158,12334437758,137,112,427973,11937103996,24269444602,0,0⟩,⟨true,1158,12334437758,137,112,427973,11937103996,42571436142,0,0⟩,37985112,300129864584,4307073794,314708616623666936,3063505847807733638464,64696971819456473281,61699908321008,6366931289490,37960442,299840039642,4302704826,314404713490545600,3059583440803476604810,64611042442997951705,61617959591188,6358321510870,39623947665,156972673945017,39613948361,156916348332113,39593058148,156808443057407,44032440275,180184713813277,43977054766,179883573373755,66135153822,308590703742141,66063054925,308142174993905,53496813256,232822546501319,53409536761,232317818031825⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16570630725 2956 16565387850 2955 17224882151 (-2196) (-974) (-1786) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5328712156379718590066) 18881372398128136 41557222575451398 20775691173915576 (-20322988864808714) 148778885303944 (-2173081348135062) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5329514060147830176116) 18881370993591782 41557574721740758 20776044866080698 (-20321941248636366) 148591200622054 (-2173240548213624) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5329953772492612254462) 18881211793513220 41557929709128694 20776399853468634 (-20321783799767582) 148879910765430 (-2172921986404684) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10657424302046906362886) 37762744758295830 83114445067353766 41551382306062548 (-40645977688758816) 297557770308588 (-4346162691901156) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10659028109583129534986) 37762741949223122 83115149359932486 41552089690392792 (-40643882456414120) 297182400944808 (-4346481092058280) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10659907534272693691678) 37762423549065998 83115859334708358 41552799665168664 (-40643567558676552) 297759821231560 (-4345843968440400) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤654251425+(-1)*t+(-2196)*n₀+(-2196)*n₁+(-974)*n₃+(-1786)*E+(-2955)*tau)
  (row:0≤-282288755321335+1000000000*t+2201020261*n₀+1100374281*n₁+(-1076296586)*n₃+7885082*E+(-115083820)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4483,2890,1129,568,251,13491,25051,26745251037,385145787,470126717,470248097,5939999900000000000,true,155242457439,2,⟨true,1225,12494127463,137,107,427978,12629491678,25121521989,0,0⟩,⟨true,1225,12494127463,137,107,427978,12629491678,43929397728,0,0⟩,38998626,319408494910,4025015710,334923706206986650,3391906881059016431690,63038894608671343355,60118640376120,5817153432510,38973576,319105895208,4020839660,334606407780139776,3387667656843448774368,62954517568284037830,60038172071560,5809107577140,43399389566,176538547333063,43388069059,176474451529377,43366336407,176358331028898,49038640200,207364604855490,48979370782,207030921630898,71630026663,343520190124442,71554062075,343034430995810,56681173546,251246857106015,56591050644,250714852501122⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17176707075 2890 17171464200 2889 17975102775 (-2258) (-1122) (-1756) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5206328372951931800242) 18322200072840480 40862543915233966 20428575657169172 (-19852695355326082) 208024336554686 (-1963212316597640) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5207083227349178993498) 18322198630818168 40862889854087494 20428923204238948 (-19851688299763412) 207672259594298 (-1963361087665060) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5207518667001471634333) 18322049859750748 40863238746360794 20429272096512248 (-19851514935223712) 207943585914898 (-1963063391016370) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10412656734830164417730) 36644400106707384 81725087743548882 40857151270884598 (-39705390668423224) 416048672666608 (-3926424629019230) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10414166443624658804242) 36644397222662760 81725779621255938 40857846365024150 (-39703376557297884) 415344518745832 (-3926722171154070) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10415037322929244085912) 36644099680527920 81726477405802538 40858544149570750 (-39703029828218484) 415887171387032 (-3926126777856690) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤798395699+(-1)*t+(-2258)*n₀+(-2258)*n₁+(-1122)*n₃+(-1756)*E+(-2889)*tau)
  (row:0≤-284221400470112+1000000000*t+2230276583*n₀+1115010179*n₁+(-1083476745)*n₃+11349363*E+(-107142127)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3929,2934,1119,555,181,11931,23667,25274320257,348282627,519826595,519949823,5939999900000000000,true,136306816352,2,⟨true,1108,11806873914,137,116,427969,11422481809,23227258571,0,0⟩,⟨true,1108,11806873914,137,116,427969,11422481809,40744373020,0,0⟩,35014454,260236174250,4211637684,272877095056741854,2490042146753846610210,59169582779107360674,56428574061264,6179524853460,34990788,259972805652,4207333506,272600933381301504,2486686159317828397944,59089260423225494937,56351972608332,6171105882270,32604132855,121758253790020,32595916860,121713602326010,32577168128,121623051955195,36095212890,138924677914555,36046457258,138676052256595,57267224079,254759571863007,57201622905,254370695919767,43917939945,179480922755975,43840685400,179062933720482⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15587067375 2934 15581824500 2933 16297020455 (-2238) (-1128) (-1876) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5099864509506212198454) 18188882069638056 38977934672337994 19485936890814400 (-19142218113787460) 112083804777686 (-2237370633532686) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5100735510618478436298) 18188880774978900 38978288553504148 19486292159386722 (-19141259273830106) 112003971734420 (-2237526304872408) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5101175123760505516551) 18188725103639178 38978644965267616 19486648571150190 (-19141079634657098) 112302733337756 (-2237214802938378) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10199729009202132884994) 36377764104285324 77955869269692794 38971873744143070 (-38284436190750274) 224167609339620 (-4474741262761194) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10201471011426665360682) 36377761514967012 77956577032025102 38972584281287714 (-38282518510835566) 224007943253088 (-4475052605440638) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10202350237710719521188) 36377450172287568 77957289855552038 38973297104814650 (-38282159232489550) 224605466459760 (-4474429601572578) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤709953079+(-1)*t+(-2238)*n₀+(-2238)*n₁+(-1128)*n₃+(-1876)*E+(-2933)*tau)
  (row:0≤-280458091251935+1000000000*t+2143011384*n₀+1071358683*n₁+(-1052359609)*n₃+6174305*E+(-123000089)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4234,2936,1130,544,214,12797,24541,26201113567,367548631,492608408,492731720,5939999900000000000,true,148629096055,2,⟨true,1169,12239897533,137,111,427974,12053306869,24291107250,0,0⟩,⟨true,1169,12239897533,137,111,427974,12053306869,42556659615,0,0⟩,37581327,295624111914,4220254844,309983997990228246,3004595375675038927704,63127340814915692406,60202989874248,6196388635580,37556787,295337182172,4215944796,309683130690807575,3000729544026816830720,63042977030653727310,60122534211168,6187952435940,38617493211,151702812901684,38607684665,151647985425640,38587135431,151542757990398,43151321500,175392438533842,43096677711,175097327277540,65597313886,305254886475174,65525615093,304810037184352,50669899435,216653556356052,50585573440,216174756973430⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16497230475 2936 16491987600 2935 17243920399 (-2260) (-1172) (-1832) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5221796542288358353682) 18500493566255776 40484737146370780 20239496872916192 (-19778078480335432) 158239662942796 (-2123106512054532) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5222627520274847967708) 18500492176654657 40485094768236712 20239856015425440 (-19777095336221378) 158036949034066 (-2123262502011984) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5223073814404742129152) 18500336186697205 40485455174450472 20240216421639200 (-19776908435299906) 158329101327698 (-2122950362625304) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10443593073976931961472) 37000987094954765 80969474210556366 40478993704745658 (-39556156920520680) 316479325564164 (-4246213019799016) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10445255029949911189524) 37000984315752527 80970189454288230 40479711989764154 (-39554190632292572) 316073897746704 (-4246524999713920) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10446147618209699512412) 37000672335837623 80970910266715750 40480432802191674 (-39553816830449628) 316658202333968 (-4245900720940560) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤746689923+(-1)*t+(-2260)*n₀+(-2260)*n₁+(-1172)*n₃+(-1832)*E+(-2935)*tau)
  (row:0≤-282323184033482+1000000000*t+2188363215*n₀+1094045871*n₁+(-1069002651)*n₃+8558174*E+(-114751988)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨5312,2984,1059,953,293,15625,27561,29666693659,417256883,433969234,434094562,5939999900000000000,true,176555736229,2,⟨true,1328,13858837647,137,100,427985,13680896517,27537637012,0,0⟩,⟨true,1328,13858837647,137,100,427985,13680896517,48235930926,0,0⟩,46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260,46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620,65001270212,301557200284918,64984447928,301452833484382,64957201860,301284487838802,73243697455,353680387222370,73166567678,353183761379770,97213167614,517850761455450,97120007755,517189667155370,93687447925,492593573956890,93563655603,491722900999632⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19512932175 2984 19507689300 2983 20129803775 (-2118) (-212) (-1532) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5827545793375660192356) 20226107184380948 47290012130436080 23642438520751960 (-22756292650697008) 289202088783976 (-1932012587173196) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5828129526896180926004) 20226105459876179 47290357265303880 23642785671828792 (-22754775471107444) 288555243826870 (-1932176354973168) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5828574675604034525952) 20225941692076207 47290706160766728 23643134567291640 (-22754740548615412) 288807608250422 (-1931848654644488) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11655091573323829798900) 40452214322153659 94580024151899822 47284876987023718 (-45512585248955638) 578404176901084 (-3864025169894264) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11656259040364871266196) 40452210873144121 94580714421635422 47285571289177382 (-45509550889776510) 577110486986872 (-3864352705494208) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11657149337780578466092) 40451883337544177 94581412212561118 47286269080103078 (-45509481044792446) 577615215833976 (-3863697304836848) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤616871599+(-1)*t+(-2118)*n₀+(-2118)*n₁+(-212)*n₃+(-1532)*E+(-2983)*tau)
  (row:0≤-288173216697487+1000000000*t+2338121353*n₀+1168950990*n₁+(-1125027497)*n₃+14279069*E+(-95513410)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3031,3074,1230,106,38,9369,21665,23184366017,277135943,653045771,653174879,5939999900000000000,true,120638941405,2,⟨true,881,10830611389,137,142,427943,9092969685,19921483922,0,0⟩,⟨true,881,10830611389,137,142,427943,9092969685,35297575798,0,0⟩,28808065,179222173210,4843643394,187927846002880690,1413950628895814447835,55391996238288973769,52825985174836,7445890216450,28786401,179015430048,4838918656,187711060339471893,1411744599463365703725,55315131189102125312,52752680867840,7436207654400,18770558660,60806742304490,18765963664,60783335394866,18752054405,60726874317865,19303759365,62980630914300,19270770688,62840785847567,40536717709,162307070748535,40484000255,162027529566715,20280045347,67007142881603,20231460005,66800402062840⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13047418725 3074 13042175850 3073 14110506839 (-2460) (-2248) (-2384) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5132557392535196699904) 18798658304784519 36324136090751720 18157483588792416 (-18131656416416024) 5907649352092 (-3085421064994020) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5133784382360646862766) 18798657239687682 36324564313757914 18157912841083776 (-18131110839609620) 6269429269736 (-3085600104984292) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5134345792042700494353) 18798478199697410 36324994359410674 18158342886736536 (-18130717854801732) 6686188959240 (-3085241850188442) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10265114777211188878908) 37597316580782637 72648272125880504 36314967149780414 (-36263312805067060) 11815298695170 (-6170842125263302) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10267568756862089204632) 37597314450588963 72649128571892892 36315825654363134 (-36262221651454252) 12538858530458 (-6171200205243846) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10268691576226196467806) 37596956370608419 72649988663198412 36316685745668654 (-36261435681838476) 13372377909466 (-6170483695652146) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1063088113+(-1)*t+(-2460)*n₀+(-2460)*n₁+(-2248)*n₃+(-2384)*E+(-3073)*tau)
  (row:0≤-273125608345461+1000000000*t+1932336968*n₀+965947493*n₁+(-964477957)*n₃+355677*E+(-164121894)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3491,3030,1137,238,102,10645,22765,24376527125,310526375,582934431,583061691,5939999900000000000,true,126019495814,2,⟨true,987,11387565976,137,128,427957,10186245342,21571714166,0,0⟩,⟨true,987,11387565976,137,128,427957,10186245342,38051400731,0,0⟩,32262703,220588164756,4638649220,231303185989092000,1926884087056897978615,59147099577350460610,56407133603320,7028712656420,32239939,220351921750,4634058770,231055467529677289,1924112063296655664555,59066700854624959885,56330459320000,7019439948430,25549332626,89481026708390,25543130849,89448020968080,25526567815,89374196007335,27271003631,97238098192828,27230032199,97046171394180,48307177841,203795051592223,48248290559,203464877950215,29664656195,108287967108820,29603459909,107996185450815⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14339263125 3030 14334020250 3029 15078963767 (-2274) (-1798) (-2070) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5198969353133392867206) 18793550015558203 38613330004102666 19303152185681120 (-19186132862853508) 38869958379028 (-2675877859384930) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5199995397432953064226) 18793548822680460 38613714018239464 19303537425482434 (-19185481503261482) 39040735172768 (-2676049319559420) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5200480700092984624371) 18793377362505970 38614100249521564 19303923656764534 (-19185176118984782) 39392317738268 (-2675706229363790) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10397938697348461009184) 37587099998876467 77226659941965314 38606304338248290 (-38372265692793680) 77739916691348 (-5351755714179410) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10399990785947581403224) 37587097613120981 77227427970238910 38607074817850918 (-38370962973609628) 78081470278828 (-5352098634528390) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10400961391267644523514) 37586754692772001 77228200432803110 38607847280415118 (-38370352205056228) 78784635409828 (-5351412454137130) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤739700641+(-1)*t+(-2274)*n₀+(-2274)*n₁+(-1798)*n₃+(-2070)*E+(-3029)*tau)
  (row:0≤-276718793099591+1000000000*t+2054665295*n₀+1027166288*n₁+(-1020847703)*n₃+2096074*E+(-142374954)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3034,3122,1137,88,26,9299,21787,23410110009,274174487,660084276,660215400,5939999900000000000,true,113500809728,2,⟨true,872,10936050681,137,143,427942,8995997880,19929951409,0,0⟩,⟨true,872,10936050681,137,143,427942,8995997880,35362997105,0,0⟩,29039250,180341001150,5074064842,189101019957850650,1418572234188203146050,57782355317779792777,55105612090760,7921883125002,29017464,180133160984,5069191400,188883084004298432,1416358939904051127936,57702938192918816980,55029873931760,7911739868760,19033328730,62108016860730,19028724635,62084333396050,19014651426,62026868066199,19401475080,63615854602335,19368330751,63474823366724,39073899578,155030030508493,39022319046,154759447255869,20296262490,67315724925036,20247549920,67107973266100⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13024350075 3122 13019107200 3121 13729296527 (-2274) (-2098) (-2222) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5223880959427508116536) 19153791466565224 37144527521635048 18565634617357054 (-18554764328290264) (-1489448176228) (-3216832046869434) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5225064077027285607440) 19153790392919056 37144935709044006 18566043846183478 (-18554257372226828) (-1126330473412) (-3217019606951234) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5225584627518386861263) 19153602832837256 37145345750707002 18566453887846474 (-18553879066418136) (-725665312824) (-3216644306470280) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10447761910941257936238) 38307582904112984 74289054986997402 37131269206587832 (-37109528628470608) (-2978896350162) (-6433664088865426) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10450128146140812918046) 38307580756820648 74289871361815318 37132087664240680 (-37108514716343736) (-2252660944530) (-6434039209029026) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10451169247123015425692) 38307205636657048 74290691445141310 37132907747566672 (-37107758104726352) (-1451330623354) (-6433288608067118) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤704946451+(-1)*t+(-2274)*n₀+(-2274)*n₁+(-2098)*n₃+(-2222)*E+(-3121)*tau)
  (row:0≤-272825153356539+1000000000*t+1939339876*n₀+969345248*n₁+(-968688723)*n₃+(-37887)*E+(-167939386)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨5779,3230,1315,1243,411,17273,30193,32239082257,277677320,651721182,651856842,5939999900000000000,true,264288372565,2,⟨true,883,15060551666,137,142,427943,9110735419,24169189933,0,0⟩,⟨true,883,15060551666,137,142,427943,9110735419,43784122224,0,0⟩,55803657,572057236662,5618985520,599844826823899350,7655060347142290000185,111288189870474780760,106132802595680,9076065708720,55773465,571608297260,5613769070,599374080267086465,7647216527388570105435,111158385140005007035,106009011023960,9064832954130,83368343570,420220967056020,83348392285,420086670335150,83316280559,419870992250857,97116712790,515364167567885,97023643074,514705600745637,131196724050,773437865391805,131082886742,772544305002613,128288866998,750263580073357,128136616305,749072058789990⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 277677321 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21498933225 3230 21493690350 3229 22582746039 (-2630) (-144) (-1808) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10471579850271566159708) 36348176702644510 83702350904185744 41846998467687874 (-39824618542592116) 670359428108940 (-3399575242333980) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10472537379201658441694) 36348174639026305 83702854136115412 41847504075885266 (-39822299484382298) 669111524608186 (-3399782951789570) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10473182263797307569939) 36347966929570715 83703361748864912 41848011688634766 (-39822271691136698) 669460484247386 (-3399367339869740) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20943159684476421948724) 72696353349515555 167404701679937502 83693996871165214 (-79649237024076714) 1340718855188736 (-6799150479451510) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20945074742336606512696) 72696349222279145 167405708143796838 83695008087559998 (-79644598907657078) 1338223048187228 (-6799565898362690) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20946364511527904769186) 72695933803367965 167406723369295838 83696023313058998 (-79644543321165878) 1338920967465628 (-6798734674523030) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1083812813+(-1)*t+(-2630)*n₀+(-2630)*n₁+(-144)*n₃+(-1808)*E+(-3229)*tau)
  (row:0≤-288136673220003+1000000000*t+2302834761*n₀+1151316435*n₁+(-1095584569)*n₃+18418100*E+(-93522902)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨5298,3124,1250,1072,359,15889,28385,30296479455,280577847,645011868,645143076,5939999900000000000,true,221869396875,2,⟨true,892,14153112464,137,140,427945,9205683131,23356698443,0,0⟩,⟨true,892,14153112464,137,140,427945,9205683131,42111661682,0,0⟩,49648305,471969197420,5083821094,494895023646434180,5842342992545292480170,93028547337408898919,88719032256316,7942198893750,49619921,471575322218,5078941406,494482016025635703,5835951987942520595580,92915288784301131687,88611020365560,7932036131250,66938050449,313751722534527,66921649173,313647490468255,66893430693,313472172868147,77474977597,381086042555963,77394848574,380560562484311,107106427324,588808629238277,107007074085,588080820235007,100790245865,542400217158415,100659957298,541462695964247⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 280577848 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19936556475 3124 19931313600 3123 20889569359 (-2500) (-356) (-1782) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9172870808336674860784) 32004966160420526 72796313594189068 36394155461295844 (-34867590388521892) 505458837270252 (-3147374059833146) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9173773983396222841376) 32004964324483449 72796761120930056 36394605076204352 (-34865703247489066) 504570262709166 (-3147561980665168) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9174340241482034041158) 32004776403651427 72797212492070056 36395056447344352 (-34865638972238730) 504892000057758 (-3147185958452668) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18345741602452800999708) 64009932271221131 145592627075516710 72788310866167222 (-69735180722985924) 1010917673756448 (-6294748114786604) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18347547952571896960892) 64009928599346977 145593522128998686 72789210095984238 (-69731406440920272) 1009140524634276 (-6295123956450648) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18348680468743519360456) 64009552757682933 145594424871278686 72790112838264238 (-69731277890419600) 1009783999331460 (-6294371912025648) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤953012883+(-1)*t+(-2500)*n₀+(-2500)*n₁+(-356)*n₃+(-1782)*E+(-3123)*tau)
  (row:0≤-286655345816138+1000000000*t+2274573382*n₀+1137175776*n₁+(-1089388613)*n₃+15775520*E+(-98334883)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3272,3088,1133,150,64,10025,22377,23975885519,250928861,721106442,721236138,5939999900000000000,true,120840221502,2,⟨true,798,11200322448,137,155,427930,8234887781,19433113077,0,0⟩,⟨true,798,11200322448,137,155,427930,8234887781,34749876569,0,0⟩,30965301,203016253428,4910113000,212877720135580428,1693477064451060802800,59565680057089603940,56806324228880,7582441403880,30942925,202792193466,4905345128,212642776510940691,1690956390835452978918,59484693638124910740,56729089473440,7572625945752,22377737068,75928639860212,22372365420,75900373475956,22356927148,75834279463028,23378855820,80244644814132,23341598059,80077611875942,43841387639,179799782507836,43785952602,179498342341724,24763950793,86310684303962,24708963054,86062302694572⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 250928862 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13749963975 3088 13744721100 3087 14415409471 (-2266) (-1966) (-2138) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6128591860492382698964) 22312939635857684 44521417401323120 22256274927758704 (-22194509000382278) 18558122614272 (-3438090510569496) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6129708259536577373164) 22312938490969459 44521815092722594 22256673761590306 (-22193940750740220) 18831558155836 (-3438272008339232) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6130206372397425908900) 22312756993199723 44522214840646818 22257073509514530 (-22193593926195196) 19208725438268 (-3437908836388496) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12257183712486103693588) 44625879240772443 89042834740905502 44512549824653214 (-44389017969985912) 37116245202816 (-6876181016371120) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12259416510574493041988) 44625876950995993 89043630123704450 44513347492316418 (-44387881470701796) 37663116285944 (-6876544011910592) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12260412736296190113460) 44625513955456521 89044429619552898 44514146988164866 (-44387187821611748) 38417450850808 (-6875817668009120) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤665445495+(-1)*t+(-2266)*n₀+(-2266)*n₁+(-1966)*n₃+(-2138)*E+(-3087)*tau)
  (row:0≤-274739978381387+1000000000*t+1995370400*n₀+997504410*n₁+(-994659420)*n₃+860885*E+(-154078173)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3378,3110,1078,153,72,10309,22749,24395272005,247380871,731423940,731554560,5939999900000000000,true,119944925331,2,⟨true,786,11396260737,137,157,427928,8118719926,19512883511,0,0⟩,⟨true,786,11396260737,137,157,427928,8118719926,34967502165,0,0⟩,32069255,215160647820,5015789340,225612026428181000,1838668231947311589175,62399195553355150670,59508578072200,7800805766140,32046507,214927909534,5010953290,225367982931329257,1835988602790878495139,62315387797079065145,59428652676960,7790779023510,24176003576,83843209080463,24170260399,83812492729547,24154087112,83741544615238,25357091540,89064342469855,25317844704,88883980301607,45232752751,187390921348155,45176167505,187080046622995,26724363926,95204332966330,26666683624,94937532202247⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 247380872 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14070827925 3110 14065585050 3109 14497774671 (-2156) (-1850) (-2012) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6451631698324768247474) 23439367357082018 47308773231342176 23649856656375530 (-23575554920423188) 23908257776984 (-3537147879244260) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6452702861552507707182) 23439366171361259 47309156842299816 23650241464156408 (-23574993214231944) 24145927474046 (-3537333284515990) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6453168173501996870247) 23439180766089529 47309542623680416 23650627245537008 (-23574662186609444) 24505942380246 (-3536962295038680) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12903263387829108046168) 46878734682117529 94617546398003642 47299713280416924 (-47151109808613724) 47816515521280 (-7074295753652470) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12905405714284586965584) 46878732310676011 94618313619918922 47300482895978680 (-47149986396231236) 48291854915404 (-7074666564195930) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12906336338183565291714) 46878361500132551 94619085182680122 47301254458739880 (-47149324340986236) 49011884727804 (-7073924585241310) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤426946745+(-1)*t+(-2156)*n₀+(-2156)*n₁+(-1850)*n₃+(-2012)*E+(-3109)*tau)
  (row:0≤-275315431937564+1000000000*t+2018395741*n₀+1009021070*n₁+(-1005780126)*n₃+1045512*E+(-150899570)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3292,3126,1080,169,59,10075,22579,24207728977,241787358,748309033,748440325,5939999900000000000,true,118259035740,2,⟨true,768,11308700815,137,160,427925,7935569527,19242173190,0,0⟩,⟨true,768,11308700815,137,160,427925,7935569527,34517656365,0,0⟩,31502614,207925126794,5093589844,218025040597307262,1745401588488743282306,62160008347323113906,59280471390800,7962553712500,31480036,207697406260,5088703906,217786258589392000,1742822629894080563000,62076370943315894825,59200708456076,7952371418750,22894491917,78353513707463,22889057778,78324632974307,22873363861,78256904930960,23831704852,82424045274426,23793943950,82253549040150,43497783137,178181293771223,43442563135,177881613294335,25637172637,90404679258056,25580893111,90147490542943⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 241787359 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13842238575 3126 13836995700 3125 14252177759 (-2160) (-1822) (-2042) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6466853968123465293410) 23556587474638784 46966010363250510 23478346236384018 (-23419089943128498) 16607422556720 (-3656137225548698) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6467960607238326050486) 23556586309877452 46966398746436848 23478735780920214 (-23418507066426586) 16879862234996 (-3656325507593220) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6468429666642980674755) 23556398027832930 46966789230601808 23479126265085174 (-23418177685802254) 17249014394648 (-3655948762724470) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12933707927605177503818) 47113174917797532 93932020663737854 46956692441392704 (-46838179854960752) 33214845091256 (-7312274446211458) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12935921205834899017970) 47113172588274868 93932797430110530 46957471530465096 (-46837014101556928) 33759724447808 (-7312651010300502) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12936859324644208266508) 47112796024185824 93933578398440450 46958252498795016 (-46836355340308264) 34498028767112 (-7311897520563002) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤409939183+(-1)*t+(-2160)*n₀+(-2160)*n₁+(-1822)*n₃+(-2042)*E+(-3125)*tau)
  (row:0≤-274593325417374+1000000000*t+1993801819*n₀+996719712*n₁+(-994132365)*n₃+732243*E+(-155199821)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3314,3114,1070,192,63,10131,22587,24220120901,241720975,748514614,748645402,5939999900000000000,true,117397662405,2,⟨true,768,11314456502,137,160,427925,7933395305,19245754655,0,0⟩,⟨true,768,11314456502,137,160,427925,7933395305,34525906429,0,0⟩,31556114,208972474670,5035164654,219123263502113514,1760905078133895515610,61710999560407796739,58852262660664,7841009550990,31533528,208744070712,5030316156,218883764872781184,1758309639279861242784,61627840365200102862,58772955781992,7830944070180,23175274830,79502437191050,23169761775,79473134764570,23153972438,79404761928615,24182782107,83895060689033,24144686589,83722395171501,43642748965,178884617041170,43587431733,178584143820762,26322913134,93413877517450,26265752253,93150662494765⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 241720976 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13888375875 3114 13883133000 3113 14275207759 (-2140) (-1756) (-2014) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6485435113115873154388) 23603097668773368 47264639262063844 23627677154308614 (-23561371003102858) 18866923648320 (-3629117458500378) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6486517050887248724428) 23603096502032832 47265021049380136 23628060110035844 (-23560770290716114) 19124151418398 (-3629303580198150) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6486976865790662975695) 23602910380335060 47265404953451776 23628444014107484 (-23560455274104058) 19485451792362 (-3628931157408180) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12970870217567543955062) 47206195306013208 94529278460982794 47255354277051008 (-47122741974727982) 37733847271440 (-7258234912152258) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12973034093110295095142) 47206192972532136 94530042035615378 47256120188505468 (-47121540549954494) 38248302811596 (-7258607155547802) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12973953722917123597676) 47205820729136592 94530809843758658 47256887996648748 (-47120910516730382) 38970903559524 (-7257862309967862) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤386831883+(-1)*t+(-2140)*n₀+(-2140)*n₁+(-1756)*n₃+(-2014)*E+(-3113)*tau)
  (row:0≤-274838007813292+1000000000*t+2002524443*n₀+1001081800*n₁+(-998201277)*n₃+825553*E+(-153749309)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3331,3114,1067,200,65,10177,22633,24271870773,242276039,746802589,746933377,5939999900000000000,true,117615257419,2,⟨true,770,11338581404,137,160,427925,7951575737,19288059989,0,0⟩,⟨true,770,11338581404,137,160,427925,7951575737,34601426979,0,0⟩,31699381,210650310318,5035164654,220882599793684206,1781630565758980480803,61953867958152927039,59083880234748,7841009550990,31676749,210420723148,5030316156,220641860477972197,1779012568545688024153,61870474898310877062,59004350325168,7830944070180,23444706334,80671475645775,23439133235,80641797839337,23423238039,80572721676186,24491485899,85252450868690,24453084215,85077747297690,43957813344,180566094845722,43902242390,180263550870922,26749658034,95341857761975,26691932028,95074738612890⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 242276040 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13936610325 3114 13931367450 3113 14312831287 (-2134) (-1734) (-2004) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6502836047622903321988) 23656067616873017 47472753907449198 23731745136012180 (-23662029779729698) 20002518418972 (-3620816485681020) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6503911867469187588990) 23656066444833304 47473134602708270 23732127007515756 (-23661420975696108) 20253849743694 (-3621002607378792) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6504369778832340319485) 23655880323135532 47473517430413354 23732509835220840 (-23661109905761424) 20613356173398 (-3620630184588822) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13005672086538443045028) 47312135202069285 94945507751330066 47463490240246422 (-47324059527774712) 40005036811164 (-7241632966513542) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13007823726231011579032) 47312132857989859 94946269141848210 47464253983253574 (-47322841919707532) 40507699460608 (-7242005209909086) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13008739548957317040022) 47311760614594315 94947034797258378 47465019638663742 (-47322219779838164) 41226712320016 (-7241260364329146) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤376220961+(-1)*t+(-2134)*n₀+(-2134)*n₁+(-1734)*n₃+(-2004)*E+(-3113)*tau)
  (row:0≤-274957840970033+1000000000*t+2006837910*n₀+1003239343*n₁+(-1000221069)*n₃+871384*E+(-153054130)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨3453,3196,1107,202,69,10529,23313,25012605847,261234912,692705223,692839455,5939999900000000000,true,129130441524,2,⟨true,830,11684657407,137,149,427936,8572325872,20254886127,0,0⟩,⟨true,830,11684657407,137,149,427936,8572325872,36224705602,0,0⟩,33659145,230977466460,5443431994,242197143114394260,2018189596838142657150,69220470213216548681,66013860010436,8699964545610,33635833,230733404106,5438324786,241941225485613375,2015315558357146236360,69129864070742594145,65927451161480,8689082788830,25923746355,92097236225877,25917749871,92064342192493,25900787358,91988157926287,27109854837,97462918036653,27068796940,97269870979395,48626041470,206426724728415,48566643151,206092384393553,29481999080,108414047006665,29420470858,108120110341687⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 261234913 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14391691875 3196 14386449000 3195 14840908487 (-2214) (-1810) (-2076) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6410418108903547833724) 23299486331108321 46990966740686362 23491076544308080 (-23418895829384548) 21032821456298 (-3537730444429566) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6411579789528496544004) 23299485086582500 46991382836930124 23491493895777804 (-23418236146062140) 21302661324172 (-3537931662446648) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6412086760208448698406) 23299283868565418 46991801209195068 23491912268042748 (-23417894116342380) 21694956185068 (-3537529037445788) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12820836208553163308116) 46598972628580809 93981933413535454 46982153054703916 (-46837791624960938) 42065642882236 (-7075460883751924) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12823159569803060728676) 46598970139529167 93982765606022978 46982987757643364 (-46836472258316122) 42605322617984 (-7075863319786088) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12824173511162965037480) 46598567703495003 93983602350552866 46983824502173252 (-46835788198876602) 43389912339776 (-7075058069784368) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤449216611+(-1)*t+(-2214)*n₀+(-2214)*n₁+(-1810)*n₃+(-2076)*E+(-3195)*tau)
  (row:0≤-275205315312616+1000000000*t+2016877492*n₀+1008267567*n₁+(-1005090725)*n₃+931143*E+(-151829947)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨5177,3296,1319,972,324,15593,28777,30714012567,251584841,719184956,719323388,5939999900000000000,true,239178427488,2,⟨true,800,14348071062,137,154,427931,8256379523,22602353433,0,0⟩,⟨true,800,14348071062,137,154,427931,8256379523,41077624262,0,0⟩,51405621,485487534180,5970461744,509070006449179548,5948902276176666109656,107938432281752435256,102938222864352,9840812890160,51376845,485087324330,5965029936,508650356478819875,5942439012166758503150,107812085520062392920,102817729070784,9828877398480,66206391157,309869861715688,66191217883,309771382019912,66162526436,309594763151920,75851828227,370780582231696,75772615590,370264858250400,109799189472,607370397018056,109698202255,606625573894730,97219022671,515894184433984,97090769341,514985932542950⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 251584842 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19806533175 3296 19801290300 3295 20821624615 (-2638) (-694) (-1990) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10512549389644684333700) 36948968717912110 82527703840996176 41259143211721072 (-39890616927781464) 452283344015360 (-3906383934268368) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10513691117370001461252) 36948966816968845 82528230124363850 41259671618255824 (-39888681777514522) 451591837168776 (-3906604640376000) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10514358086765109673492) 36948746110861213 82528760301415498 41260201795307472 (-39888542299548698) 451991781191816 (-3906163027183840) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-21025098764672670702644) 73897937384447375 165055407567239746 82518286366072432 (-79781233800095966) 904566687401512 (-7812767863104928) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-21027382220123304957748) 73897933582560845 165056460133975094 82519343179141936 (-79777363499562082) 903183673708344 (-7813209275320192) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-21028716158913521382228) 73897492170345581 165057520488078390 82520403533245232 (-79777084543630434) 903983561754424 (-7812326048935872) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1015091439+(-1)*t+(-2638)*n₀+(-2638)*n₁+(-694)*n₃+(-1990)*E+(-3295)*tau)
  (row:0≤-284566032642978+1000000000*t+2233601109*n₀+1116687469*n₁+(-1079564167)*n₃+12232940*E+(-105718419)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨6519,3386,1296,1396,471,18913,32457,35178512733,375059581,482698663,482840875,5939999900000000000,true,293574377160,2,⟨true,1193,16433711688,137,109,427976,12299264655,28730879191,0,0⟩,⟨true,1193,16433711688,137,109,427976,12299264655,51313241727,0,0⟩,64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430,64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740,113028277336,630975695589439,113002115985,630784515641505,112963706641,630496804419518,131876484040,776579388425870,131762364086,775683726716158,168511704640,1083091647796495,168376991036,1081940093311183,173265588690,1124989361198995,173080438268,1123380213536302⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 375059582 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 23382173925 3386 23376931050 3385 24688511063 (-2592) 200 (-1650) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9002766269368403393596) 30901560410182475 74152937898802250 37073235637506832 (-35592236522750062) 488773013059768 (-2766954234302904) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9003538973663701562134) 30901558041449690 74153482366146264 37073782947142302 (-35589524349319270) 486932576329148 (-2767193521168956) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9004317982899031802317) 30901318754583638 74154032135634456 37074332716630494 (-35589566769804470) 487282545332048 (-2766714735334426) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18005532520087490213012) 61803120756345145 148305875643980666 74146471198208518 (-71184472971762968) 977546025105944 (-5533908462873310) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18007077928678086550088) 61803116018879575 148306964578668694 74147565817479458 (-71179048624901384) 973865151644704 (-5534387036605414) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18008635947148747030454) 61802637445147471 148308064117645078 74148665356455842 (-71179133465871784) 974565089650504 (-5533429464936354) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤1306337137+(-1)*t+(-2592)*n₀+(-2592)*n₁+200*n₃+(-1650)*E+(-3385)*tau)
  (row:0≤-291389440604923+1000000000*t+2399704450*n₀+1199765389*n₁+(-1151716762)*n₃+15768989*E+(-89533873)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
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
  ⟨5096,3306,1290,919,272,15335,28559,30510797465,259257691,697942912,698081764,5939999900000000000,true,230335266515,2,⟨true,824,14253163453,137,150,427935,8507607670,22758673971,0,0⟩,⟨true,824,14253163453,137,150,427935,8507607670,41264650877,0,0⟩,50708484,472615746084,6024961294,495572972141581452,5709440295272013552036,107325356676177775931,102353548019280,9960766575790,50679926,472222878570,6019496476,495161021160628100,5703176184942440510780,107199605888887010030,102233622591576,9948722118020,64049155297,296721750921666,64034565196,296627491228810,64006338705,296455836968325,71974161305,345972609695682,71897581201,345482587865290,105976823662,579078143777786,105878182480,578359439213290,92791208380,484723183612635,92666558398,483854843304762⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.BoundedCert77 _cfg 259257692 :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19546486575 3306 19541243700 3305 20460770879 (-2580) (-742) (-2036) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-10043704935875232678886) 35371222706786238 78792063223811296 39391448109980610 (-38203212058031736) 387474391216888 (-3814041165989510) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-10044837842686261064472) 35371220831628976 78792581060005192 39391968034934840 (-38201366450287232) 387017844143262 (-3814263887359122) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-10045489895804723795491) 35370998110259364 78793102731531472 39392489706461120 (-38201216419173860) 387429519812838 (-3813818242421632) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-20087409857360631822090) 70742445362892550 157584126334729850 78782896163521460 (-76406424061326056) 774948781878352 (-7628082326514202) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-20089675670982688593262) 70742441612578026 157585162007117642 78783936013429920 (-76402732845837048) 774035687731100 (-7628527769253426) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-20090979777219614055300) 70741996169838802 157586205350170202 78784979356482480 (-76402432783610304) 774859039070252 (-7627636479378446) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (width:0≤914284303+(-1)*t+(-2580)*n₀+(-2580)*n₁+(-742)*n₃+(-2036)*E+(-3305)*tau)
  (row:0≤-284003574569193+1000000000*t+2227618867*n₀+1113694603*n₁+(-1080015223)*n₃+10953310*E+(-107823314)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,544*(exceptionalCount f:ℤ)+3306*G_val f.WF f.k (Az z)≤259257692)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZBound77 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.Companion77x331

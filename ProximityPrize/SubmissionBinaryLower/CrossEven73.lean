import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145002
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
private theorem uwF:affineMoments 1048575 2694 11689 2695 = ![3632860,6524616560,0,6841546547093720,13825055185039634690,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2694 11689 11689 = ![27867193,180805824578,0,189588431606978978,1499348397671096013563,0,0,0]:=by
 apply udB 1048575 2694 11689 2695 4497 0 2694 0 2695 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2694 11689 11690 = ![27869887,180837314744,0,189621451404164957,1499734366080402922094,0,0,0]:=by
 rw[show (11690:ℕ)=11689+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2694 11689 14384 = ![31498705,226515060870,3260492524,237517987530877830,2104166226202613504645,44569249337063810054,42504595212056,4392698099020]:=by
 apply udB 1048575 2694 11689 11690 1347 1 2694 2 2692 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2693 11685 2694 = ![3630165,6517356230,0,6833933550194135,13804545771392152700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2693 11685 11686 = ![27850117,180646703382,0,189421581133991031,1497639775256127922428,0,0,0]:=by
 apply udB 1048575 2693 11685 2694 4496 0 2693 0 2694 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2693 11685 14378 = ![31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790]:=by
 apply udB 1048575 2693 11685 11686 1346 1 2692 2 2692 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2693 11685 14379 = ![31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790]:=by
 rw[show (14379:ℕ)=14378+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3867 2694=29523964702∧localMoment 3867 2694=106081740570098:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3867 2693=29515797373∧localMoment 3867 2693=106039924494092:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3866 2693=29498593315∧localMoment 3866 2693=105959386175507:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3867 2694=29523964702∧localMoment 3867 2694=106081740570098:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3865 2693=29481394644∧localMoment 3865 2693=105878889509206:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5050 2694=53656438340∧localMoment 5050 2694=233556917341495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5048 2693=53593759648∧localMoment 5048 2693=233193127889535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 4497 2694=41436841027∧localMoment 4497 2694=165573118601288:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 4494 2693=41363323525∧localMoment 4494 2693=165182605911835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.CrossPay145002
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145002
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
  ⟨3867,2694,1189,630,0,11689,22465,24002508293,228989999,809254796,809367944,5936200000000000000,true,127841529690,2,⟨true,714,10817996137,142,171,427834,7333543751,18149442736,0,0⟩,⟨true,714,10817996137,142,171,427834,7333543751,32633207953,0,0⟩,31498705,226515060870,3260492524,237517987530877830,2104166226202613504645,44569249337063810054,42504595212056,4392698099020,31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790,29523964702,106081740570098,29515797373,106039924494092,29498593315,105959386175507,29523964702,106081740570098,29481394644,105878889509206,53798057219,234382517054915,53735269405,234017768030075,41436841027,165573118601288,41363323525,165182605911835⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15081654225 2694 15076411350 2693 16406897175 (-2378) (-1118) (-2378) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7197778644262042105468) 25472072588570844 55680859510857684 27836087830802982 (-27182882239461244) 34978572720 (-2936592696193820) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7198509064918784174478) 25472071423949927 55681176490438066 27836406083483656 (-27181974554460690) 354503955048 (-2936713200150942) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7198939785782059305871) 25471950919992805 55681495775618614 27836725368664204 (-27181824444775302) 673789135596 (-2936472057970432) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14395557279630003673140) 50944145145665447 111361718952909910 55672175627208622 (-54365764445332240) 69957145440 (-5873185388758822) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14397018120943487811160) 50944142816423613 111362352912070674 55672812132569970 (-54363949075331132) 709007910096 (-5873426396673066) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14397879562670038073946) 50943901808509369 111362991482431770 55673450702931066 (-54363648855960356) 1347578271192 (-5872944112312046) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:0≤623725748+(-2366)*n₀+(-2366)*n₁+5992*n₃+(-2694)*tau ∧ 0≤(-2826222384142)+10000000*t+21859579*n₀+10928086*n₁+(-10671644)*n₃+(-1152919)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.CrossPay145002

namespace ProximityPrize.SubmissionBinaryLower.CrossPay145024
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
private theorem uwF:affineMoments 1048575 2650 11823 2651 = ![3515226,6210232600,0,6511891543428700,12944012415450398425,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2650 11823 11823 = ![27825612,182132343182,0,190979386441764350,1526548670086324260275,0,0,0]:=by
 apply udB 1048575 2650 11823 2651 4586 0 2650 0 2651 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2650 11823 11824 = ![27828262,182163674132,0,191012239289150675,1526937089300972780750,0,0,0]:=by
 rw[show (11824:ℕ)=11823+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2650 11823 14474 = ![31339512,226780542232,3103359350,237796365553899400,2122851593967286428600,42785779838189472175,40803744134400,4112726539350]:=by
 apply udB 1048575 2650 11823 11824 1325 1 2650 2 2648 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2649 11819 2650 = ![3512575,6203207450,0,6504525150280025,12924491473606409675,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2649 11819 11820 = ![27808490,181972006810,0,190811261765325440,1524812951640594610910,0,0,0]:=by
 apply udB 1048575 2649 11819 2650 4585 0 2649 0 2650 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2649 11819 14468 = ![31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900]:=by
 apply udB 1048575 2649 11819 11820 1324 1 2648 2 2648 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2649 11819 14469 = ![31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900]:=by
 rw[show (14469:ℕ)=14468+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3920 2650=30071342885∧localMoment 3920 2650=108504544929310:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3920 2649=30062850640∧localMoment 3920 2649=108461278924790:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3919 2649=30045588485∧localMoment 3919 2649=108379869633345:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3920 2650=30071342885∧localMoment 3920 2650=108504544929310:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3918 2649=30028331629∧localMoment 3918 2649=108298501875462:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5093 2650=53975947421∧localMoment 5093 2650=235501630254913:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5091 2649=53913039739∧localMoment 5091 2649=235135651427165:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 3926 2650=30175058276∧localMoment 3926 2650=108994058171350:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 3923 2649=30114668899∧localMoment 3923 2649=108705756106477:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.CrossPay145024
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145024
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
  ⟨3920,2650,1179,6,0,11823,22423,23833705217,225249999,822661654,822772954,5936200000000000000,true,126380591409,2,⟨true,702,11133948353,137,173,427832,7214060185,18345911386,0,0⟩,⟨true,702,11133948353,137,173,427832,7214060185,33085886715,0,0⟩,31339512,226780542232,3103359350,237796365553899400,2122851593967286428600,42785779838189472175,40803744134400,4112726539350,31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900,30071342885,108504544929310,30062850640,108461278924790,30045588485,108379869633345,30071342885,108504544929310,30028331629,108298501875462,54116971250,236327628299275,54053954722,235960689863283,30175058276,108994058171350,30114668899,108705756106477⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15176025975 2650 15170783100 2649 16521471615 (-2358) (-2346) (-2358) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7299929922055882058598) 25763142392600190 56794641617567444 28392978606438834 (-28371082202202104) 34080409800 (-2888526119250650) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7300614216089104104244) 25763141233867860 56794945643597972 28393283909868832 (-28370768105934782) 340660847142 (-2888640813630350) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7301029610939446181719) 25763026539488160 56795251986115472 28393590252386332 (-28370463322412282) 647003364642 (-2888411294954700) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14599859835238462780282) 51526284753883290 113589283166096866 56785957178363956 (-56742164369917030) 68160819600 (-5777052234990050) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14601228423304906871574) 51526282436418630 113589891218157922 56786567785223952 (-56741536177382386) 681321694284 (-5777281623749450) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14602059213005591026524) 51526053047659230 113590503903192922 56787180470258952 (-56740926610337386) 1294006729284 (-5776822586398150) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:0≤649655798+(-2346)*n₀+(-2346)*n₁+4704*n₃+(-2650)*tau ∧ 0≤(-2833917668699)+10000000*t+22044928*n₀+11020779*n₁+(-11012278)*n₃+(-1121234)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.CrossPay145024

namespace ProximityPrize.SubmissionBinaryLower.CrossPay145000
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
private theorem uwF:affineMoments 1048575 2938 12073 2939 = ![4320330,8462086360,0,8873127973893820,19554155772468505825,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2938 12073 12073 = ![31160589,209911652568,0,220108067438815872,1800649237256550051538,0,0,0]:=by
 apply udB 1048575 2938 12073 2939 4567 0 2938 0 2939 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2938 12073 12074 = ![31163527,209947123042,0,220145260886775969,1801098273753772302619,0,0,0]:=by
 rw[show (12074:ℕ)=12073+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2938 12073 15012 = ![35479449,266282133098,4228883750,279216735602793122,2574318601371585786703,60050413371338395915,57268600423580,6213286909830]:=by
 apply udB 1048575 2938 12073 12074 1469 1 2938 2 2936 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2937 12069 2938 = ![4317391,8453451578,0,8864073761675561,19527554496971260883,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2937 12069 12070 = ![31142641,209736717236,0,219924634662838457,1798696665841720770323,0,0,0]:=by
 apply udB 1048575 2937 12069 2938 4566 0 2937 0 2938 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2937 12069 15006 = ![35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252]:=by
 apply udB 1048575 2937 12069 12070 1468 1 2936 2 2936 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2937 12069 15007 = ![35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252]:=by
 rw[show (15007:ℕ)=15006+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3981 2938=33621299185∧localMoment 3981 2938=126717461415137:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3981 2937=33612828568∧localMoment 3981 2937=126671165760183:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3980 2937=33593754646∧localMoment 3980 2937=126578075713230:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3981 2938=33621299185∧localMoment 3981 2938=126717461415137:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3979 2937=33574686599∧localMoment 3979 2937=126485032431277:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5258 2938=62780762858∧localMoment 5258 2938=287896383320590:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5256 2937=62711097868∧localMoment 5256 2937=287470502837758:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 3987 2938=33735896278∧localMoment 3987 2938=127277174904587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 3984 2937=33670085584∧localMoment 3984 2937=126950716608542:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.CrossPay145000
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145000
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
  ⟨3981,2938,1283,6,0,12073,23825,25345836745,249729999,742171925,742295321,5936200000000000000,true,154575977281,2,⟨true,778,11034842900,147,159,427846,7996098726,19028844474,0,0⟩,⟨true,778,11034842900,147,159,427846,7996098726,34060736504,0,0⟩,35479449,266282133098,4228883750,279216735602793122,2574318601371585786703,60050413371338395915,57268600423580,6213286909830,35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252,33621299185,126717461415137,33612828568,126671165760183,33593754646,126578075713230,33621299185,126717461415137,33574686599,126485032431277,62940389525,288872395221670,62870608525,288445440923726,33735896278,127277174904587,33670085584,126950716608542⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15740159325 2938 15734916450 2937 17137821991 (-2566) (-2554) (-2566) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7396441641524758233264) 26313903301816665 56615468009590614 28303395526196196 (-28284186040265836) 43469343528 (-3203099808195716) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7397416601345656710206) 26313901989958540 56615875223069218 28303804151145028 (-28283767321508916) 453505327838 (-3203256117205352) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7397967680234647260997) 26313745680948904 56616284985335742 28304213913411552 (-28283359475511760) 863267594362 (-3202943339496966) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14792883273083885050012) 52627806568177705 113230935942897290 56606791014256298 (-56568372042421344) 86938687056 (-6406199612075510) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14794833192725682003896) 52627803944461455 113231750369854498 56607608264153962 (-56567534604907504) 907010655676 (-6406512230094782) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14795935350503663105478) 52627491326442183 113232569894387546 56608427788687010 (-56566718912913192) 1726535188724 (-6405886674678010) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:0≤642406232+(-2554)*n₀+(-2554)*n₁+5120*n₃+(-2938)*tau ∧ 0≤(-2811446066986)+10000000*t+21515429*n₀+10756066*n₁+(-10748764)*n₃+(-1217330)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.CrossPay145000

namespace ProximityPrize.SubmissionBinaryLower.CrossPay145030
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
private theorem uwF:affineMoments 1048575 2646 12517 2647 = ![3504628,6182163792,0,6482459307114504,12866061109795511814,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2646 12517 12517 = ![29625583,204218186592,0,214138047363130044,1809559210722495871569,0,0,0]:=by
 apply udB 1048575 2646 12517 2647 4935 0 2646 0 2647 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2646 12517 12518 = ![29628229,204251306574,0,214172776144756359,1809993910882112456424,0,0,0]:=by
 rw[show (12518:ℕ)=12517+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2646 12517 15164 = ![33128887,251158373004,3089330244,263358347151432456,2470483725766453599279,44834022593776436706,42757102471608,4087955807460]:=by
 apply udB 1048575 2646 12517 12518 1323 1 2646 2 2644 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2645 12513 2646 = ![3501981,6175159830,0,6475115131162335,12846628420226072640,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2645 12513 12514 = ![29607775,204044027920,0,213955428970246735,1807576868316018162100,0,0,0]:=by
 apply udB 1048575 2645 12513 2646 4934 0 2645 0 2646 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2645 12513 15158 = ![33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630]:=by
 apply udB 1048575 2645 12513 12514 1322 1 2644 2 2644 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2645 12513 15159 = ![33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630]:=by
 rw[show (15159:ℕ)=15158+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 4174 2646=34589411146∧localMoment 4174 2646=130358843583859:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4174 2645=34579529765∧localMoment 4174 2645=130307268074975:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 4173 2645=34560944466∧localMoment 4173 2645=130215105397958:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4174 2646=34589411146∧localMoment 4174 2646=130358843583859:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4172 2645=34542364458∧localMoment 4172 2645=130122986879627:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5345 2646=59991561675∧localMoment 5345 2646=271475837195940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5343 2645=59924074011∧localMoment 5343 2645=271068726706748:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 4180 2646=34701068305∧localMoment 4180 2646=130912956954815:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 4177 2645=34635317408∧localMoment 4177 2645=130584021163962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.CrossPay145030
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145030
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
  ⟨4174,2646,1176,6,0,12517,23101,24565308013,224909999,823898332,824009464,5936200000000000000,true,134228289748,2,⟨true,701,10994238701,143,174,427831,7203214608,18195356157,0,0⟩,⟨true,701,10994238701,143,174,427831,7203214608,32790200441,0,0⟩,33128887,251158373004,3089330244,263358347151432456,2470483725766453599279,44834022593776436706,42757102471608,4087955807460,33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630,34589411146,130358843583859,34579529765,130307268074975,34560944466,130215105397958,34589411146,130358843583859,34542364458,130122986879627,60115586590,272232641441315,60048005766,271824679214683,34701068305,130912956954815,34635317408,130584021163962⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15899542725 2646 15894299850 2645 17258991343 (-2352) (-2340) (-2352) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7773820669960644533186) 27275551655942474 61240535125130184 30615925907524074 (-30592129398457248) 35093707488 (-2884139383536684) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7774462451113894838942) 27275550431028355 61240837261523426 30616229419229442 (-30591816691380160) 339980333448 (-2884253559231366) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7774878044438923389695) 27275436255333673 61241141902785218 30616534060491234 (-30591513604410520) 644621595240 (-2884025078317656) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15547641330486162682040) 54551103278779161 122481070175929754 61231851777888132 (-61184258759783278) 70187414976 (-5768278763572710) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15548924892792663293552) 54551100828950923 122481674448716238 61232458801298868 (-61183633345629102) 679960666896 (-5768507114962074) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15549756079442720395058) 54550872477561559 122482283731239822 61233068083822452 (-61183027171689822) 1289243190480 (-5768050153134654) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:0≤669037496+(-2342)*n₀+(-2342)*n₁+4696*n₃+(-2646)*tau ∧ 0≤(-2850505477404)+10000000*t+22452546*n₀+11224681*n₁+(-11215955)*n₃+(-1057454)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.CrossPay145030

namespace ProximityPrize.SubmissionBinaryLower.CrossPay145014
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
private theorem uwF:affineMoments 1048575 2992 12481 2993 = ![4480521,8937145888,0,9371263280936656,21031457618242090228,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2992 12481 12481 = ![32873361,228598354920,0,239702473073074440,2026333984763955801220,0,0,0]:=by
 apply udB 1048575 2992 12481 2993 4744 0 2992 0 2993 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2992 12481 12482 = ![32876353,228635698072,0,239741630164208304,2026822704418397557804,0,0,0]:=by
 rw[show (12482:ℕ)=12481+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2992 12481 15474 = ![37352385,288967386896,4466333432,303003921844641776,2881858809624441086968,65459442742553365132,62427058402544,6682750837752]:=by
 apply udB 1048575 2992 12481 12482 1496 1 2992 2 2990 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2991 12477 2992 = ![4477528,8928190832,0,9361873237568984,21003362608486015604,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2991 12477 12478 = ![32854897,228412953734,0,239508066066271451,2024198417151384079934,0,0,0]:=by
 apply udB 1048575 2991 12477 2992 4743 0 2991 0 2992 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2991 12477 15468 = ![37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920]:=by
 apply udB 1048575 2991 12477 12478 1495 1 2990 2 2990 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2991 12477 15469 = ![37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920]:=by
 rw[show (15469:ℕ)=15468+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 4110 2992=36623363761∧localMoment 4110 2992=141861235109090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4110 2991=36614290135∧localMoment 4110 2991=141810478839830:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 4109 2991=36594174541∧localMoment 4109 2991=141709433521124:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4110 2992=36623363761∧localMoment 4110 2992=141861235109090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4108 2991=36574064930∧localMoment 4108 2991=141608437370712:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5420 2992=68120990006∧localMoment 5420 2992=321005244272320:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5418 2991=68047449625∧localMoment 5418 2991=320543224461082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 4744 2992=50584715484∧localMoment 4744 2992=216356837506092:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 4741 2991=50500216217∧localMoment 4741 2991=215877476298836:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.CrossPay145014
namespace ProximityPrize.SubmissionBinaryLower.CrossPay145014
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
  ⟨4110,2992,1316,634,0,12481,24449,26099145463,254319999,728798729,728924393,5936200000000000000,true,167453175722,2,⟨true,792,11061851821,151,157,427848,8142738939,19202493608,0,0⟩,⟨true,792,11061851821,151,157,427848,8142738939,34334716103,0,0⟩,37352385,288967386896,4466333432,303003921844641776,2881858809624441086968,65459442742553365132,62427058402544,6682750837752,37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920,36623363761,141861235109090,36614290135,141810478839830,36594174541,141709433521124,36623363761,141861235109090,36574064930,141608437370712,68288882723,322061345873638,68215223416,321598194581444,50584715484,216356837506092,50500216217,215877476298836⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16224600975 2992 16219358100 2991 17657191663 (-2632) (-1364) (-2632) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7657932466374240769772) 27204264207549111 58631798904331542 29311562475333654 (-28715019707090622) 46753542528 (-3262066105350536) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7658967044952261491800) 27204262826415442 58632232110651064 29311997170207132 (-28713862781808876) 482936527220 (-3262231194074336) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7659550603726970027712) 27204097737691642 58632668004551352 29312433064107420 (-28713636885425900) 918830427508 (-3261900851013552) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15315864922241215847636) 54408528377770285 117263597728212674 58623124910448086 (-57430039374780436) 93507085056 (-6524132206225040) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15317934079397257291692) 54408525615502947 117264464140851718 58623994300195042 (-57427725524216944) 965873054440 (-6524462383672640) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15319101196946674363516) 54408195438055347 117265335928652294 58624866087995618 (-57427273731450992) 1837660855016 (-6523801697551072) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:0≤658482590+(-2620)*n₀+(-2620)*n₁+6508*n₃+(-2992)*tau ∧ 0≤(-2815587077206)+10000000*t+21552439*n₀+10774626*n₁+(-10555341)*n₃+(-1199167)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.CrossPay145014

namespace ProximityPrize.SubmissionBinaryLower.RearPrice77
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
private theorem uwF:affineMoments 1048575 2824 12139 2825 = ![3991725,7515087600,0,7880129222626200,16692083725827948150,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2824 12139 12139 = ![30299118,204333850658,0,214259326556705318,1760137982354905985958,0,0,0]:=by
 apply udB 1048575 2824 12139 2825 4657 0 2824 0 2825 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2824 12139 12140 = ![30301942,204368131194,0,214295272265755442,1760574327317065441194,0,0,0]:=by
 rw[show (12140:ℕ)=12139+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2824 12139 14964 = ![34289430,256527796670,3755548644,268988585985140930,2477860929930539763420,53364467373853883394,50892378063216,5303773073700]:=by
 apply udB 1048575 2824 12139 12140 1412 1 2824 2 2822 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2823 12135 2824 = ![3988900,7507109800,0,7871763904980100,16668460068795361750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2823 12135 12136 = ![30281332,204161357272,0,214078454342736676,1758212339779006285798,0,0,0]:=by
 apply udB 1048575 2823 12135 2824 4656 0 2823 0 2824 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2823 12135 14958 = ![34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900]:=by
 apply udB 1048575 2823 12135 12136 1411 1 2822 2 2822 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2823 12135 14959 = ![34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900]:=by
 rw[show (14959:ℕ)=14958+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3999 2824=32982645800∧localMoment 3999 2824=123085715657050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3999 2823=32973956900∧localMoment 3999 2823=123039320123050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3998 2823=32955360623∧localMoment 3998 2823=122949031889680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3999 2824=32982645800∧localMoment 3999 2824=123085715657050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3997 2823=32936769993∧localMoment 3997 2823=122858788809722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5321 2824=62513831469∧localMoment 5321 2824=286350248355570:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5319 2823=62444435960∧localMoment 5319 2823=285926392691930:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 4657 2824=46447165897∧localMoment 4657 2824=192848535683138:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 4654 2823=46367719815∧localMoment 4654 2823=192410254262720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.RearPrice77
namespace ProximityPrize.SubmissionBinaryLower.RearPrice77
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
  ⟨3999,2824,1329,642,0,12139,23435,24995913079,240039999,772073420,772192028,5936200000000000000,true,154038883510,2,⟨true,748,10664828819,150,165,427840,7686557104,18349288771,0,0⟩,⟨true,748,10664828819,150,165,427840,7686557104,32856395241,0,0⟩,34289430,256527796670,3755548644,268988585985140930,2477860929930539763420,53364467373853883394,50892378063216,5303773073700,34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900,32982645800,123085715657050,32973956900,123039320123050,32955360623,122949031889680,32982645800,123085715657050,32936769993,122858788809722,62696475644,287471332348942,62626946295,287046238030752,46090747889,190894982403490,46011676463,190459912116880⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15689827725 2824 15684584850 2823 17383916855 (-2658) (-1374) (-2658) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7469498446585941814158) 26455608317546268 57421725878200080 28706524238122356 (-28027582700507094) 42304898112 (-3078581341690972) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7470409150087570008626) 26455607049704416 57422115557002838 28706915293049612 (-28026529904014030) 434735531988 (-3078720149453744) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7470950269255827998734) 26455468241941644 57422507710497686 28707307446544460 (-28026327188099086) 826889026836 (-3078442386391144) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14938996883497584953854) 52911216600826540 114843451682026346 57413048439063452 (-56055165364712206) 84609796224 (-6157162679394456) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14940818290500841342790) 52911214065142836 114844231039631862 57413830548917964 (-56053059771726078) 869471063976 (-6157440294920000) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14941900528837357323006) 52910936449617292 114845015346621558 57414614855907660 (-56052654339896190) 1653778053672 (-6156884768794800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:282397204273≤1000000*t+2170494*n₀+1085083*n₁-1059403*n₃-116374*tau):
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
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.RearPrice77


namespace ProximityPrize.SubmissionBinaryLower.uAQg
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
private theorem uwF:affineMoments 1048575 2678 10791 2679 = ![3589860,6409096720,0,6720415388625640,13499634411901754350,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2678 10791 10791 = ![25317852,152736260872,0,160155392450958736,1171745264028246442678,0,0,0]:=by
 apply udB 1048575 2678 10791 2679 4056 0 2678 0 2679 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2678 10791 10792 = ![25320530,152765159170,0,160185694480199583,1172072253225784422655,0,0,0]:=by
 rw[show (10792:ℕ)=10791+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2678 10791 13470 = ![28906372,194662734292,3202754100,204118437911827036,1686887837465103810108,40737349868627542130,38850207472960,4289287979860]:=by
 apply udB 1048575 2678 10791 10792 1339 1 2678 2 2676 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2677 10787 2678 = ![3587181,6401922358,0,6712892535578671,13479488211441971368,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2677 10787 10788 = ![25301706,152594963948,0,160007232061348826,1170332408661001897913,0,0,0]:=by
 apply udB 1048575 2677 10787 2678 4055 0 2677 0 2678 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2677 10787 13464 = ![28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502]:=by
 apply udB 1048575 2677 10787 10788 1338 1 2676 2 2676 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2677 10787 13465 = ![28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502]:=by
 rw[show (13465:ℕ)=13464+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3568 2678=24510432643∧localMoment 3568 2678=83264334211375:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3568 2677=24503669052∧localMoment 3568 2677=83230845371019:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3567 2677=24488146915∧localMoment 3567 2677=83162688401636:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3580 2678=24697169629∧localMoment 3580 2678=84085508138711:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3578 2677=24659184947∧localMoment 3578 2677=83914518562399:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 4794 2678=47575311020∧localMoment 4794 2678=198899453037875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 4792 2677=47517408240∧localMoment 4792 2677=198576744578811:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 3572 2678=24572592593∧localMoment 3572 2678=83537446298727:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 3569 2677=24519196544∧localMoment 3569 2677=83299040553682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQg
namespace ProximityPrize.SubmissionBinaryLower.uAQg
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
  ⟨3568,2678,1234,4,0,10791,21503,22923301349,227629999,814084543,814197019,5936200000000000000,true,118948534419,2,⟨true,709,11030704159,133,171,427834,7290079039,18318686046,0,0⟩,⟨true,709,11030704159,133,171,427834,7290079039,32993424871,0,0⟩,28906372,194662734292,3202754100,204118437911827036,1686887837465103810108,40737349868627542130,38850207472960,4289287979860,28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502,24510432643,83264334211375,24503669052,83230845371019,24488146915,83162688401636,24510432643,83264334211375,24472630133,83094569634823,47752258088,199886061525827,47694214276,199562162698475,24572592593,83537446298727,24519196544,83299040553682⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 14123256675 2678 14118013800 2677 15712646015 (-2468) (-2460) (-2468) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6598296264836549992080) 23514531632302656 50536369279715386 25263842105774466 (-25248712668589100) 33700841096 (-2919136651850926) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6599069727887261141450) 23514530563562466 50536694660393594 25264168635090812 (-25248379887023780) 361378399310 (-2919255021076472) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6599528909704488002607) 23514412194336920 50537022105141666 25264496079838884 (-25248053503684940) 688823147382 (-2919018149949226) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13196592521568136236278) 47029063235720442 101072738497352934 50527684180515368 (-50497425306163138) 67401682192 (-5838273300116010) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13198139447669558535018) 47029061098240062 101073389258709350 50528337239148060 (-50496759743032498) 722756798620 (-5838510038567102) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13199057811304012257332) 47028824359788970 101074044148205494 50528992128644204 (-50496106976354818) 1377646294764 (-5838036296312610) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:(280759961601≤1000000*t+2143824*n₀+1071734*n₁-1075335*n₃-123822*tau ∨ 280660626091≤1000000*t+2149203*n₀+1074423*n₁-1080019*n₃-124132*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

end ProximityPrize.SubmissionBinaryLower.uAQg

set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
namespace ProximityPrize.SubmissionBinaryLower.Cross43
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
private theorem uwF:affineMoments 1048575 2794 10789 2795 = ![3907410,7278202360,0,7631737400535820,15994213657172944765,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2794 10789 10789 = ![26246643,158995105278,0,166718257675452978,1221172930396689194188,0,0,0]:=by
 apply udB 1048575 2794 10789 2795 3997 0 2794 0 2795 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2794 10789 10790 = ![26249437,159025249744,0,166749866404987107,1221513956979632911969,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2794 10789 13584 = ![30152655,204774216920,3637148174,214721082391166780,1785551594347912407445,46476188093387003479,44323196447156,5082004797870]:=by
 apply udB 1048575 2794 10789 10790 1397 1 2794 2 2792 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2793 10785 2794 = ![3904615,7270393130,0,7623548841093185,15971334822090222575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2793 10785 10786 = ![26230267,158850409382,0,166566533210341481,1219719132616900538903,0,0,0]:=by
 apply udB 1048575 2793 10785 2794 3996 0 2793 0 2794 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2793 10785 13578 = ![30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740]:=by
 apply udB 1048575 2793 10785 10786 1396 1 2792 2 2792 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2793 10785 13579 = ![30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740]:=by
 rw[show (13579:ℕ)=13578+1 by decide,momentsNext,ulT]
 decide +kernel
theorem uqL:rankKerD 3547 2794=24953627802∧localMoment 3547 2794=85688606789463:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 3547 2793=24947051543∧localMoment 3547 2793=85655215221217:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqBm:rankKerD 3546 2793=24931136275∧localMoment 3546 2793=85584939921802:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 3547 2794=24953627802∧localMoment 3547 2794=85688606789463:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 3545 2793=24915226594∧localMoment 3545 2793=85514704245391:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 4745 2794=48039295655∧localMoment 4745 2794=201587243283985:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 4743 2793=47980920193∧localMoment 4743 2793=201260891542885:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 3993 2794=32610872239∧localMoment 3993 2794=121160077696097:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 3990 2793=32546974369∧localMoment 3990 2793=120846943013706:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Cross43
namespace ProximityPrize.SubmissionBinaryLower.Cross43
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
  ⟨3547,2794,1204,454,0,10789,21965,23485633065,237489999,780354453,780471801,5936200000000000000,true,122664064810,2,⟨true,740,10971319573,137,165,427840,7605063871,18574286292,0,0⟩,⟨true,740,10971319573,137,165,427840,7605063871,33347134019,0,0⟩,30152655,204774216920,3637148174,214721082391166780,1785551594347912407445,46476188093387003479,44323196447156,5082004797870,30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740,24953627802,85688606789463,24947051543,85655215221217,24931136275,85584939921802,24953627802,85688606789463,24915226594,85514704245391,48175104164,202343240664235,48116621440,202015981868555,32758371539,121874428470985,32694297973,121559966652810⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14242794225 2794 14237551350 2793 15524800535 (-2408) (-1500) (-2408) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6570324465779593789470) 23512414223567081 49669235617970870 24830275786915036 (-24504053631541276) 35557226320 (-3045847802265796) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6571184913277042199990) 23512413108731514 49669581259471752 24830622606145750 (-24503269015581378) 383553773428 (-3045982232329168) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6571652055344368908093) 23512278678668142 49669929020582680 24830970367256678 (-24503052386982378) 731314884356 (-3045713227783358) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13140648923139740634144) 47024828417003471 99338471172291842 49660551542010710 (-49008107231681148) 71114452640 (-6091695600628374) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13142369818134637455184) 47024826187332337 99339162455293606 49661245180472138 (-49006537999761352) 767107546856 (-6091964460755118) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13143304102269290871390) 47024557327205593 99339857977515462 49661940702693994 (-49006104742563352) 1462629768712 (-6091426451663498) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:2372*(n₀+n₁)+2770*tau≤567090294 ∧
(    279672273986≤1000000*t+2110680*n₀+1055170*n₁-1040835*n₃-129311*tau ∨     279519273169≤1000000*t+2112604*n₀+1056116*n₁-1042144*n₃-129445*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 obtain ⟨room,row⟩:=row
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · apply UgZCore.aw2_of_check _aw; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; rcases row with row|row <;> linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

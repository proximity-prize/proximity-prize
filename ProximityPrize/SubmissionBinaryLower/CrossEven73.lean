import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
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
  ⟨3867,2694,1186,630,0,11689,22465,23996182253,224134576,800626400,800739548,5936200000000000000,true,127580877667,2,⟨true,722,8531959991,180,175,427910,7412627550,15942490389,0,0⟩,⟨true,722,8531959991,180,175,427910,7412627550,28179761348,0,0⟩,31498705,226515060870,3260492524,237517987530877830,2104166226202613504645,44569249337063810054,42504595212056,4392698099020,31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790,29523964702,106081740570098,29515797373,106039924494092,29498593315,105959386175507,29523964702,106081740570098,29481394644,105878889509206,53727223529,233969472122652,53664490285,233605203072172,41436841027,165573118601288,41363323525,165182605911835⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15081654225 2694 15076411350 2693 16394932983 (-2372) (-1112) (-2372) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7109909054542440394540) 25200483116631408 55087178703187380 27539293873594614 (-26893052347063972) 34909487784 (-2905281817477892) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7110637064169400781790) 25200481952010491 55087494876695752 27539611320203278 (-26892145468135428) 353628798102 (-2905402321435014) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7111066178645290366111) 25200361448053369 55087813356278704 27539929799786230 (-26891996164047636) 672108381054 (-2905161179254504) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14219818100204699177364) 50400966201786575 110174357337569302 55078587712791886 (-53786104660537696) 69818975568 (-5810563631326966) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14221274119458619951864) 50400963872544741 110174989684586046 55079222606009214 (-53784290902680608) 707257596204 (-5810804639241210) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14222132348410399120506) 50400722864630497 110175626643751950 55079859565175118 (-53783992294505024) 1344216762108 (-5810322354880190) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:0≤623725748+(-2366)*n₀+(-2366)*n₁+5992*n₃+(-2694)*tau ∧ 0≤(-2821861679931)+10000000*t+21859579*n₀+10928086*n₁+(-10671644)*n₃+(-1152919)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3920,2650,1176,6,0,11823,22423,23828912617,220473878,813890661,814001961,5936200000000000000,true,126120260140,2,⟨true,710,8472494080,180,177,427908,7291863033,15762259961,0,0⟩,⟨true,710,8472494080,180,177,427908,7291863033,27879682431,0,0⟩,31339512,226780542232,3103359350,237796365553899400,2122851593967286428600,42785779838189472175,40803744134400,4112726539350,31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900,30071342885,108504544929310,30062850640,108461278924790,30045588485,108379869633345,30071342885,108504544929310,30028331629,108298501875462,54046435481,235914386152030,53983473385,235547927707270,30175058276,108994058171350,30114668899,108705756106477⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15176025975 2650 15170783100 2649 16509515903 (-2352) (-2340) (-2352) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7210656359964239990196) 25488460415429820 56189109541851398 28090259012062618 (-28068595473394550) 34012389600 (-2857728970079400) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7211338291519954135426) 25488459256697490 56189412787909568 28090563535520258 (-28068282157099586) 339812854584 (-2857843664459100) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7211752133129027092901) 25488344562317790 56189718350929568 28090869098540258 (-28067978153074586) 645375874584 (-2857614145783450) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14421312711069241721878) 50976920799542550 112378219014664774 56180517989611524 (-56137190912301922) 68024779200 (-5715457936647550) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14422676574180670012338) 50976918482077890 112378825506781114 56181127036526804 (-56136564279711994) 679625709168 (-5715687325406950) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14423504257398815927288) 50976689093318490 112379436632821114 56181738162566804 (-56135956271661994) 1290751749168 (-5715228288055650) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:0≤649655798+(-2346)*n₀+(-2346)*n₁+4704*n₃+(-2650)*tau ∧ 0≤(-2829479252472)+10000000*t+22044928*n₀+11020779*n₁+(-11012278)*n₃+(-1121234)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3981,2938,1280,6,0,12073,23825,25340466385,244434813,734263622,734387018,5936200000000000000,true,154285520000,2,⟨true,787,9009924233,180,162,427923,8082266746,17090093827,0,0⟩,⟨true,787,9009924233,180,162,427923,8082266746,30140151190,0,0⟩,35479449,266282133098,4228883750,279216735602793122,2574318601371585786703,60050413371338395915,57268600423580,6213286909830,35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252,33621299185,126717461415137,33612828568,126671165760183,33593754646,126578075713230,33621299185,126717461415137,33574686599,126485032431277,62860549745,288384111001057,62790826759,287957693811117,33735896278,127277174904587,33670085584,126950716608542⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15740159325 2938 15734916450 2937 17125876039 (-2560) (-2548) (-2560) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7306487897506394875860) 26033509476262290 56012191434774192 28001803660528506 (-27982798098091660) 43390264320 (-3168968189295350) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7307460011327804783042) 26033508164404165 56012597689620166 28002211326844708 (-27982380337967370) 452467616000 (-3169124498304986) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7308009182578304567305) 26033351855394529 56013006493752006 28002620130976548 (-27981973450104898) 861271747840 (-3168811720596600) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14612975785062333270244) 52067018917068955 112024382793264446 56003607282920918 (-55965596158072992) 86780528640 (-6337936374274778) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14614920012705153084608) 52067016293352705 112025195302956394 56004422615553322 (-55964760637824412) 904935232000 (-6338248992294050) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14616018355206152653134) 52066703675333433 112026012911220074 56005240223817002 (-55963946862099468) 1722543495680 (-6337623436877278) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:0≤642406232+(-2554)*n₀+(-2554)*n₁+5120*n₃+(-2938)*tau ∧ 0≤(-2807234725147)+10000000*t+21515429*n₀+10756066*n₁+(-10748764)*n₃+(-1217330)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4174,2646,1174,6,0,12517,23101,24560564213,220141087,815114957,815226089,5936200000000000000,true,134041929579,2,⟨true,709,8732634135,180,177,427908,7280884141,16011421124,0,0⟩,⟨true,709,8732634135,180,177,427908,7280884141,28383495598,0,0⟩,33128887,251158373004,3089330244,263358347151432456,2470483725766453599279,44834022593776436706,42757102471608,4087955807460,33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630,34589411146,130358843583859,34579529765,130307268074975,34560944466,130215105397958,34589411146,130358843583859,34542364458,130122986879627,60065960745,271929749911967,59998417191,271522128507975,34701068305,130912956954815,34635317408,130584021163962⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15899542725 2646 15894299850 2645 17251270575 (-2348) (-2336) (-2348) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7678373516102664242446) 26984771114051349 60587661421130374 30289535504732514 (-30265992033814058) 35046449928 (-2853391791575934) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7679013391987384272554) 26984769889137230 60587963039095822 30289838498010088 (-30265679845164764) 339414648094 (-2853505967270616) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7679427985284987005579) 26984655713442548 60588267162260230 30290142621174496 (-30265377276292508) 643537812502 (-2853277486356906) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15356747022785629204560) 53969542194996911 121175322767930134 60579070972305012 (-60531984030496898) 70092899856 (-5706783579651210) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15358026774555069264776) 53969539745168673 121175926003861030 60579676958860160 (-60531359653198310) 678829296188 (-5707011931040574) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15358855961150274730826) 53969311393779309 121176534250189846 60580285205188976 (-60530754515453798) 1287075625004 (-5706554969213154) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:0≤669037496+(-2342)*n₀+(-2342)*n₁+4696*n₃+(-2646)*tau ∧ 0≤(-2845895036168)+10000000*t+22452546*n₀+11224681*n₁+(-11215955)*n₃+(-1057454)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨4110,2992,1313,634,0,12481,24449,26092241183,248927488,721033042,721158706,5936200000000000000,true,167146084326,2,⟨true,801,9277241208,180,160,427925,8230478683,17505622739,0,0⟩,⟨true,801,9277241208,180,160,427925,8230478683,30897104479,0,0⟩,37352385,288967386896,4466333432,303003921844641776,2881858809624441086968,65459442742553365132,62427058402544,6682750837752,37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920,36623363761,141861235109090,36614290135,141810478839830,36594174541,141709433521124,36623363761,141861235109090,36574064930,141608437370712,68204909432,321533002963084,68131309597,321070417616676,50584715484,216356837506092,50500216217,215877476298836⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16224600975 2992 16219358100 2991 17645266351 (-2626) (-1358) (-2626) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7564744167015686646480) 26914387132451392 58007046118239824 28999232502888092 (-28409045447625574) 46670532480 (-3227306641836552) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7565775752387693698172) 26914385751317723 58007478330366978 28999666203569202 (-28407889516536196) 481859324804 (-3227471730560352) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7566357336173511720676) 26914220662593923 58007913230588162 29000101103790386 (-28407664613832324) 916759545988 (-3227141387499568) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15129488323540184605852) 53828774227574847 116014092156029238 57998464965556962 (-56818090855850340) 93341064960 (-6454613279197072) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15131551494284198709236) 53828771465307509 116014956580283546 57999332366919182 (-56815778993671584) 963718649608 (-6454943456644672) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15132714661855834754244) 53828441287859909 116015826380725914 58000202167361550 (-56815329188263840) 1833519091976 (-6454282770523104) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:0≤658482590+(-2620)*n₀+(-2620)*n₁+6508*n₃+(-2992)*tau ∧ 0≤(-2811350910198)+10000000*t+21552439*n₀+10774626*n₁+(-10555341)*n₃+(-1199167)*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3999,2824,1326,642,0,12139,23435,24989315359,234950276,763846718,763965326,5936200000000000000,true,153763726649,2,⟨true,756,10954143099,146,163,427922,7769316557,18721362504,0,0⟩,⟨true,756,10954143099,146,163,427922,7769316557,33559162969,0,0⟩,34289430,256527796670,3755548644,268988585985140930,2477860929930539763420,53364467373853883394,50892378063216,5303773073700,34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900,32982645800,123085715657050,32973956900,123039320123050,32955360623,122949031889680,32982645800,123085715657050,32936769993,122858788809722,62618165675,286990506831850,62548693698,286565943628930,46090747889,190894982403490,46011676463,190459912116880⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 15689827725 2824 15684584850 2823 17371973783 (-2652) (-1368) (-2652) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7378457652771136124394) 26173712179721076 56809874600790012 28400645019089196 (-27728937185612370) 42231869472 (-3045777466186396) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7379365687607742859790) 26173710911879224 56810263393892024 28401035188315706 (-27727885274820052) 433776802602 (-3045916273949168) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7379905044730318373866) 26173572104116452 56810654662164536 28401426456588218 (-27727683444127444) 825045075114 (-3045638510886568) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14756915295882967584886) 52347424325176156 113619749127206210 56801290000997132 (-55457874334922758) 84463738944 (-6091554928385304) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14758731365556181055678) 52347421789492452 113620526713410234 56802070339450152 (-55455770513338122) 867553605204 (-6091832543910848) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14759810079801332083830) 52347144173966908 113621309249955258 56802852875995176 (-55455366851952906) 1650090150228 (-6091277017785648) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:281966114210≤1000000*t+2170494*n₀+1085083*n₁-1059403*n₃-116374*tau):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3568,2678,1231,4,0,10791,21503,22918399909,222803413,805408217,805520693,5936200000000000000,true,118721449945,2,⟨true,717,11196678520,131,169,427916,7368593622,18563174990,0,0⟩,⟨true,717,11196678520,131,169,427916,7368593622,33443145457,0,0⟩,28906372,194662734292,3202754100,204118437911827036,1686887837465103810108,40737349868627542130,38850207472960,4289287979860,28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502,24510432643,83264334211375,24503669052,83230845371019,24488146915,83162688401636,24510432643,83264334211375,24472630133,83094569634823,47685862760,199515697772770,47627871850,199192245638126,24572592593,83537446298727,24519196544,83299040553682⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), uqO, uqN⟩
private theorem _aw : _cfg.checkAW 14123256675 2678 14118013800 2677 15700633983 (-2462) (-2454) (-2462) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6518088432622486031060) 23263917083715036 49997761657701174 24994584725417578 (-24979615941917912) 33638690072 (-2888024717674434) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6518859615198019215886) 23263916014974846 49998086241893110 24994910458247652 (-24979283956838864) 360519762014 (-2888143086899980) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6519317203305038592115) 23263797645749300 49998412890584258 24995237106938800 (-24978958369556948) 687168453162 (-2887906215772734) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13036176857152283375998) 46527834138545202 99995523253324510 49989169419801592 (-49959231852820762) 67277380144 (-5776049431763026) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13037719222303349745650) 46527832001064822 99996172421708382 49989820885461740 (-49958567882662666) 721039524028 (-5776286170214118) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13038634398517388498108) 46527595262613730 99996825719090678 49990474182844036 (-49957916708098834) 1374336906324 (-5775812427959626) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:(280365753321≤1000000*t+2143824*n₀+1071734*n₁-1075335*n₃-123822*tau ∨ 280241588809≤1000000*t+2149203*n₀+1074423*n₁-1080019*n₃-124132*tau)):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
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
  ⟨3547,2794,1201,454,0,10789,21965,23479456625,232454345,772036625,772153973,5936200000000000000,true,122419962092,2,⟨true,748,8348249475,180,169,427916,7687058621,16033210944,0,0⟩,⟨true,748,8348249475,180,169,427916,7687058621,28223985936,0,0⟩,30152655,204774216920,3637148174,214721082391166780,1785551594347912407445,46476188093387003479,44323196447156,5082004797870,30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740,24953627802,85688606789463,24947051543,85655215221217,24931136275,85584939921802,24953627802,85688606789463,24915226594,85514704245391,48107174759,201965003144962,48048745675,201638198062602,32758371539,121874428470985,32694297973,121559966652810⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqBm, uqM, uqJ, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 14242794225 2794 14237551350 2793 15512785143 (-2402) (-1494) (-2402) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6490669408853851248590) 23261792318307933 49139806645725150 24565607738265124 (-24242862222574940) 35488762144 (-3013381506295292) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6491527405496730741830) 23261791203472366 49140151420258312 24565953690528118 (-24242078473582762) 382618341532 (-3013515936358664) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6491992812312367186061) 23261656773408994 49140498314854844 24566300585124650 (-24241862711498158) 729512938064 (-3013246931812854) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12981338809300720561664) 46523584606485175 98279613227800402 49131215444710886 (-48485724413748476) 70977524288 (-6026763008687366) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12983054802586479548144) 46523582376814041 98280302776866726 49131907349236874 (-48484156915764120) 765236683064 (-6027031868814110) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12983985616217752436606) 46523313516687297 98280996566059790 49132601138429938 (-48483725391594912) 1459025876128 (-6026493859722490) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:2372*(n₀+n₁)+2770*tau≤567090294 ∧
(    279261706241≤1000000*t+2110680*n₀+1055170*n₁-1040835*n₃-129311*tau ∨     279111121599≤1000000*t+2112604*n₀+1056116*n₁-1042144*n₃-129445*tau)):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

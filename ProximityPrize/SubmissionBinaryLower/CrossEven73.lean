import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2694 11689 11689 = ![27867193,180805824578,0,189588431606978978,1499348397671096013563,0,0,0]:=by
 apply udB 1048575 2694 11689 2695 4497 0 2694 0 2695 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2694 11689 11690 = ![27869887,180837314744,0,189621451404164957,1499734366080402922094,0,0,0]:=by
 rw[show (11690:ℕ)=11689+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2694 11689 14384 = ![31498705,226515060870,3260492524,237517987530877830,2104166226202613504645,44569249337063810054,42504595212056,4392698099020]:=by
 apply udB 1048575 2694 11689 11690 1347 1 2694 2 2692 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2693 11685 2694 = ![3630165,6517356230,0,6833933550194135,13804545771392152700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2693 11685 11686 = ![27850117,180646703382,0,189421581133991031,1497639775256127922428,0,0,0]:=by
 apply udB 1048575 2693 11685 2694 4496 0 2693 0 2694 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2693 11685 14378 = ![31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790]:=by
 apply udB 1048575 2693 11685 11686 1346 1 2692 2 2692 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2693 11685 14379 = ![31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790]:=by
 rw[show (14379:ℕ)=14378+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3867 2694=29523964702/\localMoment 3867 2694=106081740570098:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3867 2693=29515797373/\localMoment 3867 2693=106039924494092:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3866 2693=29498593315/\localMoment 3866 2693=105959386175507:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3867 2694=29523964702/\localMoment 3867 2694=106081740570098:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3865 2693=29481394644/\localMoment 3865 2693=105878889509206:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5050 2694=53656438340/\localMoment 5050 2694=233556917341495:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5048 2693=53593759648/\localMoment 5048 2693=233193127889535:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 4497 2694=41436841027/\localMoment 4497 2694=165573118601288:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 4494 2693=41363323525/\localMoment 4494 2693=165182605911835:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3867,2694,1191,630,0,11689,22465,24008767505,231684000,799719136,799832284,5936200000000000000,true,128015115767,2,
  ⟨true,722,10975415033,140,169,427757,7420966812,18394284693,0,0⟩,⟨true,722,10975415033,140,169,427757,7420966812,33079180348,0,0⟩,
  31498705,226515060870,3260492524,237517987530877830,2104166226202613504645,44569249337063810054,42504595212056,4392698099020,
  31476241,226274826028,3256863706,237266083327419193,2101207060861227361535,44504277474891366137,42442633147400,4386180742790,
  29523964702,106081740570098,29515797373,106039924494092,29498593315,105959386175507,29523964702,106081740570098,29481394644,105878889509206,53845306624,234658152792967,53782482420,234293083576367,41436841027,165573118601288,41363323525,165182605911835⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15081654225 2694 15076411350 2693 16414674797 (-2382) (-1122) (-2382)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7123944058798636967162) 25171925856316784 55024754103228148 27508086518590006 (-26862577009214820) 35024575464 (-2901989521543940)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7124676317992030627774) 25171924691695867 55025071620189500 27508405308651650 (-26861668786833296) 355087338762 (-2902110025501062)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7125108083127570058619) 25171804187738745 55025391442435112 27508725130897262 (-26861518140082844) 674909584374 (-2901868883320552)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14247888108689468207024) 50343851681157327 110049508137650838 55016173002782670 (-53725153984839392) 70049150928 (-5803979039459062)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14249352627076255528248) 50343849351915493 110050143171573542 55016810582905958 (-53723337540076344) 710174677524 (-5804220047373306)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14250216157347334389938) 50343608344001249 110050782816064766 55017450227397182 (-53723036246575440) 1349819168748 (-5803737763012286)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:0<=623725748+(-2366)*n₀+(-2366)*n₁+5992*n₃+(-2694)*tau/\0<=(-2830590938174)+10000000*t+21859579*n₀+10928086*n₁+(-10671644)*n₃+(-1152919)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2650 11823 11823 = ![27825612,182132343182,0,190979386441764350,1526548670086324260275,0,0,0]:=by
 apply udB 1048575 2650 11823 2651 4586 0 2650 0 2651 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2650 11823 11824 = ![27828262,182163674132,0,191012239289150675,1526937089300972780750,0,0,0]:=by
 rw[show (11824:ℕ)=11823+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2650 11823 14474 = ![31339512,226780542232,3103359350,237796365553899400,2122851593967286428600,42785779838189472175,40803744134400,4112726539350]:=by
 apply udB 1048575 2650 11823 11824 1325 1 2650 2 2648 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2649 11819 2650 = ![3512575,6203207450,0,6504525150280025,12924491473606409675,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2649 11819 11820 = ![27808490,181972006810,0,190811261765325440,1524812951640594610910,0,0,0]:=by
 apply udB 1048575 2649 11819 2650 4585 0 2649 0 2650 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2649 11819 14468 = ![31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900]:=by
 apply udB 1048575 2649 11819 11820 1324 1 2648 2 2648 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2649 11819 14469 = ![31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900]:=by
 rw[show (14469:ℕ)=14468+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3920 2650=30071342885/\localMoment 3920 2650=108504544929310:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3920 2649=30062850640/\localMoment 3920 2649=108461278924790:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3919 2649=30045588485/\localMoment 3919 2649=108379869633345:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3920 2650=30071342885/\localMoment 3920 2650=108504544929310:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3918 2649=30028331629/\localMoment 3918 2649=108298501875462:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5093 2650=53975947421/\localMoment 5093 2650=235501630254913:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5091 2649=53913039739/\localMoment 5091 2649=235135651427165:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 3926 2650=30175058276/\localMoment 3926 2650=108994058171350:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 3923 2649=30114668899/\localMoment 3923 2649=108705756106477:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3920,2650,1181,6,0,11823,22423,23838444587,227900000,812968428,813079728,5936200000000000000,true,126553964110,2,
  ⟨true,710,10668901498,143,172,427754,7300072864,17966877210,0,0⟩,⟨true,710,10668901498,143,172,427754,7300072864,32284812032,0,0⟩,
  31339512,226780542232,3103359350,237796365553899400,2122851593967286428600,42785779838189472175,40803744134400,4112726539350,
  31317090,226539998310,3099848100,237544137256250340,2119871550666753288060,42722743598917284050,40743628025800,4106523331900,
  30071342885,108504544929310,30062850640,108461278924790,30045588485,108379869633345,30071342885,108504544929310,30028331629,108298501875462,54164021601,236603393344425,54100968775,236236134706325,30175058276,108994058171350,30114668899,108705756106477⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15176025975 2650 15170783100 2649 16529240863 (-2362) (-2350) (-2362)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7225208978087866489394) 25459578761567850 56125440513022272 28058429441217722 (-28036790146452076) 34125703600 (-2854490779458150)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7225895080273162180544) 25459577602835520 56125745059034002 28058735264628922 (-28036475530203552) 341226122144 (-2854605473837850)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7226311484475069738019) 25459462908455820 56126051921216502 28059042126811422 (-28036170227016052) 648088304644 (-2854375955162200)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14450417947288544351954) 50919157491818610 112250880957006522 56116858847921732 (-56073580258416974) 68251407200 (-5708981555405050)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14451790151659135734254) 50919155174353950 112251490049029982 56117470494744132 (-56072951025919926) 682452244288 (-5709210944164450)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14452622960062950849204) 50918925785594550 112252103773394982 56118084219109132 (-56072340419544926) 1296176609288 (-5708751906813150)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:0<=649655798+(-2346)*n₀+(-2346)*n₁+4704*n₃+(-2650)*tau/\0<=(-2838359752702)+10000000*t+22044928*n₀+11020779*n₁+(-11012278)*n₃+(-1121234)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2938 12073 12073 = ![31160589,209911652568,0,220108067438815872,1800649237256550051538,0,0,0]:=by
 apply udB 1048575 2938 12073 2939 4567 0 2938 0 2939 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2938 12073 12074 = ![31163527,209947123042,0,220145260886775969,1801098273753772302619,0,0,0]:=by
 rw[show (12074:ℕ)=12073+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2938 12073 15012 = ![35479449,266282133098,4228883750,279216735602793122,2574318601371585786703,60050413371338395915,57268600423580,6213286909830]:=by
 apply udB 1048575 2938 12073 12074 1469 1 2938 2 2936 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2937 12069 2938 = ![4317391,8453451578,0,8864073761675561,19527554496971260883,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2937 12069 12070 = ![31142641,209736717236,0,219924634662838457,1798696665841720770323,0,0,0]:=by
 apply udB 1048575 2937 12069 2938 4566 0 2937 0 2938 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2937 12069 15006 = ![35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252]:=by
 apply udB 1048575 2937 12069 12070 1468 1 2936 2 2936 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2937 12069 15007 = ![35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252]:=by
 rw[show (15007:ℕ)=15006+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3981 2938=33621299185/\localMoment 3981 2938=126717461415137:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3981 2937=33612828568/\localMoment 3981 2937=126671165760183:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3980 2937=33593754646/\localMoment 3980 2937=126578075713230:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3981 2938=33621299185/\localMoment 3981 2938=126717461415137:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3979 2937=33574686599/\localMoment 3979 2937=126485032431277:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5258 2938=62780762858/\localMoment 5258 2938=287896383320590:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5256 2937=62711097868/\localMoment 5256 2937=287470502837758:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 3987 2938=33735896278/\localMoment 3987 2938=127277174904587:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 3984 2937=33670085584/\localMoment 3984 2937=126950716608542:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3981,2938,1286,6,0,12073,23825,25351147373,252668000,733424650,733548046,5936200000000000000,true,154866086397,2,
  ⟨true,787,10674172551,152,158,427768,8091456030,18763531429,0,0⟩,⟨true,787,10674172551,152,158,427768,8091456030,33482431773,0,0⟩,
  35479449,266282133098,4228883750,279216735602793122,2574318601371585786703,60050413371338395915,57268600423580,6213286909830,
  35455625,266014688960,4224567828,278936300418509085,2570877652866705300745,59969193019795721090,57191142574384,6204833458252,
  33621299185,126717461415137,33612828568,126671165760183,33593754646,126578075713230,33621299185,126717461415137,33574686599,126485032431277,63020282198,289361236299787,62950443166,288933744492835,33735896278,127277174904587,33670085584,126950716608542⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15740159325 2938 15734916450 2937 17149775905 (-2572) (-2560) (-2572)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7320260182423632962422) 26003763199644790 55948191504795104 27969808703525786 (-27950824441936196) 43548316968 (-3165347251583166)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7321237977797608914642) 26003761887786665 55948599676905672 27970218287106582 (-27950404764547312) 454542933242 (-3165503560592802)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7321790965596534957629) 26003605578777029 55949010397306880 27970629007507790 (-27949995960415472) 865263334450 (-3165190782884416)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14640520354866649259976) 52007526363833955 111896382933306270 55939617368915478 (-55901648845762064) 87096633936 (-6330694498850410)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14642475945614601164416) 52007523740117705 111897199277527406 55940436536077070 (-55900809490984296) 909085866484 (-6331007116869682)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14643581921212453250390) 52007211122098433 111898020718329822 55941257976879486 (-55899991882720616) 1730526668900 (-6330381561452910)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:0<=642406232+(-2554)*n₀+(-2554)*n₁+5120*n₃+(-2938)*tau/\0<=(-2815682980354)+10000000*t+21515429*n₀+10756066*n₁+(-10748764)*n₃+(-1217330)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2646 12517 12517 = ![29625583,204218186592,0,214138047363130044,1809559210722495871569,0,0,0]:=by
 apply udB 1048575 2646 12517 2647 4935 0 2646 0 2647 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2646 12517 12518 = ![29628229,204251306574,0,214172776144756359,1809993910882112456424,0,0,0]:=by
 rw[show (12518:ℕ)=12517+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2646 12517 15164 = ![33128887,251158373004,3089330244,263358347151432456,2470483725766453599279,44834022593776436706,42757102471608,4087955807460]:=by
 apply udB 1048575 2646 12517 12518 1323 1 2646 2 2644 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2645 12513 2646 = ![3501981,6175159830,0,6475115131162335,12846628420226072640,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2645 12513 12514 = ![29607775,204044027920,0,213955428970246735,1807576868316018162100,0,0,0]:=by
 apply udB 1048575 2645 12513 2646 4934 0 2645 0 2646 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2645 12513 15158 = ![33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630]:=by
 apply udB 1048575 2645 12513 12514 1322 1 2644 2 2644 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2645 12513 15159 = ![33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630]:=by
 rw[show (15159:ℕ)=15158+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 4174 2646=34589411146/\localMoment 4174 2646=130358843583859:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 4174 2645=34579529765/\localMoment 4174 2645=130307268074975:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 4173 2645=34560944466/\localMoment 4173 2645=130215105397958:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 4174 2646=34589411146/\localMoment 4174 2646=130358843583859:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 4172 2645=34542364458/\localMoment 4172 2645=130122986879627:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5345 2646=59991561675/\localMoment 5345 2646=271475837195940:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5343 2645=59924074011/\localMoment 5343 2645=271068726706748:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 4180 2646=34701068305/\localMoment 4180 2646=130912956954815:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 4177 2645=34635317408/\localMoment 4177 2645=130584021163962:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨4174,2646,1179,6,0,12517,23101,24569999183,227556000,814190784,814301916,5936200000000000000,true,134507550414,2,
  ⟨true,709,11073789606,142,172,427754,7289080625,18360773079,0,0⟩,⟨true,709,11073789606,142,172,427754,7289080625,33078101285,0,0⟩,
  33128887,251158373004,3089330244,263358347151432456,2470483725766453599279,44834022593776436706,42757102471608,4087955807460,
  33105787,250900481662,3085829586,263087928784603225,2467140496900125811915,44768658407064890445,42694766257248,4081780647630,
  34589411146,130358843583859,34579529765,130307268074975,34560944466,130215105397958,34589411146,130358843583859,34542364458,130122986879627,60190065055,272687403525052,60122428311,272278929745220,34701068305,130912956954815,34635317408,130584021163962⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15899542725 2646 15894299850 2645 17270914763 (-2358) (-2346) (-2358)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7694632413621450637926) 26954175639562198 60518967192662672 30255193339330266 (-30231676246616824) 35164514448 (-2850156577970100)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7695276633427426755902) 26954174414648079 60519270106697050 30255497628676770 (-30231362761898600) 340828781544 (-2850270753664782)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7695693771125632889975) 26954060238953397 60519575525104918 30255803047084638 (-30231058897782884) 646247189412 (-2850042272751072)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-15389264817792540626320) 53908351246018609 121037934310994730 60510386641500516 (-60463352456102430) 70329028896 (-5700313152439542)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-15390553257404492862272) 53908348796190371 121038540139063486 60510995220193524 (-60462725486665982) 681657563088 (-5700541503828906)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-15391387532800905130418) 53908120444801007 121039150975879222 60511606057009260 (-60462117758434550) 1292494378824 (-5700084542001486)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:0<=669037496+(-2342)*n₀+(-2342)*n₁+4696*n₃+(-2646)*tau/\0<=(-2855114852050)+10000000*t+22452546*n₀+11224681*n₁+(-11215955)*n₃+(-1057454)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2992 12481 12481 = ![32873361,228598354920,0,239702473073074440,2026333984763955801220,0,0,0]:=by
 apply udB 1048575 2992 12481 2993 4744 0 2992 0 2993 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2992 12481 12482 = ![32876353,228635698072,0,239741630164208304,2026822704418397557804,0,0,0]:=by
 rw[show (12482:ℕ)=12481+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2992 12481 15474 = ![37352385,288967386896,4466333432,303003921844641776,2881858809624441086968,65459442742553365132,62427058402544,6682750837752]:=by
 apply udB 1048575 2992 12481 12482 1496 1 2992 2 2990 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2991 12477 2992 = ![4477528,8928190832,0,9361873237568984,21003362608486015604,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2991 12477 12478 = ![32854897,228412953734,0,239508066066271451,2024198417151384079934,0,0,0]:=by
 apply udB 1048575 2991 12477 2992 4743 0 2991 0 2992 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2991 12477 15468 = ![37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920]:=by
 apply udB 1048575 2991 12477 12478 1495 1 2990 2 2990 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2991 12477 15469 = ![37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920]:=by
 rw[show (15469:ℕ)=15468+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 4110 2992=36623363761/\localMoment 4110 2992=141861235109090:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 4110 2991=36614290135/\localMoment 4110 2991=141810478839830:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 4109 2991=36594174541/\localMoment 4109 2991=141709433521124:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 4110 2992=36623363761/\localMoment 4110 2992=141861235109090:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 4108 2991=36574064930/\localMoment 4108 2991=141608437370712:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5420 2992=68120990006/\localMoment 5420 2992=321005244272320:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5418 2991=68047449625/\localMoment 5418 2991=320543224461082:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 4744 2992=50584715484/\localMoment 4744 2992=216356837506092:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 4741 2991=50500216217/\localMoment 4741 2991=215877476298836:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨4110,2992,1319,634,0,12481,24449,26105976467,257312000,720208884,720334548,5936200000000000000,true,167759910205,2,
  ⟨true,802,11213260622,149,155,427771,8239829183,19450992653,0,0⟩,⟨true,802,11213260622,149,155,427771,8239829183,34783169083,0,0⟩,
  37352385,288967386896,4466333432,303003921844641776,2881858809624441086968,65459442742553365132,62427058402544,6682750837752,
  37327937,288684931214,4461857400,302707745933120691,2878113610344780811474,65372787494718764060,62344417426720,6673822646920,
  36623363761,141861235109090,36614290135,141810478839830,36594174541,141709433521124,36623363761,141861235109090,36574064930,141608437370712,68372909879,322590273327172,68299191082,322126555678468,50584715484,216356837506092,50500216217,215877476298836⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16224600975 2992 16219358100 2991 17669125195 (-2638) (-1370) (-2638)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7579110861024624213124) 26883623014549346 57940742435147428 28966085675235400 (-28376572790593526) 46836444864 (-3223617684255496)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7580148421454343143076) 26883621633415677 57941176635658652 28966521364300580 (-28375414871120078) 484013621258 (-3223782772979296)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7580733956579282564876) 26883456544691877 57941613523238044 28966958251879972 (-28375187981057998) 920901200650 (-3223452429918512)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-15158221711526106692100) 53767245991770755 115881484789844446 57932171310251578 (-56753145541786244) 93672889728 (-6447235364034960)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-15160296832385544552004) 53767243229503417 115882353190866894 57933042688381938 (-56750829702839348) 968027242516 (-6447565541482560)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-15161467902635423395604) 53766913052055817 115883226966025678 57933916463540722 (-56750375922715188) 1841802401300 (-6446904855360992)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:0<=658482590+(-2620)*n₀+(-2620)*n₁+6508*n₃+(-2992)*tau/\0<=(-2819850916113)+10000000*t+21552439*n₀+10774626*n₁+(-10555341)*n₃+(-1199167)*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row.1,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row.2,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2824 12139 12139 = ![30299118,204333850658,0,214259326556705318,1760137982354905985958,0,0,0]:=by
 apply udB 1048575 2824 12139 2825 4657 0 2824 0 2825 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2824 12139 12140 = ![30301942,204368131194,0,214295272265755442,1760574327317065441194,0,0,0]:=by
 rw[show (12140:ℕ)=12139+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2824 12139 14964 = ![34289430,256527796670,3755548644,268988585985140930,2477860929930539763420,53364467373853883394,50892378063216,5303773073700]:=by
 apply udB 1048575 2824 12139 12140 1412 1 2824 2 2822 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2823 12135 2824 = ![3988900,7507109800,0,7871763904980100,16668460068795361750,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2823 12135 12136 = ![30281332,204161357272,0,214078454342736676,1758212339779006285798,0,0,0]:=by
 apply udB 1048575 2823 12135 2824 4656 0 2823 0 2824 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2823 12135 14958 = ![34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900]:=by
 apply udB 1048575 2823 12135 12136 1411 1 2822 2 2822 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2823 12135 14959 = ![34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900]:=by
 rw[show (14959:ℕ)=14958+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3999 2824=32982645800/\localMoment 3999 2824=123085715657050:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3999 2823=32973956900/\localMoment 3999 2823=123039320123050:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3998 2823=32955360623/\localMoment 3998 2823=122949031889680:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3999 2824=32982645800/\localMoment 3999 2824=123085715657050:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3997 2823=32936769993/\localMoment 3997 2823=122858788809722:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5321 2824=62513831469/\localMoment 5321 2824=286350248355570:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5319 2823=62444435960/\localMoment 5319 2823=285926392691930:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 4657 2824=46447165897/\localMoment 4657 2824=192848535683138:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 4654 2823=46367719815/\localMoment 4654 2823=192410254262720:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3999,2824,1332,642,0,12139,23435,25002441005,242864000,762974826,763093434,5936200000000000000,true,154313696058,2,
  ⟨true,757,10811782117,148,163,427763,7778197495,18587882460,0,0⟩,⟨true,757,10811782117,148,163,427763,7778197495,33287762436,0,0⟩,
  34289430,256527796670,3755548644,268988585985140930,2477860929930539763420,53364467373853883394,50892378063216,5303773073700,
  34265996,256266816068,3751561156,268714928300614728,2474516056355546742380,53290105097690295562,50821460591960,5296265963900,
  32982645800,123085715657050,32973956900,123039320123050,32955360623,122949031889680,32982645800,123085715657050,32936769993,122858788809722,62774836454,287952699627730,62705249715,287527073799170,46090747889,190894982403490,46011676463,190459912116880⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15689827725 2824 15684584850 2823 17395867925 (-2664) (-1380) (-2664)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7392773078961588195314) 26143835931936644 56745028813309540 28368227121900892 (-27697285631966810) 42377825088 (-3042300807299100)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7393686440986642013326) 26143834664094792 56745419377812378 28368619062528228 (-27696231949773666) 435694159044 (-3042439615061872)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7394229323380583853354) 26143695856332020 56745812416529562 28369012101245412 (-27696028348636386) 828732876228 (-3042161851999272)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14785546148234071130738) 52287671829607292 113490057552245266 56736454206620524 (-55394571227631638) 84755650176 (-6084601610610712)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14787372872284178766762) 52287669293923588 113490838681250942 56737238087875196 (-55392463863245350) 871388318088 (-6084879226136256)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14788458637072062446818) 52287391678398044 113491624758685310 56738024165309564 (-55392056660970790) 1657465752456 (-6084323700011056)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:282830299282<=1000000*t+2170494*n₀+1085083*n₁-1059403*n₃-116374*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2678 10791 10791 = ![25317852,152736260872,0,160155392450958736,1171745264028246442678,0,0,0]:=by
 apply udB 1048575 2678 10791 2679 4056 0 2678 0 2679 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2678 10791 10792 = ![25320530,152765159170,0,160185694480199583,1172072253225784422655,0,0,0]:=by
 rw[show (10792:ℕ)=10791+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2678 10791 13470 = ![28906372,194662734292,3202754100,204118437911827036,1686887837465103810108,40737349868627542130,38850207472960,4289287979860]:=by
 apply udB 1048575 2678 10791 10792 1339 1 2678 2 2676 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2677 10787 2678 = ![3587181,6401922358,0,6712892535578671,13479488211441971368,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2677 10787 10788 = ![25301706,152594963948,0,160007232061348826,1170332408661001897913,0,0,0]:=by
 apply udB 1048575 2677 10787 2678 4055 0 2677 0 2678 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2677 10787 13464 = ![28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502]:=by
 apply udB 1048575 2677 10787 10788 1338 1 2676 2 2676 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2677 10787 13465 = ![28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502]:=by
 rw[show (13465:ℕ)=13464+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3568 2678=24510432643/\localMoment 3568 2678=83264334211375:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3568 2677=24503669052/\localMoment 3568 2677=83230845371019:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3567 2677=24488146915/\localMoment 3567 2677=83162688401636:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3580 2678=24697169629/\localMoment 3580 2678=84085508138711:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3578 2677=24659184947/\localMoment 3578 2677=83914518562399:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 4794 2678=47575311020/\localMoment 4794 2678=198899453037875:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 4792 2677=47517408240/\localMoment 4792 2677=198576744578811:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 3572 2678=24572592593/\localMoment 3572 2678=83537446298727:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 3569 2677=24519196544/\localMoment 3569 2677=83299040553682:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3568,2678,1237,4,0,10791,21503,22928148251,230308000,804492599,804605075,5936200000000000000,true,119175301400,2,
  ⟨true,718,11033100904,133,169,427757,7376982879,18407986631,0,0⟩,⟨true,718,11033100904,133,169,427757,7376982879,33128574130,0,0⟩,
  28906372,194662734292,3202754100,204118437911827036,1686887837465103810108,40737349868627542130,38850207472960,4289287979860,
  28884870,194445722274,3199168258,203890884578280924,1684382012650262860224,40676644289114421185,38792314056548,4282886057502,
  24510432643,83264334211375,24503669052,83230845371019,24488146915,83162688401636,24510432643,83264334211375,24472630133,83094569634823,47818701629,200256888316536,47760604897,199932542430824,24572592593,83537446298727,24519196544,83299040553682⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),uqO,uqN⟩
private theorem _aw:_cfg.checkAW 14123256675 2678 14118013800 2677 15724665183 (-2474) (-2466) (-2474)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-6530305752058017662912) 23237469576815376 49940922196032930 24966169959820666 (-24951217868673956) 33762895712 (-2884741456194078)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-6531081487955980077754) 23237468508075186 49941248373196744 24966497285622618 (-24950884290623030) 362236939532 (-2884859825419624)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-6531542264430191458783) 23237350138849640 49941576614001740 24966825526427614 (-24950557111227266) 690477744528 (-2884622954292378)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-13060611495998949954454) 46474939124745882 99881844329988022 49932339888607768 (-49902435706332850) 67525791424 (-5769482908802314)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-13062162967794874784138) 46474936987265502 99882496684315650 49932994540211672 (-49901768550230998) 724473879064 (-5769719647253406)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-13063084520743297546196) 46474700248814410 99883153165925642 49933651021821664 (-49901114191439470) 1380955489056 (-5769245904998914)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:(281180678456<=1000000*t+2143824*n₀+1071734*n₁-1075335*n₃-123822*tau\/281081194092<=1000000*t+2149203*n₀+1074423*n₁-1080019*n₃-124132*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end ProximityPrize.SubmissionBinaryLower.uAQg
set_option linter.all false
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2794 10789 10789 = ![26246643,158995105278,0,166718257675452978,1221172930396689194188,0,0,0]:=by
 apply udB 1048575 2794 10789 2795 3997 0 2794 0 2795 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2794 10789 10790 = ![26249437,159025249744,0,166749866404987107,1221513956979632911969,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2794 10789 13584 = ![30152655,204774216920,3637148174,214721082391166780,1785551594347912407445,46476188093387003479,44323196447156,5082004797870]:=by
 apply udB 1048575 2794 10789 10790 1397 1 2794 2 2792 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2793 10785 2794 = ![3904615,7270393130,0,7623548841093185,15971334822090222575,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2793 10785 10786 = ![26230267,158850409382,0,166566533210341481,1219719132616900538903,0,0,0]:=by
 apply udB 1048575 2793 10785 2794 3996 0 2793 0 2794 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2793 10785 13578 = ![30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740]:=by
 apply udB 1048575 2793 10785 10786 1396 1 2792 2 2792 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2793 10785 13579 = ![30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740]:=by
 rw[show (13579:ℕ)=13578+1 by decide,momentsNext,ulT]
 decide+kernel
theorem uqL:rankKerD 3547 2794=24953627802/\localMoment 3547 2794=85688606789463:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 3547 2793=24947051543/\localMoment 3547 2793=85655215221217:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqBm:rankKerD 3546 2793=24931136275/\localMoment 3546 2793=85584939921802:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 3547 2794=24953627802/\localMoment 3547 2794=85688606789463:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 3545 2793=24915226594/\localMoment 3545 2793=85514704245391:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 4745 2794=48039295655/\localMoment 4745 2794=201587243283985:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 4743 2793=47980920193/\localMoment 4743 2793=201260891542885:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 3993 2794=32610872239/\localMoment 3993 2794=121160077696097:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 3990 2793=32546974369/\localMoment 3990 2793=120846943013706:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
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
private def _cfg:UgZCore.Cfg :=
 ⟨3547,2794,1207,454,0,10789,21965,23491743257,240284000,771158505,771275853,5936200000000000000,true,122907845607,2,
  ⟨true,749,11136715981,135,163,427763,7695730743,18830349572,0,0⟩,⟨true,749,11136715981,135,163,427763,7695730743,33813927154,0,0⟩,
  30152655,204774216920,3637148174,214721082391166780,1785551594347912407445,46476188093387003479,44323196447156,5082004797870,
  30130691,204549727178,3633244956,214485688105692693,1782936386395148740585,46409168231885380262,44259281255200,5074734404740,
  24953627802,85688606789463,24947051543,85655215221217,24931136275,85584939921802,24953627802,85688606789463,24915226594,85514704245391,48243083870,202721956143610,48184547488,202394243262442,32758371539,121874428470985,32694297973,121559966652810⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,uqBm,uqM,uqJ,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 14242794225 2794 14237551350 2793 15536823021 (-2414) (-1506) (-2414)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-6502392113185030038568) 23235333955927013 49083914534121158 24537666656933452 (-24215287884866692) 35625589912 (-3009954012505132)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-6503255003627007150838) 23235332841091446 49084261042589094 24538014343131220 (-24214502401939740) 384489104074 (-3010088442568504)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-6503723881970532977017) 23235198411028074 49084609670214418 24538362970756544 (-24214284906826344) 733116729398 (-3009819438022694)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-13004784217938303935676) 46470667881723335 98167829004592418 49075333282047542 (-48430575738331980) 71251179824 (-6019908021107046)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-13006509998822258160216) 46470665652052201 98168522021528290 49076028654443078 (-48429004772478076) 768978208148 (-6020176881233790)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-13007447755509309812574) 46470396791925457 98169219276778938 49076725909693726 (-48428569782251284) 1466233458796 (-6019638872142170)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
 (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
 (row:2372*(n₀+n₁)+2770*tau<=567090294 /\
(280083222905<=1000000*t+2110680*n₀+1055170*n₁-1040835*n₃-129311*tau\/279928655927<=1000000*t+2112604*n₀+1056116*n₁-1042144*n₃-129445*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 obtain⟨room,row⟩:=row
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 ·apply UgZCore.aw2_of_check _aw;rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22];rcases row with row|row<;>linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,room,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

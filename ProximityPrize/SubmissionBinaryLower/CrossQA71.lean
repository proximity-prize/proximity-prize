import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
private theorem uDcR:affineMoments 1048575 2760 11905 2761 = ![3812941,7015811440,0,7356600972792280,15230003163923217670,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2760 11905 11905 = ![29054953,192102866716,0,201434225131156780,1622727016903783659310,0,0,0]:=by
 apply udB 1048575 2760 11905 2761 4572 0 2760 0 2761 0 0 (by decide) _ _ uDcR
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2760 11905 11906 = ![29057713,192135724516,0,201468678994984360,1623137190152650999210,0,0,0]:=by
 rw[show (11906:ℕ)=11905+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740]:=by
 apply udB 1048575 2760 11905 11906 1380 1 2760 2 2758 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBfD:affineMoments 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,15207949342035194470,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2759 11901 11902 = ![29037529,191937275210,0,201260590054407959,1620914800553598081320,0,0,0]:=by
 apply udB 1048575 2759 11901 2760 4571 0 2759 0 2760 0 0 (by decide) _ _ uBfD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 apply udB 1048575 2759 11901 11902 1379 1 2758 2 2758 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 rw[show (14661:ℕ)=14660+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,742,11256313564,140,165,427761,7621253052,(if q=1 then 18875469464 else 33941407943),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 4010 22945 24623255259 237952528 q (778809070*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.B71QA
namespace ProximityPrize.SubmissionBinaryLower.B71QA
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
 ⟨4010,2760,1230,57,1,11905,22945,24623255259,237952528,778693150,778809070,5936200000000000000,true,134484042805,3,
  ⟨true,742,11256313564,140,165,427761,7621253052,18875469464,0,0⟩,⟨true,742,11256313564,140,165,427761,7621253052,33941407943,0,0⟩,
  32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740,
  32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660,
  32625459395,121098248890560,32616635465,121051750070180,32598311695,120963022322050,32643793946,121187053072050,32598311695,120963022322050,59349922160,267219185009350,59282895539,266816782776552,33679340318,126231096305762,33614314760,125909067685430⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15377352375 2760 15372109500 2759 17000531939 (-2460) (-2346) (-2458)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-7250943071148404634596) 25574821335329684 57065463159770296 28528452399505716 (-28424888907809584) 1783634129036 (-2965837623764860)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-7251682944512181248820) 25574820120117631 57065807371673392 28528797967367792 (-28424479990000276) 2128635946094 (-2965967204837040)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-7252183517080601698160) 25574690539045451 57066154048649392 28529144644343792 (-28424149378542676) 2475031070894 (-2965707901767080)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-14501886132985411963524) 51149642637815799 114130926246256550 57056904762374930 (-56849777779115570) 3567268255828 (-5931675243720920)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-14503365879712965191972) 51149640207391693 114131614670062742 57057595898099082 (-56848959943496954) 4257271889944 (-5931934405865280)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-14504367024849806090652) 51149381045247333 114132308024014742 57058289252051082 (-56848298720581754) 4950062139544 (-5931415799725360)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:283690*1000000<=1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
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
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

import ProximityPrize.SubmissionBinaryLower.TailPayer47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAYl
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem uDcH:affineMoments 1048575 2576 16679 2577 = ![3321753,5704557152,0,5981653163379824,11558049324940664924,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uDbp:affineMoments 1048575 2576 16679 16679 = ![39655556,355508249060,0,372777012616954348,4174259983413442345196,0,0,0]:=by
 apply udB 1048575 2576 16679 2577 7051 0 2576 0 2577 0 0 (by decide) _ _ uDcH
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uDbq:affineMoments 1048575 2576 16679 16680 = ![39658132,355551214164,0,372822064747564548,4175011407899889870996,0,0,0]:=by
 rw[show (16680:ℕ)=16679+1 by decide,momentsNext,uDbp]
 decide+kernel
theorem ufc:affineMoments 1048575 2576 16679 19256 = ![42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600]:=by
 apply udB 1048575 2576 16679 16680 1288 1 2576 2 2574 2 (-2) (by decide) _ _ uDbq
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBe2:affineMoments 1048575 2575 16675 2576 = ![3319176,5697918800,0,5974692356750600,11540118287063783900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uBeX:affineMoments 1048575 2575 16675 16676 = ![39633726,355243623350,0,372499532759360600,4170391035605795150150,0,0,0]:=by
 apply udB 1048575 2575 16675 2576 7050 0 2575 0 2576 0 0 (by decide) _ _ uBe2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBem:affineMoments 1048575 2575 16675 19250 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 apply udB 1048575 2575 16675 16676 1287 1 2574 2 2574 2 (-2) (by decide) _ _ uBeX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2575 16675 19251 = ![42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800]:=by
 rw[show (19251:ℕ)=19250+1 by decide,momentsNext,uBem]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,691,11080441560,166,179,427747,7096799610,(if q=1 then 18175144018 else 32802991623),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 5599 26983 28739932649 221536000 q (836349361*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨5599,2576,1158,1453,0,16679,26983,28739932649,221536000,836241169,836349361,5936200000000000000,true,187755308569,3,
  ⟨true,691,11080441560,166,179,427747,7096799610,18175144018,0,0⟩,⟨true,691,11080441560,166,179,427747,7096799610,32802991623,0,0⟩,
  42976020,413740886460,2850618344,433838294677422660,5246406776695302299400,53705669795308978356,51217772026176,3672308666600,
  42949038,413373751406,2847300456,433453326094395200,5240425264995345274850,53629725527848169700,51145345851600,3666610747800,
  65049504576,303340059931524,65029256600,303220185244900,65003732751,303058733094798,65049504576,303340059931524,64978214053,302897338615292,98074083327,531763926946268,97979536690,531085167774140,107591458582,604243988258408,107457560875,603239152201700⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 20190311625 2576 20185068750 2575 21390862229 (-2316) 590 (-2316)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-10612195029564683414370) 35915340198997864 85367153401979678 42679289860191712 (-39139699269098588) 41159544384 (-2774496353376664)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-10612647736817532180564) 35915338609883458 85367434236884250 42679572583861110 (-39137940162246530) 325771597434 (-2774601703493536)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-10613016118153572412428) 35915233259766586 85367718553342746 42679856900319606 (-39138012591741570) 610088055930 (-2774390880497936)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-21224390046439571624898) 71830680355046690 170734306701874262 85358579669346028 (-78279398491392500) 82319088768 (-5548992703435440)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-21225295460945269157286) 71830677176817878 170734868371683406 85359145116684824 (-78275880277688384) 651543194868 (-5549203403669184)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-21226032223617349621014) 71830466476584134 170735437004600398 85359713749601816 (-78276025136678464) 1220176111860 (-5548781757677984)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:295564*1000000<=1000000*t+2377302*n₀+1188543*n₁-1089606*n₃-77161*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.uAYl

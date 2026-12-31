import ProximityPrize.SubmissionBinaryLower.ColdGate80
import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.Miss80
import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.Slope78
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
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem ufcAux0:affineMoments 1048575 1110 22885 1111 = ![617716,457109840,0,479313721923080,399148501931444870,0,0,0]:=uel' (by decide+kernel)
private theorem ufcAux1:affineMoments 1048575 1110 22885 22885 = ![24797743,290556989216,0,304670781324739580,4651668172834093469585,0,0,0]:=udB_m ufcAux0 (by decide+kernel)
private theorem ufcAux2:affineMoments 1048575 1110 22885 22886 = ![24798853,290582391566,0,304697417593275335,4652277743839534222760,0,0,0]:=udB_s ufcAux1 (by decide+kernel)
theorem ufc:affineMoments 1048575 1110 22885 23996 = ![25414903,304908942156,228246340,319719879922307400,5001676828837736937455,5610034598303907170,5350151194040,126733703140]:=udB_t ufcAux2 (by decide+kernel)
private theorem ufaAux0:affineMoments 1048575 1109 22881 1110 = ![616605,455876630,0,478020609363935,397713146990793920,0,0,0]:=uel' (by decide+kernel)
private theorem ufaAux1:affineMoments 1048575 1109 22881 22882 = ![24772639,290219587920,0,304316990786791119,4645652155565162640180,0,0,0]:=udB_m ufaAux0 (by decide+kernel)
private theorem ufaAux3:affineMoments 1048575 1109 22881 23990 = ![25387579,304517660350,227630290,319309591630432729,4994291674167572140235,5593818699045821645,5334686492000,126277826510]:=udB_t ufaAux1 (by decide+kernel)
theorem ufa:affineMoments 1048575 1109 22881 23991 = ![25387579,304517660350,227630290,319309591630432729,4994291674167572140235,5593818699045821645,5334686492000,126277826510]:=udB_s ufaAux3 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨7820,1110,0,2336,1022,22885,27325,28833984835,701023616,683788879,683835499,1000000000000000000000,false,0,2,⟨true,2546,19222669995,96,55,427871,26271946177,45492519020,0,0⟩,⟨true,2546,19222669995,96,55,427871,26271946177,77850168523,0,0⟩,25414903,304908942156,228246340,319719879922307400,5001676828837736937455,5610034598303907170,5350151194040,126733703140,25387579,304517660350,227630290,319309591630432729,4994291674167572140235,5593818699045821645,5334686492000,126277826510,63324511525,354104067217615,63271416010,353785023374475,63254678925,353649342935960,81605696468,511843311678987,81498698200,511035333952915,63324511525,354104067217615,63237944059,353513697198167,108518761301,775593640141455,108360509124,774208614751122⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-6357198700521120758878) 17359439565723275 45774952784337634 22885959099355914 (-10743578572823792) 4288531382900184 (-421233812973410)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-6357140233401775807042) 17359438626382852 45774950307413260 22885957860975830 (-10742529044182346) 4284562665654712 (-421242235294140)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-6357110768713046113907) 17359430204062122 45774950307413260 22885957860975830 (-10742635537049546) 4284516075025312 (-421225367858830)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-12714397391746337591248) 34718879106058971 91549905501731366 45771918165242096 (-21487157129935890) 8577062759527332 (-842467625330770)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-12714280457507647687576) 34718877227378125 91549900547882618 45771915688481928 (-21485058072652998) 8569125325036388 (-842484469972230)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-12714221528130188301306) 34718860382736665 91549900547882618 45771915688481928 (-21485271058387398) 8569032143777588 (-842450735101610)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (hi:2097166+11*n₃<=7*t+8*(n₀+n₁))
  (row:2097166+6*n₃<=6*t+7*(n₀+n₁)+E)
  (row79:2097166+n₃+tau<=6*t+7*(n₀+n₁)+2*E)
  (row80:4194332+13*n₃<=11*t+16*(n₀+n₁)+3*E)
  (short:1000*t+1278*(2*n₀+n₁)<=318991000+1210*n₃):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,row79,row80,hn0,hv,ec,short]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,row79,row80,hn0,hv,ec,short]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,row79,row80,hn0,hv,ec,short]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,row79,row80,hn0,hv,ec,short]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,row79,row80,hn0,hv,ec,short]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,row79,row80,hn0,hv,ec,short]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98754)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (ec:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=296264)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 refine UgZAFuCore.ugZLiftMiss _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 28833984835 271243999 5939999900000000000 ⟨true,845,10728932091,172,151,427775,8685039379,(if q=1 then 19411874318 else 34482332518),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((7820:ℤ)*1476501+2336*(count f.k 3:ℤ)+1022*(exceptionalCount f:ℤ))-1+1110*((f.WF:ℤ)-1048574)<=(28833984835:ℤ)
   omega
 . change (2*(1022:ℤ)+1110)*86000<=(271243999:ℤ)+1
   decide
end
end ProximityPrize.SubmissionBinaryLower.Slope78
namespace ProximityPrize.SubmissionBinaryLower.Slope77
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
private theorem uAmD:affineMoments 1048575 1056 14165 1057 = ![559153,393643712,0,412764758488544,327012879912548984,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAl9:affineMoments 1048575 1056 14165 14165 = ![14407755,105788432510,0,110927098113750050,1049316748161246779060,0,0,0]:=by
 apply udB 1048575 1056 14165 1057 6554 0 1056 0 1057 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAmA:affineMoments 1048575 1056 14165 14166 = ![14408811,105803390750,0,110942782949701010,1049538923862492127460,0,0,0]:=by
 rw[show (14166:ℕ)=14165+1 by decide,momentsNext,uAl9]
 decide+kernel
theorem ufc:affineMoments 1048575 1056 14165 15222 = ![14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040]:=by
 apply udB 1048575 1056 14165 14166 528 1 1056 2 1054 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAay:affineMoments 1048575 1055 14161 1056 = ![558096,392527520,0,411594348020240,325776926458019960,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAav:affineMoments 1048575 1055 14161 14162 = ![14391479,105643825352,0,110775466678556815,1047657831715159149440,0,0,0]:=by
 apply udB 1048575 1055 14161 1056 6553 0 1055 0 1056 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAaw:affineMoments 1048575 1055 14161 15216 = ![14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520]:=by
 apply udB 1048575 1055 14161 14162 527 1 1054 2 1054 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 1055 14161 15217 = ![14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520]:=by
 rw[show (15217:ℕ)=15216+1 by decide,momentsNext,uAaw]
 decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨4809,1056,496,1742,579,14165,18389,19431136637,433889712,431958718,432003070,5936200000000000000,true,40093390952,2,
  ⟨true,1335,11103371264,112,96,427830,13739371279,24840645391,0,0⟩,⟨true,1335,11103371264,112,96,427830,13739371279,42812690779,0,0⟩,
  14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040,
  14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520,
  21950587981,78387001725144,21931977955,78312657445240,21922383196,78263847038608,27865704670,110224123618772,27820169481,109997121933070,26974275125,105210757040760,26929890316,104992247062648,41887430452,198071712255256,41811059086,197612421173588⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15960360075 1056 15955117200 1055 16281361401 (-992) 2492 166=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-2140869115124586245404) 6456801248666814 16576145454249484 8287163557502896 (-5651756129072486) 877137276824770 (-240838264542128)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-2140873587086941359940) 6456800695591147 16576164593080902 8287183406346480 (-5651281126620934) 876136325857320 (-240845515986240)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-2140895427559289440436) 6456793444147035 16576185058056774 8287203871322352 (-5651332536620806) 876132901274664 (-240830992468000)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-4281738225293471734316) 12913602482385637 33152290870124154 16574327095820496 (-11303512245060898) 1754274551618408 (-481676528526688)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-4281747169218181963388) 12913601376234303 33152329147786990 16574366793507664 (-11302562240157794) 1752272649683508 (-481691031414912)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-4281790850162878124380) 12913586873346079 33152370077738734 16574407723459408 (-11302665060157538) 1752265800518196 (-481661984378432)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:331572000000<=1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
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
end
end ProximityPrize.SubmissionBinaryLower.Slope77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice77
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
private theorem uAmD:affineMoments 1048575 1844 13647 1845 = ![1702935,2093474760,0,2195164249729620,3036460948438496865,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAl9:affineMoments 1048575 1844 13647 13647 = ![23471724,170703632910,0,178995540766483134,1637393689310776258455,0,0,0]:=by
 apply udB 1048575 1844 13647 1845 5901 0 1844 0 1845 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAmA:affineMoments 1048575 1844 13647 13648 = ![23473568,170728797978,0,179021928225961988,1637753798970284178993,0,0,0]:=by
 rw[show (13648:ℕ)=13647+1 by decide,momentsNext,uAl9]
 decide+kernel
theorem ufc:affineMoments 1048575 1844 13647 15492 = ![25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670]:=by
 apply udB 1048575 1844 13647 13648 922 1 1844 2 1842 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAay:affineMoments 1048575 1843 13643 1844 = ![1701090,2090072580,0,2191596810537210,3029882590567692825,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAav:affineMoments 1048575 1843 13643 13644 = ![23454390,170536754080,0,178820555824170610,1635427893937566455125,0,0,0]:=by
 apply udB 1048575 1843 13643 1844 5900 0 1843 0 1844 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAaw:affineMoments 1048575 1843 13643 15486 = ![25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090]:=by
 apply udB 1048575 1843 13643 13644 921 1 1842 2 1842 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 1843 13643 15487 = ![25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090]:=by
 rw[show (15487:ℕ)=15486+1 by decide,momentsNext,uAaw]
 decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨4557,1844,867,1339,446,13647,21023,22253442541,422851488,443177963,443255411,5936200000000000000,true,87163111229,2,
  ⟨true,1303,11126702080,128,100,427826,13390374977,24514979905,0,0⟩,⟨true,1303,11126702080,128,100,427826,13390374977,42335863342,0,0⟩,
  25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670,
  25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090,
  31604920827,116854551475243,31590853883,116790411873667,31575751470,116713861816017,38711562654,154474917984327,38660563985,154205881093747,46093105530,196711892278505,46035388543,196387592192267,55146298934,252525663724305,55060596343,252003647488835⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 16243475325 1844 16238232450 1843 17093291681 (-1734) 944 (-842)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-3358515444045446552270) 11146933702656108 26768669768154850 13382709729640016 (-11776044574475434) 533856185775064 (-753452744618882)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-3358679533463024978076) 11146932772005690 26768776789404398 13382817868468126 (-11775182032348522) 532973942605730 (-753491379508504)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-3358814048408521169090) 11146894137116068 26768885868782942 13382926947846670 (-11775241415816426) 533026909639602 (-753414046823044)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-6717030880513169685274) 22293867380159502 53537339475907422 26765419429082580 (-23552089122378768) 1067712370345036 (-1506905487537596)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-6717359059348326536886) 22293865518858666 53537553518406518 26765635706738800 (-23550364038124944) 1065947884006368 (-1506982757316840)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-6717628089239318918914) 22293788249079422 53537771677163606 26765853865495888 (-23550482805060752) 1066053818074112 (-1506828091945920)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:301323000000<=1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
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
end
end ProximityPrize.SubmissionBinaryLower.JetPrice77
namespace ProximityPrize.SubmissionBinaryLower.JetPrice78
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
private theorem uAmD:affineMoments 1048575 1444 13349 1445 = ![1044735,1005731560,0,1054584467661220,1142378624594016565,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAl9:affineMoments 1048575 1444 13349 13349 = ![18240063,128190978088,0,134417841935029348,1200482800762717982773,0,0,0]:=by
 apply udB 1048575 1444 13349 1445 5952 0 1444 0 1445 0 0 (by decide) _ _ uAmD
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAmA:affineMoments 1048575 1444 13349 13350 = ![18241507,128210254044,0,134438054219550202,1200752614548786862819,0,0,0]:=by
 rw[show (13350:ℕ)=13349+1 by decide,momentsNext,uAl9]
 decide+kernel
theorem ufc:affineMoments 1048575 1444 13349 14794 = ![19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270]:=by
 apply udB 1048575 1444 13349 13350 722 1 1444 2 1442 2 (-2) (by decide) _ _ uAmA
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAay:affineMoments 1048575 1443 13345 1444 = ![1043290,1003644980,0,1052396533081010,1139219247060193325,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAav:affineMoments 1048575 1443 13345 13346 = ![18223827,128045128802,0,134264908040270861,1198843598253791729573,0,0,0]:=by
 apply udB 1048575 1443 13345 1444 5951 0 1443 0 1444 0 0 (by decide) _ _ uAay
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAaw:affineMoments 1048575 1443 13345 14788 = ![19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290]:=by
 apply udB 1048575 1443 13345 13346 721 1 1442 2 1442 2 (-2) (by decide) _ _ uAav
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 1443 13345 14789 = ![19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290]:=by
 rw[show (14789:ℕ)=14788+1 by decide,momentsNext,uAaw]
 decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨4514,1444,657,1521,481,13349,19125,20311618851,409189968,457981390,458042038,5936200000000000000,true,55565959398,2,
  ⟨true,1260,10743241737,121,102,427824,12958318613,23699463198,0,0⟩,⟨true,1260,10743241737,121,102,427824,12958318613,40920854407,0,0⟩,
  19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270,
  19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290,
  25232347025,88760569312195,25217442685,88698743250515,25205452613,88639929162735,31338115330,120200349435635,31292576693,119972752010735,33739273034,133338973328755,33691182925,133091951255535,46824744410,211856612889715,46746854908,211394278099017⟩
abbrev udx(q:ℕ)(G:ℤ):=_cfg.udx78 (2*G*JetTail78.rebate _cfg (_cfg.aux1*q)) q
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 15511569975 1444 15506327100 1443 16085508755 (-1314) 1728 (-352)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-2737070926438979856674) 8822846519972298 21962049274442336 10979707317018312 (-9086550299336508) 631590458181916 (-477462323268082)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-2737115710431985956376) 8822845807169111 21962098311866714 10979757241708018 (-9085926091121778) 630737271877816 (-477480871412704)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-2737176768642137159174) 8822827259024489 21962148999437738 10979807929279042 (-9085992748749426) 630750850283448 (-477443736548444)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-5474141846902024502128) 17645693020679645 43924098500930158 21959414610062254 (-18173100578832414) 1263180914984324 (-954924645493596)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-5474231414888036701532) 17645691595073271 43924196575778914 21959514459441666 (-18171852162402954) 1261474542376124 (-954961741782840)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-5474353531308339107128) 17645654498784027 43924297950920962 21959615834583714 (-18171985477658250) 1261501699187388 (-954887472054320)=true:=by decide+kernel
private theorem rebate1(G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*1)=211477487108160*G:=by
 change 2*G*(481*(481-1)*(457981390+1))=_;ring
private theorem rebate2(G:ℤ):2*G*JetTail78.rebate _cfg (_cfg.aux1*2)=422954973754560*G:=by
 change 2*G*(481*(481-1)*(915962780+1))=_;ring
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau G:ℤ)(ng:0<=G)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:310239000000<=1000000*t+1244463*(n₀+n₁)-1029985*n₃-54119*tau+71490*E+23969*G):
  udx q G t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check _aw;linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10,rebate1];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm20,rebate2];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11,rebate1];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm21,rebate2];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12,rebate1];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check _rm22,rebate2];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (pass:udx q (ubQ.ub2.free78 f).card ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 have same:ubQ.ub2.free78 f=(UgZCore.excTwo f).filter (JetTail78.discounted f):=by
  ext i
  simp only[ubQ.ub2.free78,UgZCore.excTwo,uc1.exceptions,Finset.mem_filter,JetTail78.discounted]
 rw[same] at pass
 exact JetTail78.apply78 _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.JetPrice78
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
private theorem uB70(t a b v e τ:ℤ)
  (an:0<=a)(bn:0<=b)(vn:0<=v)(d:τ<=t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)<=310134277103+1098115*v+54409*τ)
  (up:2097163+11*v<=7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)<=331572000000+1010960*v /\
    932403*t+1200595*(a+b)+47809*(e+v)<=301323000000+1104227*v /\
    945591*t+1241726*(a+b)+71386*(e+v)<=310134277103+1098115*v)):
  331572000000<=1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e \/
  301323000000<=1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! bad
 apply tg
 refine⟨?_,?_,?_⟩<;>linarith only[an,bn,vn,d,cash,bad.1,bad.2]
theorem uJet78(hq:q=1\/q=2)(window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=535572)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324074000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (many:¬(945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(exceptionalCount f+count f.k 3)+23969*(ubQ.ub2.free78 f).card<=310239000000+1101475*count f.k 3)):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:310239000000<=1000000*((f.WF:ℤ)-5242874)+1244463*((count f.k 0:ℤ)+count f.k 1)-
   1029985*count f.k 3-54119*den.natDegree+71490*exceptionalCount f+
   23969*(ubQ.ub2.free78 f).card:=by omega
 have pass:=JetPrice78.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (ubQ.ub2.free78 f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice78.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
theorem uB72(hq:q=1\/q=2)(window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=535572)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324074000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=331572000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=301323000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=310134277103+1098115*count f.k 3))):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain⟨den,_,red,_⟩:=uAmW f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=310134277103+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact uBPl hq window plane tight42 native gap cap up den red cash
 have row:=uB70 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=Slope77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Slope77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 ·have pass:=JetPrice77.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   JetPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47
section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
section
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
open ubQ.ub2 ucP ubY.ubh ucn
theorem uDhk{u₀ u₁:I->K}{q:ℕ}{f:ucZ.Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (tags47 d.D).card<=exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D⊆uc1.exceptions f∪uc1.forced f:=by
  intro i hi
  obtain⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact(d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
def uAYD{D:ubN}(s:ubh D):Prop:=
 ∃f:Twin s,¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=320179000+1197*D.n3/\D.gj 1≠0 /\
 1000*cost D+1278*(2*D.n0+D.n1)<=318991000+1210*D.n3
theorem uCiC(hq:q=1\/q=2)(window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=535572)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324074000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:NativeAt f z (P z) (Az z))(low:LowRepresentative d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:ubh d.D)(ab:uAYD s):
  FamilyPayment u₀ u₁ q S P Az (uhT q)\/ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=uDhk d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:uAZU d.D
 ·by_cases flat:t.C0.derivative=0
  ·exact Or.inr ⟨t,flat,ng,up,sh,mid,sm⟩
  left
  have pay78:=t.pressure79 (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at pay78
  norm_num[wY] at pay78
  have pay80:=t.pressure80 (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at pay80 short41b
  norm_num[wY] at pay80 short41b
  have pass:=Slope78.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) den.natDegree (Int.natCast_nonneg _)
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega)
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
    Slope78.ugZ hq f window cap upper (by omega) den red S P Az native gap (by omega) pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT escapeReserve denominatorReserve
  omega
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=535572:=by clear*-plane wl;omega
 have cb:(exceptionalCount f:ℤ)+3*(count f.k 3:ℤ)<=296264:=by clear*-ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=324074000+1145*(count f.k 3:ℤ):=by clear*-tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=432678:=by clear*-upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear*-w;omega
 have cf:(three f).card<=98755:=by clear*-cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)<=uhT q:=by
  unfold uhT escapeReserve denominatorReserve
  clear*-hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ)<296909000000
 case neg=>
  have row:296909000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=le_of_not_gt small0
  have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   u51.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ)<303030415110
 case neg=>
  have row:303030415110<=1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(exceptionalCount f:ℤ):=le_of_not_gt small1
  have pass:=uAY0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAY0.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ)<303074550872
 case neg=>
  have row:303074550872<=1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(exceptionalCount f:ℤ):=le_of_not_gt hotRow75
  have pass:=HotPrice75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   HotPrice75.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases cold80:(0<(-1432385774)+2183*((f.WF:ℤ)-5242874)+4940*(count f.k 3:ℤ)+1292*(exceptionalCount f:ℤ)\/0<(-382773088)+1292*(exceptionalCount f:ℤ)\/0<=3069217877999-10000000*((f.WF:ℤ)-5242874)-24870083*(count f.k 0:ℤ)-12433986*(count f.k 1:ℤ)+10724534*(count f.k 3:ℤ)-609762*(exceptionalCount f:ℤ)+575879*(den.natDegree:ℤ))
 case neg=>
  have pass:=Swift78x86407.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce cold80
  have few80:(three f).card<=98754:=by clear*-cb threeCount;omega
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Swift78x86407.ugZ hq f window cap upper few80 den red S P Az native gap cold80 pass
  have cg80:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg80⟩
 rcases cold80 with first80|second80|cold80
 ·exfalso;linarith only[first80,cb,cd,Int.natCast_nonneg (exceptionalCount f)]
 ·exfalso;linarith only[second80,cb,Int.natCast_nonneg (count f.k 3)]
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ)<296230208371
 case neg=>
  have row:296230208371<=1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(exceptionalCount f:ℤ):=le_of_not_gt direct76
  have pass:=Direct76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Direct76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ)<447994503029
 case neg=>
  have row:447994503029<=1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(exceptionalCount f:ℤ):=le_of_not_gt tagRow76
  have pass:=Tag76.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   Tag76.ugZ hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1155158*(count f.k 1:ℤ)-
   1107443*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<288494*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=318991000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear*-sh wl;omega
  have pass:=uAQ0.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   uAQ0.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<288880*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=318991000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at sh
   norm_num[wY] at sh
   clear*-sh wl;omega
  have pass:=MuAb75.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
   MuAb75.ugZ hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg72⟩
 have small2:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ)<299859947934):=by
  intro fin
  apply sm
  have hit:(↑(tags47 d.D).card:ℤ)<=(↑(exceptionalCount f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact⟨by linarith only[hit,small0],by linarith only[hit,small1],by linarith only[hit,fin],uzP,uz75,by linarith only[hit,hotRow75],by linarith only[hit,tagRow76],by linarith only[hit,direct76],by linarith only[hit,cold80]⟩
 have row:299859947934<=1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(exceptionalCount f:ℤ):=le_of_not_gt small2
 have pass:=uAY1.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAY1.ugZ hq f window cap upper cf den red S P Az native gap pass
 refine⟨E',n,parts,bill,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65

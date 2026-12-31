import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
private theorem uwF:affineMoments 1048575 2770 13965 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulX:affineMoments 1048575 2770 13965 13965 = ![34853583,266593406926,0,279543135176049610,2631873781968746009170,0,0,0]:=by
 apply udB 1048575 2770 13965 2771 5597 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulY:affineMoments 1048575 2770 13965 13966 = ![34856353,266632089976,0,279583697251368295,2632440231350571445195,0,0,0]:=by
 rw[show (13966:ℕ)=13965+1 by decide,momentsNext,ulX]
 decide+kernel
theorem ufc:affineMoments 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130]:=by
 apply udB 1048575 2770 13965 13966 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uvX:affineMoments 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem ulS:affineMoments 1048575 2769 13961 13962 = ![34834079,266383725390,0,279323268401945389,2629230829057082255785,0,0,0]:=by
 apply udB 1048575 2769 13961 2770 5596 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem ulT:affineMoments 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 apply udB 1048575 2769 13961 13962 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 rw[show (16731:ℕ)=16730+1 by decide,momentsNext,ulT]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,742,10976708661,156,167,427759,7629845729,(if q=1 then 18604457238 else 33395091220),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 4667 25045 26755803269 238220000 q (777924519*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uqL:rankKerD 4676 2770=46186476111/\localMoment 4676 2770=191307663202020:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqK:rankKerD 4676 2769=46173723914/\localMoment 4676 2769=191235951347460:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqM:rankKerD 4677 2770=46208553533/\localMoment 4677 2770=191428846781587:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqJ:rankKerD 4675 2769=46151658615/\localMoment 4675 2769=191114863310695:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqQ:rankKerD 5951 2770=78835450836/\localMoment 5951 2770=391731396932745:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqP:rankKerD 5949 2769=78754430180/\localMoment 5949 2769=391195144667105:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqO:rankKerD 5393 2770=63438284811/\localMoment 5393 2770=292178418698223:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uqN:rankKerD 5390 2769=63342204845/\localMoment 5390 2769=291587257995500:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uAQh
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
def ugzCfg:UgZCore.Cfg :=
 ⟨4667,2770,1295,797,0,13965,25045,26755803269,238220000,777808179,777924519,5936200000000000000,true,173538677795,3,
  ⟨true,742,10976708661,156,167,427759,7629845729,18604457238,0,0⟩,⟨true,742,10976708661,156,167,427759,7629845729,33395091220,0,0⟩,
  38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,
  38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,
  45988028658,190219341530517,45975335627,190148022513423,45953320179,190027400184700,45988028658,190219341530517,45931310270,189906829545925,79156319758,393893974655732,79075076660,393355490351140,65301626845,303772132532660,65203792824,303163981405545⟩
abbrev affineWeight:=ugzCfg.affineWeight
abbrev rawMargin:=ugzCfg.rawMargin
abbrev udx:=ugzCfg.udx
private theorem _cert:UgZCore.Cert ugzCfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
theorem ugzAw:ugzCfg.checkAW 17547902625 2770 17542659750 2769 19213284013 (-2590) (-996) (-2590)=true:=by decide+kernel
theorem ugzRm10:ugzCfg.checkRM 1 5 0 (-8641332407530999982996) 30075775612994475 68486126584127754 34238776967410400 (-32909680590045628) 43806275800 (-2983965071896820)=true:=by decide+kernel
theorem ugzRm11:ugzCfg.checkRM 1 42 0 (-8642070886882369759206) 30075774182287392 68486491265823826 34239143278249624 (-32908458267091832) 411745848290 (-2984096066825580)=true:=by decide+kernel
theorem ugzRm12:ugzCfg.checkRM 1 42 37 (-8642582076143896459461) 30075643187358632 68486858912827326 34239510925253124 (-32908316886236432) 779392851790 (-2983833935019410)=true:=by decide+kernel
theorem ugzRm20:ugzCfg.checkRM 2 10 0 (-17282664803952558852452) 60151551187321191 136972253080204794 68477553890800982 (-65819361137780126) 87612551600 (-5967930139957190)=true:=by decide+kernel
theorem ugzRm21:ugzCfg.checkRM 2 84 0 (-17284141762655298404872) 60151548325907025 136972982443596938 68478286512479430 (-65816916491872534) 823491696580 (-5968192129814710)=true:=by decide+kernel
theorem ugzRm22:ugzCfg.checkRM 2 84 74 (-17285164141178351805382) 60151286336049505 136973717737603938 68479021806486430 (-65816633730161734) 1558785703580 (-5967667866202370)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (row:287426256306<=1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check ugzAw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply UgZCore.aw2_of_check ugzAw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check ugzRm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [UgZCore.rawMargin_of_check ugzRm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
namespace F78
def ugzCfg:UgZCore.Cfg :=
 ⟨4676,2770,1288,1012,1,13965,25045,26824844511,238812528,775882707,775999047,5936200000000000000,true,172336099516,3,
  ⟨true,744,10729868493,160,167,427759,7648784326,18376555667,0,0⟩,⟨true,744,10729868493,160,167,427759,7648784326,32929818911,0,0⟩,
  38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,
  38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,
  46186476111,191307663202020,46173723914,191235951347460,46151658615,191114863310695,46208553533,191428846781587,46151658615,191114863310695,79214731595,394288029094660,79133448027,393749138366908,71363414381,342368796500788,71259980360,341705214867465⟩
abbrev udx:=ugzCfg.udx
private theorem _cert:UgZCore.Cert ugzCfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
theorem ugzAw:ugzCfg.checkAW 17547902625 2770 17542659750 2769 19210500903 (-2576) (-552) (-2574)=true:=by decide+kernel
theorem ugzRm10:ugzCfg.checkRM 1 5 0 (-8620521124465490032562) 30001321925737227 68471299336335594 34231373851162730 (-32916152563568740) 2898123912562 (-2976578094842420)=true:=by decide+kernel
theorem ugzRm11:ugzCfg.checkRM 1 42 0 (-8621248180098911845318) 30001320495030144 68471662021266948 34231738168926210 (-32914750510478398) 3261871306464 (-2976709089771180)=true:=by decide+kernel
theorem ugzRm12:ugzCfg.checkRM 1 42 37 (-8621758974301731244073) 30001189500101384 68472027680989348 34232103828648610 (-32914672154823598) 3627247131564 (-2976446957965010)=true:=by decide+kernel
theorem ugzRm20:ugzCfg.checkRM 2 10 0 (-17241042237820793102504) 60002643812806695 136942598584421070 68462747658205940 (-65832305084713006) 5796247821444 (-5953156185848390)=true:=by decide+kernel
theorem ugzRm21:ugzCfg.checkRM 2 84 0 (-17242496349087636728016) 60002640951392529 136943323954283778 68463476293732900 (-65829500978532322) 6523742609248 (-5953418175705910)=true:=by decide+kernel
theorem ugzRm22:ugzCfg.checkRM 2 84 74 (-17243517937493275525526) 60002378961535009 136944055273728578 68464207613177700 (-65829344267222722) 7254494259448 (-5952893912093570)=true:=by decide+kernel
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end F78

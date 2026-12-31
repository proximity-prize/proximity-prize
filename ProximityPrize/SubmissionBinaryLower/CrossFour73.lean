import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
/-! An independent interpolation plan for the logarithmic branch with a fourth-power numerator.
At each regular site we keep the exact mixed-height width for every ordinate. -/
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 13965 13965 = ![34853583,266593406926,0,279543135176049610,2631873781968746009170,0,0,0]:=by
 apply udB 1048575 2770 13965 2771 5597 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2770 13965 13966 = ![34856353,266632089976,0,279583697251368295,2632440231350571445195,0,0,0]:=by
 rw[show (13966:ℕ)=13965+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130]:=by
 apply udB 1048575 2770 13965 13966 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uvX:affineMoments 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 13961 13962 = ![34834079,266383725390,0,279323268401945389,2629230829057082255785,0,0,0]:=by
 apply udB 1048575 2769 13961 2770 5596 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 apply udB 1048575 2769 13961 13962 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 rw[show (16731:ℕ)=16730+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,713,10970363432,156,173,427832,7324351961,(if q=1 then 18292618241 else 32924160080),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4676 25045 26740487241 228700965 q (669397898*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4676 2770=46186476111∧localMoment 4676 2770=191307663202020:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqK:rankKerD 4676 2769=46173723914∧localMoment 4676 2769=191235951347460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqM:rankKerD 4677 2770=46208553533∧localMoment 4677 2770=191428846781587:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqJ:rankKerD 4675 2769=46151658615∧localMoment 4675 2769=191114863310695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqQ:rankKerD 5951 2770=78835450836∧localMoment 5951 2770=391731396932745:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqP:rankKerD 5949 2769=78754430180∧localMoment 5949 2769=391195144667105:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqO:rankKerD 5393 2770=63438284811∧localMoment 5393 2770=292178418698223:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uqN:rankKerD 5390 2769=63342204845∧localMoment 5390 2769=291587257995500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
def ugzCfg : UgZCore.Cfg :=
  ⟨4667,2770,1292,797,0,13965,25045,26749136405,235449999,787083483,787199823,5936200000000000000,true,173211732582,3,⟨true,734,10766857506,159,169,427836,7539956815,18304717169,0,0⟩,⟨true,734,10766857506,159,169,427836,7539956815,32840555526,0,0⟩,38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,45988028658,190219341530517,45975335627,190148022513423,45953320179,190027400184700,45988028658,190219341530517,45931310270,189906829545925,79068743560,393303388501265,78987561152,392765513486393,65301626845,303772132532660,65203792824,303163981405545⟩
abbrev affineWeight := ugzCfg.affineWeight
abbrev rawMargin := ugzCfg.rawMargin
abbrev udx := ugzCfg.udx
private theorem _cert : UgZCore.Cert ugzCfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
theorem ugzAw : ugzCfg.checkAW 17547902625 2770 17542659750 2769 19201438487 (-2584) (-990) (-2584) = true := by decide +kernel
theorem ugzRm10 : ugzCfg.checkRM 1 5 0 (-8729840621115592866786) 30434430832718211 69302823643886130 34647074081376392 (-33302129263387828) 43726267120 (-3019549311927620) = true := by decide +kernel
theorem ugzRm11 : ugzCfg.checkRM 1 42 0 (-8730576258235596509350) 30434429402011128 69303187473355948 34647439539989362 (-33300907792660286) 410813613356 (-3019680306856380) = true := by decide +kernel
theorem ugzRm12 : ugzCfg.checkRM 1 42 37 (-8731085766040698969705) 30434298407082368 69303554268667548 34647806335300962 (-33300767263496786) 777608924956 (-3019418175050210) = true := by decide +kernel
theorem ugzRm20 : ugzCfg.checkRM 2 10 0 (-17459681231140211715016) 60868861626768663 138605647199721546 69294148118732966 (-66604258484464526) 87452534240 (-6039098620018790) = true := by decide +kernel
theorem ugzRm21 : ugzCfg.checkRM 2 84 0 (-17461152505380219000144) 60868858765354497 138606374858661182 69294879035958906 (-66601815543009442) 821627226712 (-6039360609876310) = true := by decide +kernel
theorem ugzRm22 : ugzCfg.checkRM 2 84 74 (-17462171520990423920854) 60868596775496977 138607108449284382 69295612626582106 (-66601534484682442) 1555217849912 (-6038836346263970) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:286947758296≤1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check ugzAw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check ugzAw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check ugzRm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check ugzRm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

namespace F78
def ugzCfg : UgZCore.Cfg :=
  ⟨4676,2770,1285,1012,1,13965,25045,26817688869,236035687,785134940,785251280,5936200000000000000,true,172009397105,3,⟨true,736,11073070801,155,168,427837,7558655761,18629629410,0,0⟩,⟨true,736,11073070801,155,168,427837,7558655761,33481030665,0,0⟩,38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,46186476111,191307663202020,46173723914,191235951347460,46151658615,191114863310695,46208553533,191428846781587,46151658615,191114863310695,79127122151,393697046548135,79045899285,393158765386115,71363414381,342368796500788,71259980360,341705214867465⟩
abbrev udx := ugzCfg.udx
private theorem _cert : UgZCore.Cert ugzCfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
theorem ugzAw : ugzCfg.checkAW 17547902625 2770 17542659750 2769 19198656799 (-2570) (-546) (-2568) = true := by decide +kernel
theorem ugzRm10 : ugzCfg.checkRM 1 5 0 (-8708787956460743341078) 30359085041593074 69287809910406888 34639577850108690 (-33308673761861382) 2932092187802 (-3012073824135270) = true := by decide +kernel
theorem ugzRm11 : ugzCfg.checkRM 1 42 0 (-8709512167829264683650) 30359083610885991 69288171743112432 34639941315646360 (-33307272560996850) 3294987355894 (-3012204819064030) = true := by decide +kernel
theorem ugzRm12 : ugzCfg.checkRM 1 42 37 (-8710021280777510822805) 30358952615957231 69288536551142932 34640306123676860 (-33307195057033950) 3659511489094 (-3011942687257860) = true := by decide +kernel
theorem ugzRm20 : ugzCfg.checkRM 2 10 0 (-17417575901829802427088) 60718170044518389 138575619732563658 69279155656097860 (-66617347481298290) 5864184371924 (-6024147644434090) = true := by decide +kernel
theorem ugzRm21 : ugzCfg.checkRM 2 84 0 (-17419024324566845112232) 60718167183104223 138576343397974746 69279882587173200 (-66614545079569226) 6589974708108 (-6024409634291610) = true := by decide +kernel
theorem ugzRm22 : ugzCfg.checkRM 2 84 74 (-17420042550463337390542) 60717905193246703 138577073014035746 69280612203234200 (-66614390071643426) 7319022974508 (-6023885370679270) = true := by decide +kernel
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end F78

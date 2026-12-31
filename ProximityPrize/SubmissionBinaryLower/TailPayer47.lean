import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u51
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
private theorem uAPf:affineMoments 1048575 2276 15267 2277 = ![2593503,3935208552,0,4126359339809124,7044726982889126949,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPd:affineMoments 1048575 2276 15267 15267 = ![32165238,263323685352,0,276114597755126004,2828816565541249153059,0,0,0]:=by
 apply udB 1048575 2276 15267 2277 6495 0 2276 0 2277 0 0 (by decide) _ _ uAPf
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAPe:affineMoments 1048575 2276 15267 15268 = ![32167514,263358433044,0,276151033313675954,2829372827213631239709,0,0,0]:=by
 rw[show (15268:ℕ)=15267+1 by decide,momentsNext,uAPd]
 decide +kernel
theorem ufc:affineMoments 1048575 2276 15267 17544 = ![34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950]:=by
 apply udB 1048575 2276 15267 15268 1138 1 2276 2 2274 2 (-2) (by decide) _ _ uAPe
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEG:affineMoments 1048575 2275 15263 2276 = ![2591226,3930026100,0,4120925152794450,7032358773243728925,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEE:affineMoments 1048575 2275 15263 15264 = ![32145420,263105533630,0,275885849350555450,2825909054209055467375,0,0,0]:=by
 apply udB 1048575 2275 15263 2276 6494 0 2275 0 2276 0 0 (by decide) _ _ uAEG
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEF:affineMoments 1048575 2275 15263 17538 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 apply udB 1048575 2275 15263 15264 1137 1 2274 2 2274 2 (-2) (by decide) _ _ uAEE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2275 15263 17539 = ![34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850]:=by
 rw[show (17539:ℕ)=17538+1 by decide,momentsNext,uAEF]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1352,10983557659,152,100,427905,13889314475,(if q=1 then 24870774982 else 42797991057),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5187 24371 26085981253 438706428 q (349573908*q)
   (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem u0W:rankKerD 5187 2276=49785293922∧localMoment 5187 2276=212930144684803:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0V:rankKerD 5187 2275=49767600428∧localMoment 5187 2275=212835133075747:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0U:rankKerD 5186 2275=49746583341∧localMoment 5186 2275=212712709578915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Y:rankKerD 5626 2276=59455078877∧localMoment 5626 2276=271387825542651:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0X:rankKerD 5624 2275=59387611800∧localMoment 5624 2275=270979136534625:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0a:rankKerD 6160 2276=72400242530∧localMoment 6160 2276=355879899684925:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0Z:rankKerD 6158 2275=72322836111∧localMoment 6158 2275=355376819412543:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0c:rankKerD 6530 2276=82131181665∧localMoment 6530 2276=423720832574675:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem u0b:rankKerD 6527 2275=82019433978∧localMoment 6527 2275=422951308692627:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5183,2276,982,1335,435,15267,24371,26093270635,448234279,418421154,418516746,5939999900000000000,true,129262338729,2,⟨true,1381,11133136842,150,98,427907,14190555439,25321595129,0,0⟩,⟨true,1381,11133136842,150,98,427907,14190555439,43549010884,0,0⟩,34757602,304867614634,1966308094,319676519469382966,3527701117978230858544,33824693625420666631,32257775535048,2238149863950,34733232,304567026192,1963718006,319361329988906400,3523246187805393987600,33770872613187970375,32206447763428,2234219837850,49701220500,212440518795987,49683559386,212345722269843,49662560503,212223487530287,59271014745,270236555487907,59203692236,269829190805785,72527587095,356744445569175,72450084916,356240424701603,81805803795,421395351940207,81694349220,420628986828195⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18395151225 2276 18389908350 2275 19425034807 (-1964) 706 (-1094) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4303051906893557247954) 14532814309630608 35141237472415884 17568728394744096 (-16122629075514070) 480247027078000 (-1083706103330050) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4303303555102409986402) 14532813024501024 35141422806521888 17568915282767442 (-16121381243866502) 479175255247194 (-1083778760896272) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4303554676375555235584) 14532740366934802 35141611023036672 17569103499282226 (-16121448902145238) 479280096829258 (-1083633349930572) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8606103803503950716462) 29065628584527984 70282474860845338 35137456747499528 (-32245258112495548) 960494053007600 (-2167412204070012) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8606607099921656193358) 29065626014268816 70282845529057346 35137830523546220 (-32242762449200412) 958350509345988 (-2167557519202456) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8607109342467946691722) 29065480699136372 70283221962086914 35138206956575788 (-32242897765757884) 958560192510116 (-2167266697271056) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:296332*1000000≤1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):= UgZAFuCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.u51

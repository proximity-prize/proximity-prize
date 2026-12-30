import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC0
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
private theorem u8s:affineMoments 1048575 2800 18735 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDb6:affineMoments 1048575 2800 18735 18735 = ![48547368,487805129856,0,511500197914887600,6430989556672205652300,0,0,0]:=by
 apply udB 1048575 2800 18735 2801 7967 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDb7:affineMoments 1048575 2800 18735 18736 = ![48550168,487857587856,0,511555204058319000,6432020096769392931300,0,0,0]:=by
 rw[show (18736:ℕ)=18735+1 by decide,momentsNext,uDb6]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 18735 21536 = ![52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200]:=by
 apply udB 1048575 2800 18735 18736 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDb7
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 18731 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBek:affineMoments 1048575 2799 18731 18732 = ![48523034,487476227210,0,511155318879221184,6425608524766471526010,0,0,0]:=by
 apply udB 1048575 2799 18731 2800 7966 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeu:affineMoments 1048575 2799 18731 21530 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 apply udB 1048575 2799 18731 18732 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBek
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 18731 21531 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 rw[show (21531:ℕ)=21530+1 by decide,momentsNext,uBeu]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1753,10885661366,189,87,427998,18010016761,(if q=1 then 28893580975 else 48783263460),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6400 29935 32146846099 545392413 q (281055926*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6b:rankKerD 6400 2800=93288109400∧localMoment 6400 2800=492007170018100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6Y:rankKerD 6399 2799=93229229400∧localMoment 6399 2799=491599431563100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6a:rankKerD 6400 2799=93261144400∧localMoment 6400 2799=491828734688100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6400,2800,1189,1568,496,18735,29935,32147939887,523764405,343001913,343119513,5936200000000000000,true,234454873345,2,⟨true,1683,11430317261,180,88,427997,17296509726,28724729835,0,0⟩,⟨true,1683,11430317261,180,88,427997,17296509726,48802314700,0,0⟩,52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200,52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800,93288109400,492007170018100,93261144400,491828734688100,93229229400,491599431563100,109813266256,614846532897380,109711716135,614091861269670,135209389855,818603671177460,135091981122,817663849986228,150236277096,947069442059988,150069106005,945662475890580⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA6b, uA6a, uA6Y, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 22581062625 2800 22575819750 2799 23888275455 (-2378) 758 (-1386) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5318076405931955373190) 17986535864400096 43782915942661422 21889562697441422 (-20199082928105760) 559953765478048 (-1344490401053800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5318501230227676715840) 17986533924111438 43783256456746926 21889905573236926 (-20196861457947538) 558176229922474 (-1344625699183200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5318974645081174572040) 17986398625982038 43783601361866926 21890250478356926 (-20196971398267538) 558377255362474 (-1344354957884400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-10636152796361362989542) 35973071676359958 87565831757674042 43779125331064042 (-40398165797321164) 1119907529322272 (-2688980798187600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-10637002444952805674842) 35973067795782642 87566512785845050 43779811082655050 (-40393722857004720) 1116352458211124 (-2689251394446400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-10637949274659801387242) 35972797199523842 87567202596085050 43780500892895050 (-40393942737644720) 1116754509091124 (-2688709911848800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (row:295738*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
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
end
end ProximityPrize.SubmissionBinaryLower.uAC0

import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftC80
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
private theorem ufc0:affineMoments 1048575 5810 28025 5811 = ![16886766,65408073640,0,68585238113026180,298877321387039835895,0,0,0]:=uel' (by decide+kernel)
private theorem ufc1:affineMoments 1048575 5810 28025 28025 = ![145961213,2249025036316,0,2358271019822010180,44600237528312100017560,0,0,0]:=udB_m ufc0 (by decide+kernel)
private theorem ufc2:affineMoments 1048575 5810 28025 28026 = ![145967023,2249187861566,0,2358441754291653785,44605022361823862047685,0,0,0]:=udB_s ufc1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 5810 28025 33836 = ![162845073,2754890807706,32695594890,2888709155666089650,60526172132534721610755,1060405847192294446445,1011282921735940,94988874943690]:=udB_t ufc2 (by decide+kernel)
private theorem ufa0:affineMoments 1048575 5809 28021 5810 = ![16880955,65374311730,0,68549836235128885,298671636476456551945,0,0,0]:=uel' (by decide+kernel)
private theorem ufa1:affineMoments 1048575 5809 28021 28022 = ![145921569,2248160823400,0,2357364827943293149,44578261896819631671385,0,0,0]:=udB_m ufa0 (by decide+kernel)
private theorem ufa2:affineMoments 1048575 5809 28021 33830 = ![162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960]:=udB_t ufa1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 5809 28021 33831 = ![162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960]:=udB_s ufa2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9408,5810,0,1790,0,28025,51265,55018124315,499660000,375068764,375312784,5939900000000000000,false,0,2,⟨true,1539,14255675152,247,102,427824,15820002658,30073580658,0,0⟩,⟨true,1539,14255675152,247,102,427824,15820002658,52238313501,0,0⟩,162845073,2754890807706,32695594890,2888709155666089650,60526172132534721610755,1060405847192294446445,1011282921735940,94988874943690,162793809,2753616577280,32678716840,2887373029727452709,60489325968409612914565,1059704249396046212420,1010613825205600,94923500631960,388215847481,3273247730220748,388165112944,3272659867655612,388072676537,3271631557010803,388215847481,3273247730220748,387980251749,3270603464965860,388215847481,3273247730220748,387980251749,3270603464965860,572328120596,5486958546649228,571911231035,5481619913961175⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-17468968282546544175324) 61056118460729560 138667205556156896 69329245072755874 (-67158863296096080) 0 (-6329923666162110)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-17468702683440002263490) 61056112437358627 138667191876428466 69329238233321562 (-67150910520623104) 0 (-6331132778685190)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-17466432211669237399005) 61054903324835547 138667191876428466 69329238233321562 (-67153146187126104) 0 (-6328713929151180)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-34937936518522684495860) 122112236758665311 277334410742591402 138658489960662172 (-134317726413129622) 0 (-12659847315446170)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-34937405320309600672192) 122112224711923445 277334383383134542 138658476281793548 (-134301820862183670) 0 (-12662265540492330)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-34932864376768070943222) 122109806486877285 277334383383134542 138658476281793548 (-134306292195189670) 0 (-12657427841424310)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uARE80c t n₀ n₁ n₃ E tau):
  udx q t n₀ n₁ n₃ E tau:=by
 unfold uARE80c at row
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz]
   . rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz]
   . rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz]
   . rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz]
theorem pay{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98754)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (row:uARE80c ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 55018124315 499660000 5939900000000000000 ⟨true,1539,14255675152,247,102,427824,15820002658,(if q=1 then 30073580658 else 52238313501),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9408:ℤ)*1476501+1790*(count f.k 3:ℤ)+0*(exceptionalCount f:ℤ))-1+5810*((f.WF:ℤ)-1048574)<=(55018124315:ℤ)
   change count f.k 3<=98754 at n3
   omega
 . right;change 2*(0:ℤ)*(exceptionalCount f:ℤ)+5810*86000<=(499660000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftC80

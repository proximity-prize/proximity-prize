import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftB80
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
private theorem ufc0:affineMoments 1048575 5104 26817 5105 = ![13033065,44347175840,0,46501317732840080,178018669610745036260,0,0,0]:=uel' (by decide+kernel)
private theorem ufc1:affineMoments 1048575 5104 26817 26817 = ![123861969,1813231903560,0,1901309338294180584,34346999302892881868340,0,0,0]:=udB_m ufc0 (by decide+kernel)
private theorem ufc2:affineMoments 1048575 5104 26817 26818 = ![123867073,1813368777528,0,1901452860902153328,34350848148670886944188,0,0,0]:=udB_s ufc1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 5104 26817 31922 = ![136892481,2184838216528,22167072664,2290966383580455856,45479086295377406225048,682654009042480387484,651030297208368,56575909577880]:=udB_t ufc2 (by decide+kernel)
private theorem ufa0:affineMoments 1048575 5103 26813 5104 = ![13027960,44321119920,0,46473996159554040,177879220300693088100,0,0,0]:=uel' (by decide+kernel)
private theorem ufa1:affineMoments 1048575 5103 26813 26814 = ![123824945,1812474810470,0,1900515469557209595,34328761684871518604910,0,0,0]:=udB_m ufa0 (by decide+kernel)
private theorem ufa2:affineMoments 1048575 5103 26813 31916 = ![136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960]:=udB_t ufa1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 5103 26813 31917 = ![136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960]:=udB_s ufa2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9048,5104,0,1777,0,26817,47233,50685829523,438944000,426973648,427188016,5939900000000000000,false,0,2,⟨true,1351,13516214546,240,111,427815,13899841788,27413959182,0,0⟩,⟨true,1351,13516214546,240,111,427815,13899841788,47879142721,0,0⟩,136892481,2184838216528,22167072664,2290966383580455856,45479086295377406225048,682654009042480387484,651030297208368,56575909577880,136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960,322216312164,2549075302589292,322167594948,2548559291331500,322088264868,2547723761296652,322216312164,2549075302589292,322008944995,2546888415947262,322216312164,2549075302589292,322008944995,2546888415947262,479336649485,4345045128980380,478969312843,4340590040037902⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-16867639238091876999048) 58427130887348478 135475355354908988 67733319742155644 (-64931119577260236) 0 (-5561134514034792)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-16867076927511733963828) 58427125824074265 135475343614812466 67733313872485042 (-64924739767927986) 0 (-5561954213783264)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-16865541769122484423036) 58426306124325793 135475343614812466 67733313872485042 (-64926452583029170) 0 (-5560314332346224)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-33735278436682521919500) 116854261637851707 270950710392518070 135466639325671542 (-129862239002444054) 0 (-11122269015044176)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-33734153815522235849060) 116854251511303281 270950686912325026 135466627586330338 (-129849479383779554) 0 (-11123908414541120)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-33731083498743736767476) 116852612111806337 270950686912325026 135466627586330338 (-129852905013981922) 0 (-11120628651667040)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uARE80b t n₀ n₁ n₃ E tau):
  udx q t n₀ n₁ n₃ E tau:=by
 unfold uARE80b at row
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
  (row:uARE80b ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 50685829523 438944000 5939900000000000000 ⟨true,1351,13516214546,240,111,427815,13899841788,(if q=1 then 27413959182 else 47879142721),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9048:ℤ)*1476501+1777*(count f.k 3:ℤ)+0*(exceptionalCount f:ℤ))-1+5104*((f.WF:ℤ)-1048574)<=(50685829523:ℤ)
   change count f.k 3<=98754 at n3
   omega
 . right;change 2*(0:ℤ)*(exceptionalCount f:ℤ)+5104*86000<=(438944000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftB80

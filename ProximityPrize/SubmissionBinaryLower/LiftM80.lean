import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftM80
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
private theorem ufc0:affineMoments 1048575 5538 27543 5539 = ![15343030,56646466760,0,59398040559633620,246724610974578149075,0,0,0]:=uel' (by decide+kernel)
private theorem ufc1:affineMoments 1048575 5538 27543 27543 = ![137212184,2072423213998,0,2173090805869496582,40364288530907747887973,0,0,0]:=udB_m ufc0 (by decide+kernel)
private theorem ufc2:affineMoments 1048575 5538 27543 27544 = ![137217722,2072575747132,0,2173250748285148679,40368693824862053595644,0,0,0]:=udB_s ufc1 (by decide+kernel)
private theorem ufc:affineMoments 1048575 5538 27543 33082 = ![152552444,2523255558428,28315563250,2645822274799057332,54284732024234084778988,900000644599445153765,858308430207280,78412871612530]:=udB_t ufc2 (by decide+kernel)
private theorem ufa0:affineMoments 1048575 5537 27539 5538 = ![15337491,56615791778,0,59365875555720461,246546481182907074533,0,0,0]:=uel' (by decide+kernel)
private theorem ufa1:affineMoments 1048575 5537 27539 27540 = ![137173566,2071601723666,0,2172229411812462692,40343832315322352776508,0,0,0]:=udB_m ufa0 (by decide+kernel)
private theorem ufa2:affineMoments 1048575 5537 27539 33076 = ![152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752]:=udB_t ufa1 (by decide+kernel)
private theorem ufa:affineMoments 1048575 5537 27539 33077 = ![152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752]:=udB_s ufa2 (by decide+kernel)
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨9264,5538,0,1750,0,27543,49695,53326453691,476268000,393502033,393734629,5939900000000000000,false,0,2,⟨true,1467,14044808180,243,105,427821,15080216973,29122928001,0,0⟩,⟨true,1467,14044808180,243,105,427821,15080216973,50706897803,0,0⟩,152552444,2523255558428,28315563250,2645822274799057332,54284732024234084778988,900000644599445153765,858308430207280,78412871612530,152502750,2522052350370,28300228528,2644560621123481620,54250741187079090770340,899379698540587735640,857716249253344,78356255820752,361596151225,2974917889537320,361546292344,2974359510881032,361459025497,2973409122864679,361596151225,2974917889537320,361371769725,2972458940023776,361596151225,2974917889537320,361371769725,2972458940023776,531307214600,4972631011179320,530911647903,4967682518903923⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.passLift
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel)),(ubt.ubs' (by decide+kernel))⟩
private theorem _rm10:_cfg.checkRM 1 5 0 (-17223767809169162395480) 60007619500729380 137346208224073390 68668746282240970 (-66280289892131470) 0 (-6033793618013252)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-17223364690347786735970) 60007613858127630 137346195309399584 68668739825313842 (-66273086736991642) 0 (-6034840726468788)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-17221401265460102329265) 60006566749672094 137346195309399584 68668739825313842 (-66275072583490642) 0 (-6032745942173002)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-34447535574572380218430) 120015238848956010 274692416099101542 137337492389970396 (-132560579615821546) 0 (-12067587220691782)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-34446729336929628899410) 120015227563752510 274692390269753930 137337479476116140 (-132546173305541890) 0 (-12069681437602854)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-34442802487154260086000) 120013133346841438 274692390269753930 137337479476116140 (-132550144998539890) 0 (-12065491869011282)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uARE80m t n₀ n₁ n₃ E tau):
  udx q t n₀ n₁ n₃ E tau:=by
 unfold uARE80m at row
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
  (row:uARE80m ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=cross_pass q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine UgZAFuCore.ugZLift _cert rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 53326453691 476268000 5939900000000000000 ⟨true,1467,14044808180,243,105,427821,15080216973,(if q=1 then 29122928001 else 50706897803),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9264:ℤ)*1476501+1750*(count f.k 3:ℤ)+0*(exceptionalCount f:ℤ))-1+5538*((f.WF:ℤ)-1048574)<=(53326453691:ℤ)
   change count f.k 3<=98754 at n3
   omega
 . right;change 2*(0:ℤ)*(exceptionalCount f:ℤ)+5538*86000<=(476268000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftM80

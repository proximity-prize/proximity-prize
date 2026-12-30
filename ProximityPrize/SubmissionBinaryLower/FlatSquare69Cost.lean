import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uu8
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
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
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uDca:affineMoments 1048575 3288 20239 3289 = ![5410405,11859607760,0,12435682277138120,30669501415991888450,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAmB:affineMoments 1048575 3288 20239 20239 = ![61150480,667557984260,0,699984515792875220,9517996561705459415150,0,0,0]:=udB_m uDca (by decide +kernel)
private theorem uAmC:affineMoments 1048575 3288 20239 20240 = ![61153768,667624530092,0,700054294083260792,9519408804524573006858,0,0,0]:=udB_s uAmB (by decide +kernel)
theorem ufc:affineMoments 1048575 3288 20239 23528 = ![66559240,782952977400,5927099500,820984808870451720,12102926059632960757040,136004566330430558390,129704199457280,9745632676780]:=udB_t uAmC (by decide +kernel)
private theorem uBfM:affineMoments 1048575 3287 20235 3288 = ![5407116,11848793528,0,12424342749225836,30632217048216298658,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAax:affineMoments 1048575 3287 20235 20236 = ![61123666,667159000590,0,699566151563039580,9510876296621933304420,0,0,0]:=udB_m uBfM (by decide +kernel)
private theorem uAaz:affineMoments 1048575 3287 20235 23522 = ![66525850,782393887858,5921694028,820398561642096808,12091772703691644323990,135852589119988010990,129559262539832,9733783883252]:=udB_t uAax (by decide +kernel)
theorem ufa:affineMoments 1048575 3287 20235 23523 = ![66525850,782393887858,5921694028,820398561642096808,12091772703691644323990,135852589119988010990,129559262539832,9733783883252]:=udB_s uAaz (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1046,11383712965,203,130,427955,10756404082,(if q=1 then 22138019895 else 38898955195),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6991 33391 36107924214 273890400 q (552108961*q)
   (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7H:rankKerD 6991 3288=128868654080/\localMoment 6991 3288=753978281657102:=
 ubt.ubs' (by decide +kernel)
theorem uA7F:rankKerD 6990 3287=128796793591/\localMoment 6990 3287=753423247361660:=
 ubt.ubs' (by decide +kernel)
theorem uA7G:rankKerD 6991 3287=128837355588/\localMoment 6991 3287=753744553882238:=
 ubt.ubs' (by decide +kernel)
theorem uA7E:rankKerD 6989 3287=128756238169/\localMoment 6989 3287=753102032759582:=
 ubt.ubs' (by decide +kernel)
theorem uA75:rankKerD 8377 3288=191424157013/\localMoment 8377 3288=1293672422110262:=
 ubt.ubs' (by decide +kernel)
theorem uA74:rankKerD 8375 3287=191276770936/\localMoment 8375 3287=1292351996158190:=
 ubt.ubs' (by decide +kernel)
theorem uA73:rankKerD 8344 3288=189787912040/\localMoment 8344 3288=1278501500860690:=
 ubt.ubs' (by decide +kernel)
theorem uA72:rankKerD 8341 3287=189591958413/\localMoment 8341 3287=1276735445505038:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uu8

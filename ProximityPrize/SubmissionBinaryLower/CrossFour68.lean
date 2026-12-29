import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQf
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
private theorem uwF:affineMoments 1048575 2770 14285 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 14285 14285 = ![35740143,279115623726,0,292673617429445610,2817343212461247075570,0,0,0]:=udB_m uwF (by decide +kernel)
private theorem ulY:affineMoments 1048575 2770 14285 14286 = ![35742913,279155193176,0,292715108961644295,2817935918998705290795,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2770 14285 17056 = ![39579363,337503121356,3544239930,353897280668343000,3750160172759991095685,58236930931094803965,55539125283180,4909657883130]:=udB_t ulY (by decide +kernel)
private theorem uvX:affineMoments 1048575 2769 14281 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 14281 14282 = ![35720319,278898763630,0,292446223397675629,2814554569070163608425,0,0,0]:=udB_m uvX (by decide +kernel)
private theorem ulT:affineMoments 1048575 2769 14281 17050 = ![39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2769 14281 17051 = ![39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,823,10777641876,161,154,428011,8470523580,(if q=1 then 19246068304 else 34257975106),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4802 25365 27112645881 225766006 q (669396212*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 4802 2770=49011866658/\localMoment 4802 2770=206988566716212:=
 ubt.ubs' (by decide +kernel)
theorem uqK:rankKerD 4802 2769=48998269127/\localMoment 4802 2769=206911194732828:=
 ubt.ubs' (by decide +kernel)
theorem uqM:rankKerD 4803 2770=49034642246/\localMoment 4803 2770=207116368211293:=
 ubt.ubs' (by decide +kernel)
theorem uqJ:rankKerD 4801 2769=48975505914/\localMoment 4801 2769=206783492565085:=
 ubt.ubs' (by decide +kernel)
theorem uqQ:rankKerD 6067 2770=82252904158/\localMoment 6067 2770=414941248362317:=
 ubt.ubs' (by decide +kernel)
theorem uqP:rankKerD 6065 2769=82169525570/\localMoment 6065 2769=414381177303725:=
 ubt.ubs' (by decide +kernel)
theorem uqO:rankKerD 5519 2770=66764260380/\localMoment 5519 2770=312962786511705:=
 ubt.ubs' (by decide +kernel)
theorem uqN:rankKerD 5516 2769=66665060654/\localMoment 5516 2769=312341282975300:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQf
namespace ProximityPrize.SubmissionBinaryLower.uAQf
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
private def _cfg : UgZCore.Cfg :=
  ⟨4802,2770,1268,717,1,14285,25365,27119170389,228071987,693526681,693643021,5936200000000000000,true,174289353462,3,⟨true,823,10780247034,161,154,428011,8556855591,19335005473,0,0⟩,⟨true,823,10780247034,161,154,428011,8556855591,34392683451,0,0⟩,39579363,337503121356,3544239930,353897280668343000,3750160172759991095685,58236930931094803965,55539125283180,4909657883130,39553999,337187951190,3540403480,353566801166429349,3745574727055768787485,58157186870033303740,55463075337600,4902573239720,49011866658,206988566716212,48998269127,206911194732828,48975505914,206783492565085,49034642246,207116368211293,48975505914,206783492565085,82342275640,415553429988020,82258835714,414992734666372,66764260380,312962786511705,66665060654,312341282975300⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqJ, uqM, uqJ, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17883446625 2770 17878203750 2769 19500988431 (-2536) (-1102) (-2534) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7862005193402122648754) 27431416300580133 63139431721948742 31565896186817826 (-30369701742176048) 2689301689062 (-2660622091230720) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7862691100763760887662) 27431414837082170 63139788625261132 31566254774607978 (-30368553525357714) 3047319074116 (-2660753086159480) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7863195499261206123617) 27431283842153410 63140148607037532 31566614756384378 (-30368397097945414) 3407016953216 (-2660490954353310) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-15724010375468464081352) 54862832561606267 126278863352855710 63131792328120304 (-60739403440561456) 5378603374308 (-5321244178624990) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-15725382190191740559168) 54862829634610341 126279577159480490 63132509503700608 (-60737107006924788) 6094638144416 (-5321506168482510) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-15726390987186631031078) 54862567644752821 126280297123033290 63133229467253408 (-60736794152100188) 6814033902616 (-5320981904870170) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:287077*1000000<=1000000*t+2294668*n₀+1147192*n₁-1103801*n₃-96674*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass

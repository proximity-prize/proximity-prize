import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
private theorem uwF:affineMoments 1048575 2770 15407 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2770 15407 15407 = ![38848644,325262875602,0,341062467760825410,3536041838143176692085,0,0,0]:=udB_m uwF (by decide +kernel)
private theorem ulY:affineMoments 1048575 2770 15407 15408 = ![38851414,325305552992,0,341107218201209595,3536731308178175830380,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2770 15407 18178 = ![42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130]:=udB_t ulY (by decide +kernel)
private theorem uvX:affineMoments 1048575 2769 15403 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2769 15403 15404 = ![38827698,325020036718,0,340807833024535708,3532703584620274649728,0,0,0]:=udB_m uvX (by decide +kernel)
private theorem ulT:affineMoments 1048575 2769 15403 18172 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2769 15403 18173 = ![42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,823,10684803303,169,155,428010,8470547569,(if q=1 then 19153253720 else 34072336046),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5145 26487 28214638049 225766006 q (669390599*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uqL:rankKerD 5145 2770=57148889615/\localMoment 5145 2770=254020276213495:=
 ubt.ubs' (by decide +kernel)
theorem uqK:rankKerD 5145 2769=57132830030/\localMoment 5145 2769=253925927862885:=
 ubt.ubs' (by decide +kernel)
theorem uqM:rankKerD 5146 2770=57173565766/\localMoment 5146 2770=254166984509300:=
 ubt.ubs' (by decide +kernel)
theorem uqJ:rankKerD 5144 2769=57108166940/\localMoment 5144 2769=253779329518500:=
 ubt.ubs' (by decide +kernel)
theorem uqQ:rankKerD 6455 2770=94225473120/\localMoment 6455 2770=499246361777025:=
 ubt.ubs' (by decide +kernel)
theorem uqP:rankKerD 6453 2769=94134012104/\localMoment 6453 2769=498602046349577:=
 ubt.ubs' (by decide +kernel)
theorem uqO:rankKerD 6334 2770=90402253060/\localMoment 6334 2770=471830177217140:=
 ubt.ubs' (by decide +kernel)
theorem uqN:rankKerD 6331 2769=90282107019/\localMoment 6331 2769=470990847222415:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQi
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
  ⟨5145,2770,1313,1188,1,15407,26487,28221999817,228071987,693520917,693637257,5936200000000000000,true,199881612567,3,⟨true,823,10687582960,169,155,428010,8556879785,19242365593,0,0⟩,⟨true,823,10687582960,169,155,428010,8556879785,34207393698,0,0⟩,42687864,387957978072,3544239930,406802977744825800,4611312608751286424280,62406733284615723465,59515762484640,4909657883130,42661378,387610613238,3540403480,406438739722021428,4605938916117364500628,62322475635717305740,59435408042160,4902573239720,57148889615,254020276213495,57132830030,253925927862885,57108166940,253779329518500,57173565766,254166984509300,57108166940,253779329518500,94321294326,499939326195828,94229769644,499294331557540,90370994201,471607906016203,90250874675,470768866688380⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uqL, uqK, uqJ, uqM, uqJ, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19059947775 2770 19054704900 2769 20702775751 (-2626) (-250) (-2624) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8546154222006567937356) 29586170209784876 68409253492130870 34200809300417300 (-32281616645592126) 3298360940590 (-2660595673436020) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8546855976278579156730) 29586168631313890 68409622918929830 34201180552284920 (-32279947507034160) 3669042278570 (-2660726668364780) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8547363964113719563185) 29586037636385130 68409995676084730 34201553309439820 (-32279912019871660) 4041515536170 (-2660464536558610) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17092308431690864232230) 59172340376908374 136818506885620458 68401618551519498 (-64563233244636388) 6596721876492 (-5321191343035590) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17093711940234886670978) 59172337219966402 136819245739218378 68402361055254738 (-64559894967520456) 7338084552452 (-5321453332893110) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17094727915905167483888) 59172075230108882 136819991253528178 68403106569564538 (-64559823993195456) 8083031067652 (-5320929069280770) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:289288389328<=1000000*t+2308008*n₀+1153875*n₁-1087569*n₃-89769*tau):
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

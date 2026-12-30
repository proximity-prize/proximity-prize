import ProximityPrize.SubmissionBinaryLower.Cross78
import ProximityPrize.SubmissionBinaryLower.Lift78Pay
import ProximityPrize.SubmissionBinaryLower.P6Cross74x7
import ProximityPrize.SubmissionBinaryLower.P6Cross74x2
import ProximityPrize.SubmissionBinaryLower.CrossPlus73
import ProximityPrize.SubmissionBinaryLower.CrossEven73
import ProximityPrize.SubmissionBinaryLower.CrossEF71
import ProximityPrize.SubmissionBinaryLower.CrossQA71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.CrossFour68
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.FirstPlaces6430
import ProximityPrize.SubmissionBinaryLower.ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.FirstPlan60
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Swift78x52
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
private theorem ufcAux0:affineMoments 1048575 3138 9388 3139 = ![4928230,10309857160,0,10810653316618420,25445575243990606075,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3138 9388 9389 = ![24543855,133172325910,0,139641135714137170,899329913102635877950,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 3138 9388 12527 = ![29467377,184546817265,5152466819,193511132686697748,1464260693861737175032,59199249180702590818,56456868899593,8085510402821]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3137 9384 3138 = ![4925091,10300006978,0,10800324666952861,25413163941340081933,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3137 9384 9384 = ![24521916,132985931452,0,139445687189555824,897602304405671206144,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3137 9384 9385 = ![24525053,133015369060,0,139476554724445608,897891965353076939200,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 3137 9384 12521 = ![29445437,184335792676,5147540160,193289857627429736,1461994349871179989008,59118350076499992656,56379717413376,8075200551936]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 3137 9384 12522 = ![29445438,184335805197,5147543297,193289870756634174,1461994514261948757206,59118391262814314662,56379756691753,8075210392705]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨3058,3138,1154,167,28,9388,21940,23570246819,277602472,616629176,616760972,1000000000000000000000,true,116882367815,2,⟨true,1060,11972141447,126,119,427966,10901601293,22871645588,0,0⟩,⟨true,1060,11972141447,126,119,427966,10901601293,40293584062,0,0⟩,29467377,184546817265,5152466819,193511132686697748,1464260693861737175032,59199249180702590818,56456868899593,8085510402821,29445438,184335805197,5147543297,193289870756634174,1461994514261948757206,59118391262814314662,56379756691753,8075210392705,19447843338,63885744416340,19443166127,63861535172204,19428895970,63802859969981,19850012994,65544725440971,19816367930,65400522633605,40098692303,160407645710912,40046232031,160130117861720,21919068239,74234556765451,21867936545,74011415772456⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13134450450 3138 13129207575 3137 13871479375 (-2308) (-1974) (-2252) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4952540584594835096695) 18156731717312139 35185748050930008 17587075210894446 (-17585850888182886) 51803092792 (-3035935944310039) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4953753813972400596179) 18156730627830933 35186166619421344 17587494835377400 (-17585247865979678) 420967271302 (-3036126403412028) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4954287595647527196868) 18156540168728944 35186587068506056 17587915284462112 (-17584888261779842) 831214818430 (-3035745303037736) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9905081161158257187670) 36313463405178840 70371496044798258 35174150393267448 (-35171701747846190) 103606185540 (-6071871883696556) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9907507619913388186638) 36313461226216428 70372333181780930 35174989642233356 (-35170495703439774) 841934542560 (-6072252801900534) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9908575183263641388016) 36313080308012450 70373174079950354 35175830540402780 (-35169776495040102) 1662429636816 (-6071490601151950) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-737028925) + 1*t + 2308*n₀ + 2308*n₁ + 1974*n₃ + 2252*E + 3137*tau ∨ 0≤(-883375587) + 3138*t + 334*n₃ + 56*E ∨ 0≤(-984715191) + 3138*t + 12552*n₀ + 6276*n₁ - 6276*n₃ + 56*E ∨ 0≤272865180116445 - 1000000000*t - 1937956611*n₀ - 968682090*n₁ + 968515373*n₃ - 45780*E + 167198447*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-737028925) + 1*((f.WF:ℤ)-5242874) + 2308*(count f.k 0:ℤ) + 2308*(count f.k 1:ℤ) + 1974*(count f.k 3:ℤ) + 2252*(exceptionalCount f:ℤ) + 3137*(d.natDegree:ℤ) ∨ 0≤(-883375587) + 3138*((f.WF:ℤ)-5242874) + 334*(count f.k 3:ℤ) + 56*(exceptionalCount f:ℤ) ∨ 0≤(-984715191) + 3138*((f.WF:ℤ)-5242874) + 12552*(count f.k 0:ℤ) + 6276*(count f.k 1:ℤ) - 6276*(count f.k 3:ℤ) + 56*(exceptionalCount f:ℤ) ∨ 0≤272865180116445 - 1000000000*((f.WF:ℤ)-5242874) - 1937956611*(count f.k 0:ℤ) - 968682090*(count f.k 1:ℤ) + 968515373*(count f.k 3:ℤ) - 45780*(exceptionalCount f:ℤ) + 167198447*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 23076341546 245151350 5939999900000000000 ⟨true,937,10780157280,137,134,427951,9629780925,(if q=1 then 20407841053 else 36001884234),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((3058:ℤ)*1476660+167*(count f.k 3:ℤ)+28*(exceptionalCount f:ℤ))-1+3138*((f.WF:ℤ)-1048574) <= (23076341546:ℤ)
   omega
 . change 2*(28:ℤ)*(exceptionalCount f:ℤ)+3138*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (245151350:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x52
namespace ProximityPrize.SubmissionBinaryLower.Swift78x94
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
private theorem ufcAux0:affineMoments 1048575 2838 8603 2839 = ![4031380,7627370960,0,7997866690696520,17025458717820216950,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2838 8603 8603 = ![20392494,101221125038,0,106137914160704162,625934017057280073428,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2838 8603 8604 = ![20395332,101245540352,0,106163515444556009,626154264902257513169,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 2838 8603 11442 = ![24422454,139702541418,3811670500,146488557718021662,1013127748183657119618,40057144602774593690,38201514164880,5409712853380]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2837 8599 2838 = ![4028541,7619313878,0,7989418239966911,17001482014649586608,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2837 8599 8600 = ![20378216,101114931806,0,106026562620892222,625059166701104982713,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2837 8599 11436 = ![24402500,139527393300,3807643378,146304901820700800,1011409462046292284600,39996856566033339665,38144018946924,5402093539502]:= udB_t ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 2837 8599 11437 = ![24402500,139527393300,3807643378,146304901820700800,1011409462046292284600,39996856566033339665,38144018946924,5402093539502]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨2804,2838,1098,189,27,8603,19955,21437467415,252033648,634417147,634536343,1000000000000000000000,true,91219914291,2,⟨true,964,11154393438,123,129,427956,9899469834,21051766120,0,0⟩,⟨true,964,11154393438,123,129,427956,9899469834,37154886787,0,0⟩,24422454,139702541418,3811670500,146488557718021662,1013127748183657119618,40057144602774593690,38201514164880,5409712853380,24402500,139527393300,3807643378,146304901820700800,1011409462046292284600,39996856566033339665,38144018946924,5402093539502,14839048400,44431105592115,14835115790,44412596107715,14823228232,44367987211429,15162224504,45648017512956,15134140990,45538168555540,31319242738,115140862669187,31274830786,114924709002715,17188151443,53449281399140,17144797141,53275222942735⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 11996746575 2838 11991503700 2837 12886455071 (-2196) (-1818) (-2142) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4227801626785654188342) 15481224804664200 30158621024754242 15075369075333226 (-15075543481817118) 2586921650056 (-2554836796886990) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4228727869370652650090) 15481223901771700 30158946670422306 15075695600680582 (-15075047459204028) 2873175945442 (-2554977679691976) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4229155969754382738951) 15481083018966714 30159273882139050 15076022812397326 (-15074776570815576) 3192341472430 (-2554695765078490) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-8455603246907403698482) 30962449584925900 60317242001970724 30150738126903808 (-30151086939871224) 5173843296064 (-5109673589746858) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-8457455732077400621978) 30962447779140900 60317893293306852 30151391177598520 (-30150094894645044) 5746351886836 (-5109955355356830) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-8458311932844860799700) 30962166013530928 60318547716740340 30152045601032008 (-30149553117868140) 6384682940812 (-5109391526129858) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-889708496) + 1*t + 2196*n₀ + 2196*n₁ + 1818*n₃ + 2142*E + 2837*tau ∨ 0≤(-920564899) + 2838*t + 378*n₃ + 54*E ∨ 0≤(-907132358) + 2838*t + 11352*n₀ + 5676*n₁ - 5676*n₃ + 54*E ∨ 0≤273182177965843 - 1000000000*t - 1948137210*n₀ - 973835150*n₁ + 973754650*n₃ - 206209*E + 165020481*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-889708496) + 1*((f.WF:ℤ)-5242874) + 2196*(count f.k 0:ℤ) + 2196*(count f.k 1:ℤ) + 1818*(count f.k 3:ℤ) + 2142*(exceptionalCount f:ℤ) + 2837*(d.natDegree:ℤ) ∨ 0≤(-920564899) + 2838*((f.WF:ℤ)-5242874) + 378*(count f.k 3:ℤ) + 54*(exceptionalCount f:ℤ) ∨ 0≤(-907132358) + 2838*((f.WF:ℤ)-5242874) + 11352*(count f.k 0:ℤ) + 5676*(count f.k 1:ℤ) - 5676*(count f.k 3:ℤ) + 54*(exceptionalCount f:ℤ) ∨ 0≤273182177965843 - 1000000000*((f.WF:ℤ)-5242874) - 1948137210*(count f.k 0:ℤ) - 973835150*(count f.k 1:ℤ) + 973754650*(count f.k 3:ℤ) - 206209*(exceptionalCount f:ℤ) + 165020481*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 21105097578 238272517 5939999900000000000 ⟨true,911,10635566008,127,136,427949,9360142183,(if q=1 then 19993611039 else 35308239817),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((2804:ℤ)*1476660+189*(count f.k 3:ℤ)+27*(exceptionalCount f:ℤ))-1+2838*((f.WF:ℤ)-1048574) <= (21105097578:ℤ)
   omega
 . change 2*(27:ℤ)*(exceptionalCount f:ℤ)+2838*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (238272517:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x94
namespace ProximityPrize.SubmissionBinaryLower.Swift78x99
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
private theorem ufcAux0:affineMoments 1048575 3057 9152 3058 = ![4677211,9532156018,0,9995175730496341,22918937950028109913,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3057 9152 9152 = ![23309616,123273673864,0,129261659330892088,811444526087363938660,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3057 9152 9153 = ![23312673,123301651528,0,129290996005249792,811713015331085645668,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3057 9152 12209 = ![27985297,170829245016,4763738640,179127232824121680,1321166052838420632240,53351798141019467596,50880298559936,7282562526656]:= udB_t ufcAux2 (by decide +kernel)
theorem ufc:affineMoments 1048575 3057 9152 12210 = ![27985298,170829257225,4763741697,179127245626170798,1321166209138638313902,53351837276883621322,50880335882849,7282571871905]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3056 9148 3057 = ![4674153,9522807712,0,9985373335206544,22888972027627200484,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3056 9148 9149 = ![23294351,123152567530,0,129134670289357638,810381628584712182856,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
theorem ufa:affineMoments 1048575 3056 9148 12205 = ![27963919,170628844666,4759069072,178917098073771790,1319068327784293752740,53277049827760907388,50809012931792,7273049061136]:= udB_t ufaAux1 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨2981,3057,1131,3067,30,9152,21380,23527909371,272012820,628003190,628131584,1000000000000000000000,true,108669552550,2,⟨true,1040,11950570740,126,121,427964,10682524293,22630997881,0,0⟩,⟨true,1040,11950570740,126,121,427964,10682524293,39921827066,0,0⟩,27985298,170829257225,4763741697,179127245626170798,1321166209138638313902,53351837276883621322,50880335882849,7282571871905,27963919,170628844666,4759069072,178917098073771790,1319068327784293752740,53277049827760907388,50809012931792,7273049061136,18006843778,57646173919488,18002399107,57623756480521,17988844500,57569439214485,18416384048,59293148388573,18384383185,59159402365000,37251732440,145376837215436,37201794065,145119083293010,88348782752,454596258327884,88229133395,453773508552260⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 12802052175 3057 12796809300 3056 13547604743 (-2262) 3872 (-2202) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4790426044848583455232) 17561259596201268 34037906136975732 17013342009552000 (-28303811923374936) 284232263480 (-2934375882740678) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4791552537712830922625) 17561258561536265 34038295421652566 17013732297269752 (-28302272781907012) 622955257202 (-2934551968296342) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4792050802735597810739) 17561082475980601 34038686492329316 17014123367946502 (-28302942200855012) 1003652706452 (-2934199624297889) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9580852082069341189135) 35122519164438617 68075812219750962 34026683992012712 (-56607623801679788) 568464526542 (-5868751760808731) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9583105067797836123921) 35122517095108611 68076590789104630 34027464567448216 (-56604545518743940) 1245910513986 (-5869103931920059) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9584101597843369900149) 35122164923997283 68077372930458130 34028246708801716 (-56605884356639940) 2007305412486 (-5868399243923153) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-745552568) + 1*t + 2262*n₀ + 2262*n₁ - 3872*n₃ + 2202*E + 3056*tau ∨ 0≤(-865912090) + 3057*t + 6134*n₃ + 60*E ∨ 0≤(-961178661) + 3057*t + 12228*n₀ + 6114*n₁ - 6114*n₃ + 60*E ∨ 0≤272879010551814 - 1000000000*t - 1938302296*n₀ - 968853906*n₁ + 1611685512*n₃ - 57152*E + 167085351*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-745552568) + 1*((f.WF:ℤ)-5242874) + 2262*(count f.k 0:ℤ) + 2262*(count f.k 1:ℤ) - 3872*(count f.k 3:ℤ) + 2202*(exceptionalCount f:ℤ) + 3056*(d.natDegree:ℤ) ∨ 0≤(-865912090) + 3057*((f.WF:ℤ)-5242874) + 6134*(count f.k 3:ℤ) + 60*(exceptionalCount f:ℤ) ∨ 0≤(-961178661) + 3057*((f.WF:ℤ)-5242874) + 12228*(count f.k 0:ℤ) + 6114*(count f.k 1:ℤ) - 6114*(count f.k 3:ℤ) + 60*(exceptionalCount f:ℤ) ∨ 0≤272879010551814 - 1000000000*((f.WF:ℤ)-5242874) - 1938302296*(count f.k 0:ℤ) - 968853906*(count f.k 1:ℤ) + 1611685512*(count f.k 3:ℤ) - 57152*(exceptionalCount f:ℤ) + 167085351*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 22491734109 240704900 5939999900000000000 ⟨true,920,10584326144,136,136,427949,9455506067,(if q=1 then 20037735059 else 35348808560),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((2981:ℤ)*1476660+3067*(count f.k 3:ℤ)+30*(exceptionalCount f:ℤ))-1+3057*((f.WF:ℤ)-1048574) <= (22491734109:ℤ)
   omega
 . change 2*(30:ℤ)*(exceptionalCount f:ℤ)+3057*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (240704900:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x99
namespace ProximityPrize.SubmissionBinaryLower.Swift78x142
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
private theorem ufcAux0:affineMoments 1048575 2975 16022 2976 = ![4429776,8785722400,0,9212484472718800,20557659100872002200,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2975 16022 16022 = ![43248149,377502041602,0,395839141147329075,4270242648153885292750,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 2975 16022 16023 = ![43251124,377549707052,0,395889121942139000,4271043440448329911100,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 2975 16022 18997 = ![47676436,452842701485,4390645569,474839464802853175,5616599329905592699850,80613496142900276900,76879103487093,6532180180575]:= udB_t ufcAux2 (by decide +kernel)
theorem ufc:affineMoments 1048575 2975 16022 18998 = ![47676437,452842720482,4390648544,474839484722629475,5616599708321583070950,80613555404234769400,76879160003168,6532189031200]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2974 16018 2975 = ![4426800,8776868800,0,9203200813525600,20530040214772232200,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2974 16018 16019 = ![43226178,377235165238,0,395559301316024578,4266413035413484629238,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
theorem ufa:affineMoments 1048575 2974 16018 18993 = ![47648516,452458398553,4386223231,474436494421278066,5610379523199153273053,80511608625718273031,76781935873583,6523412159425]:= udB_t ufaAux1 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨5512,2975,962,1034,339,16022,27922,30231435755,444038836,515402438,515527388,1000000000000000000000,true,164534079333,2,⟨true,1688,13343440558,145,83,428002,17424835591,30766178997,0,0⟩,⟨true,1688,13343440558,145,83,428002,17424835591,52821046435,0,0⟩,47676437,452842720482,4390648544,474839484722629475,5616599708321583070950,80613555404234769400,76879160003168,6532189031200,47648516,452458398553,4386223231,474436494421278066,5610379523199153273053,80511608625718273031,76781935873583,6523412159425,70406383228,335483564741872,70387969947,335367520084953,70359602884,335186805077360,80368502326,400624576506000,80286483575,400079450733250,100459762025,541543748791150,100364505147,540859918591833,102930599381,559702938685030,102799256104,558747128438312⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 19919779275 2975 19914536400 2974 20313620287 (-1924) 144 (-1246) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7125240646838032860881) 24557708664489391 58474998405737920 29234453204490422 (-28173078516766580) 351289303005266 (-2280741820524977) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7125680612162893211199) 24557706901494299 58475309486513012 29234766384428176 (-28171519997316850) 350382093564898 (-2280904110784524) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7126085531311414159405) 24557544611234752 58475624515694856 29235081413610020 (-28171543575384514) 350586109344824 (-2280579366528849) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14250481279852342774229) 49115417281330266 116949996698019486 58468906352258616 (-56346156978870150) 702578605328464 (-4561483636624641) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14251361210502063474865) 49115413755340082 116950618859569670 58469532712134124 (-56343039939970690) 700764186447728 (-4561808217143735) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14252171048799105371277) 49115089174820988 116951248917933358 58470162770497812 (-56343087096106018) 701172218007580 (-4561158728632385) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-393841012) + 1*t + 1924*n₀ + 1924*n₁ - 144*n₃ + 1246*E + 2974*tau ∨ 0≤(-709841308) + 2975*t + 2068*n₃ + 678*E ∨ 0≤(-45563886) + 678*E ∨ 0≤290179073464007 - 1000000000*t - 2381167394*n₀ - 1190472495*n₁ + 1147164508*n₃ - 14276105*E + 92866751*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-393841012) + 1*((f.WF:ℤ)-5242874) + 1924*(count f.k 0:ℤ) + 1924*(count f.k 1:ℤ) - 144*(count f.k 3:ℤ) + 1246*(exceptionalCount f:ℤ) + 2974*(d.natDegree:ℤ) ∨ 0≤(-709841308) + 2975*((f.WF:ℤ)-5242874) + 2068*(count f.k 3:ℤ) + 678*(exceptionalCount f:ℤ) ∨ 0≤(-45563886) + 678*(exceptionalCount f:ℤ) ∨ 0≤290179073464007 - 1000000000*((f.WF:ℤ)-5242874) - 2381167394*(count f.k 0:ℤ) - 1190472495*(count f.k 1:ℤ) + 1147164508*(count f.k 3:ℤ) - 14276105*(exceptionalCount f:ℤ) + 92866751*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 29466583647 293381385 5939999900000000000 ⟨true,1120,10594717650,178,120,427965,11520219071,(if q=1 then 22112839569 else 38466674381),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((5512:ℤ)*1476660+1034*(count f.k 3:ℤ)+339*(exceptionalCount f:ℤ))-1+2975*((f.WF:ℤ)-1048574) <= (29466583647:ℤ)
   omega
 . change 2*(339:ℤ)*(exceptionalCount f:ℤ)+2975*83300 <= (293381385:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x142
namespace ProximityPrize.SubmissionBinaryLower.Swift78x441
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
private theorem ufcAux0:affineMoments 1048575 3199 17724 3200 = ![5121600,10922665600,0,11453228620187200,27482022074139186400,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3199 17724 17724 = ![51591138,497063741018,0,521208532460206088,6216849730235329769318,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3199 17724 17725 = ![51594337,497120440094,0,521267985688707587,6217903479257290337594,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3199 17724 20923 = ![56711137,593269374495,5458771201,622087343665807362,8115433575489894506020,110607795446487756326,105483926798523,8732666031999]:= udB_t ufcAux2 (by decide +kernel)
theorem ufc:affineMoments 1048575 3199 17724 20924 = ![56711138,593269395418,5458774400,622087365605138888,8115434034526528024518,110607865630409308000,105483993731200,8732676265600]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3198 17720 3199 = ![5118400,10912428800,0,11442494572745600,27447683856373508000,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3198 17720 17721 = ![51567017,496741741942,0,520870892340890006,6211755195023389292393,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
theorem ufa:affineMoments 1048575 3198 17720 20919 = ![56680619,592808426981,5453657599,621604005703459434,8107224417218981733726,110478453410862177173,105360576487881,8721763833601]:= udB_t ufaAux1 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6088,3199,1071,1188,389,17724,30520,32997798699,491639236,492233073,492367431,1000000000000000000000,true,219151979130,2,⟨true,1876,14173482156,149,77,428008,19290460003,33461845007,0,0⟩,⟨true,1876,14173482156,149,77,428008,19290460003,57279571526,0,0⟩,56711138,593269395418,5458774400,622087365605138888,8115434034526528024518,110607865630409308000,105483993731200,8732676265600,56680619,592808426981,5453657599,621604005703459434,8107224417218981733726,110478453410862177173,105360576487881,8721763833601,92900322684,485690835908472,92877613163,485534935955505,92843783428,485297873014872,106548977797,583972891179848,106449994574,583249700291076,132814967580,787012101522960,132700140133,786106486298622,137620108674,826014178306500,137461053023,824736337375930⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21939334725 3199 21934091850 3198 22471911743 (-2142) 234 (-1364) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8109129479003213846764) 27899482234762730 66601264002066106 33297509562933942 (-31932141464912464) 452308419787990 (-2518562536320950) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8109687065115729397885) 27899480137579827 66601664826782756 33297912891050982 (-31930056908167926) 451030036866944 (-2518764321652113) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8110211166974929713513) 27899278352248664 66602070353729210 33298318417997436 (-31930101209430984) 451288271579812 (-2518360561668150) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16218258941533510838925) 55798964412844841 133202527868826066 66595019058221208 (-63864282864951958) 904616838656384 (-5037125067525099) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16219374113758541941167) 55798960218479035 133203329518259366 66595825714455288 (-63860113751462882) 902060072814292 (-5037528638187425) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16220422317476942572423) 55798556647816709 133204140572152274 66596636768348196 (-63860202353988998) 902576542240028 (-5036721118219499) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-532577018) + 1*t + 2142*n₀ + 2142*n₁ - 234*n₃ + 1364*E + 3198*tau ∨ 0≤(-789996119) + 3199*t + 2376*n₃ + 778*E ∨ 0≤(-40722632) + 778*E ∨ 0≤290696091724604 - 1000000000*t - 2387232727*n₀ - 1193518986*n₁ + 1144477675*n₃ - 16175625*E + 90266155*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-532577018) + 1*((f.WF:ℤ)-5242874) + 2142*(count f.k 0:ℤ) + 2142*(count f.k 1:ℤ) - 234*(count f.k 3:ℤ) + 1364*(exceptionalCount f:ℤ) + 3198*(d.natDegree:ℤ) ∨ 0≤(-789996119) + 3199*((f.WF:ℤ)-5242874) + 2376*(count f.k 3:ℤ) + 778*(exceptionalCount f:ℤ) ∨ 0≤(-40722632) + 778*(exceptionalCount f:ℤ) ∨ 0≤290696091724604 - 1000000000*((f.WF:ℤ)-5242874) - 2387232727*(count f.k 0:ℤ) - 1193518986*(count f.k 1:ℤ) + 1144477675*(count f.k 3:ℤ) - 16175625*(exceptionalCount f:ℤ) + 90266155*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 32187373978 307199331 5939999900000000000 ⟨true,1174,10842055088,190,117,427968,12061840296,(if q=1 then 22901798232 else 39773786285),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((6088:ℤ)*1476660+1188*(count f.k 3:ℤ)+389*(exceptionalCount f:ℤ))-1+3199*((f.WF:ℤ)-1048574) <= (32187373978:ℤ)
   omega
 . change 2*(389:ℤ)*(exceptionalCount f:ℤ)+3199*83300 <= (307199331:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x441
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8001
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
private theorem ufcAux0:affineMoments 1048575 2880 12450 2881 = ![4151521,7970920320,0,8358103789083840,18055593710368365360,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 2880 12450 12451 = ![31717906,219281046930,0,229932580110460590,1937143108539605228460,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
theorem ufc:affineMoments 1048575 2880 12450 15331 = ![35865106,274897073490,3983386560,288250147197988110,2721214713145385141820,58017894366062289360,55330236720960,5737074048960]:= udB_t ufcAux1 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 2879 12446 2880 = ![4148640,7962623040,0,8349403472856480,18030536799633568560,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 2879 12446 12446 = ![31693937,219028463694,0,229667727692054627,1934137562587215595194,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 2879 12446 12447 = ![31696816,219064295728,0,229705300262963296,1934605190804744889568,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 2879 12446 15325 = ![35841136,274623738929,3979236481,287963535463120351,2717625853990465537814,57938667884565941716,55254680376925,5729103134399]:= udB_t ufaAux2 (by decide +kernel)
theorem ufa:affineMoments 1048575 2879 12446 15326 = ![35841137,274623754254,3979239360,287963551532529347,2717626100254158401514,57938714148394441200,55254724497600,5729111423040]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4146,2880,1080,619,212,12450,23970,25681231087,362614688,492856066,492977026,1000000000000000000000,true,134862793740,2,⟨true,1323,11910121324,138,100,427985,13594721479,25502745651,0,0⟩,⟨true,1323,11910121324,138,100,427985,13594721479,44209228122,0,0⟩,35865106,274897073490,3983386560,288250147197988110,2721214713145385141820,58017894366062289360,55330236720960,5737074048960,35841137,274623754254,3979239360,287963551532529347,2717626100254158401514,57938714148394441200,55254724497600,5729111423040,36306817371,139737957514210,36297418629,139686457141310,36277687575,139587483601520,40621020021,161824487693558,40568530614,161546659755420,60985126791,276970951987930,60916819820,276557351095720,49629168115,210645938703560,49546165217,210177777205398⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16074654750 2880 16069411875 2879 16774313039 (-2160) (-922) (-1736) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-4983338834893954163598) 17664247015668240 38892242842926736 19443301642907620 (-19034857884328988) 134064827064608 (-2043917065035840) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-4984085218129128902874) 17664245689546171 38892571605422630 19443631865501510 (-19033867789959184) 133859492461048 (-2044064296892160) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-4984501425948119584314) 17664098457689851 38892903049646630 19443963309725510 (-19033726312378384) 134125875411448 (-2043769679733120) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-9966677659677243607050) 35328493995495343 77784485606940774 38886603246364650 (-38069715730035984) 268129653857008 (-4087834125924480) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-9968170426147593085602) 35328491343251205 77785143131932562 38887263691552430 (-38067735541296376) 267718984649888 (-4088128589637120) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-9969002841785574448482) 35328196879538565 77785806020380562 38887926580000430 (-38067452586134776) 268251750550688 (-4087539355319040) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-699658289) + 1*t + 2160*n₀ + 2160*n₁ + 922*n₃ + 1736*E + 2879*tau ∨ 0≤(-991719926) + 2880*t + 1238*n₃ + 424*E ∨ 0≤(-81374888) + 424*E ∨ 0≤282182611553051 - 1000000000*t - 2201805155*n₀ - 1100761714*n₁ + 1077537377*n₃ - 7593134*E + 115701896*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-699658289) + 1*((f.WF:ℤ)-5242874) + 2160*(count f.k 0:ℤ) + 2160*(count f.k 1:ℤ) + 922*(count f.k 3:ℤ) + 1736*(exceptionalCount f:ℤ) + 2879*(d.natDegree:ℤ) ∨ 0≤(-991719926) + 2880*((f.WF:ℤ)-5242874) + 1238*(count f.k 3:ℤ) + 424*(exceptionalCount f:ℤ) ∨ 0≤(-81374888) + 424*(exceptionalCount f:ℤ) ∨ 0≤282182611553051 - 1000000000*((f.WF:ℤ)-5242874) - 2201805155*(count f.k 0:ℤ) - 1100761714*(count f.k 1:ℤ) + 1077537377*(count f.k 3:ℤ) - 7593134*(exceptionalCount f:ℤ) + 115701896*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 25315768645 321278887 5939999900000000000 ⟨true,1173,10873887944,149,112,427973,12047422090,(if q=1 then 22919212882 else 39815811581),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((4146:ℤ)*1476660+619*(count f.k 3:ℤ)+212*(exceptionalCount f:ℤ))-1+2880*((f.WF:ℤ)-1048574) <= (25315768645:ℤ)
   omega
 . change 2*(212:ℤ)*(exceptionalCount f:ℤ)+2880*83300 <= (321278887:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8001
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8002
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
private theorem ufcAux0:affineMoments 1048575 3059 13973 3060 = ![4683330,9550870980,0,10014799762418010,22978958054868123945,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3059 13973 13974 = ![38074713,293928587028,0,308206112303675793,2910077906498757373683,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3059 13973 17032 = ![42753453,364077715638,4773094590,381762725294396103,4015474900586322697608,77590440768230432295,73996091570280,7301640864210]:= udB_t ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 3059 13973 17033 = ![42753453,364077715638,4773094590,381762725294396103,4015474900586322697608,77590440768230432295,73996091570280,7301640864210]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3058 13969 3059 = ![4680270,9541510440,0,10004984538867780,22948933286027970375,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3058 13969 13969 = ![38048505,293621981840,0,307884613825432160,2906004323518771227060,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3058 13969 13970 = ![38051563,293664699042,0,307929406010845157,2906630025556805382153,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 3058 13969 17028 = ![42727245,363747716750,4768415850,381416696771853710,4010665874149092418095,77491883951758559085,73902100362420,7292099353770]:= udB_t ufaAux2 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4651,3059,1164,3218,267,13973,26209,28498334531,409360708,534096712,534225190,1000000000000000000000,true,174960354806,2,⟨true,1492,12935352524,141,91,427994,15344606971,28277862343,0,0⟩,⟨true,1492,12935352524,141,91,427994,15344606971,48884524132,0,0⟩,42753453,364077715638,4773094590,381762725294396103,4015474900586322697608,77590440768230432295,73996091570280,7301640864210,42727245,363747716750,4768415850,381416696771853710,4010665874149092418095,77491883951758559085,73902100362420,7292099353770,49199544344,208877664784055,49187458090,208805811477437,49163685134,208673513523676,55767516059,246288036720067,55702885095,245908165980972,81027397550,404732335831815,80944908213,404182915176795,157413577875,997525979920435,157240688870,996060455271772⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17859329400 3059 17854086525 3058 18618061175 (-2328) 4108 (-1794) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6470657987120851363648) 22820117148692710 50781213697748108 25387363215597934 (-30897673475789052) 231149598252062 (-2498829505853010) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6471535261058731411815) 22820115567784645 50781613470579474 25387764747628044 (-30895094917729066) 230729284931968 (-2499005937239460) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6472036701700867508775) 22819939136398195 50782016478528114 25388167755576684 (-30895806067494106) 231039850335688 (-2498652901353180) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12941315962127163249452) 45640234254658175 101562427300416626 50774726383662190 (-61795346893726880) 462299196071050 (-4997659007027280) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12943070510002923345786) 45640231092842045 101563226846079358 50775529447722410 (-61790189777606908) 461458569430862 (-4998011869800180) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12944073391287195539706) 45639878230069145 101564032861976638 50776335463619690 (-61791612077136988) 462079700238302 (-4997305798027620) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-758731775) + 1*t + 2328*n₀ + 2328*n₁ - 4108*n₃ + 1794*E + 3058*tau ∨ 0≤(-1100821418) + 3059*t + 6436*n₃ + 534*E ∨ 0≤(-1004043859) + 3059*t + 12236*n₀ + 6118*n₁ - 6118*n₃ + 534*E ∨ 0≤283613232831154 - 1000000000*t - 2225335316*n₀ - 1112543184*n₁ + 1353895201*n₃ - 10124472*E + 109494285*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-758731775) + 1*((f.WF:ℤ)-5242874) + 2328*(count f.k 0:ℤ) + 2328*(count f.k 1:ℤ) - 4108*(count f.k 3:ℤ) + 1794*(exceptionalCount f:ℤ) + 3058*(d.natDegree:ℤ) ∨ 0≤(-1100821418) + 3059*((f.WF:ℤ)-5242874) + 6436*(count f.k 3:ℤ) + 534*(exceptionalCount f:ℤ) ∨ 0≤(-1004043859) + 3059*((f.WF:ℤ)-5242874) + 12236*(count f.k 0:ℤ) + 6118*(count f.k 1:ℤ) - 6118*(count f.k 3:ℤ) + 534*(exceptionalCount f:ℤ) ∨ 0≤283613232831154 - 1000000000*((f.WF:ℤ)-5242874) - 2225335316*(count f.k 0:ℤ) - 1112543184*(count f.k 1:ℤ) + 1353895201*(count f.k 3:ℤ) - 10124472*(exceptionalCount f:ℤ) + 109494285*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78P _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 27667076437 283098738 5939999900000000000 ⟨true,1081,10666772012,166,122,427963,11117160648,(if q=1 then 21781835508 else 38006192039),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((4651:ℤ)*1476660+3218*(count f.k 3:ℤ)+267*(exceptionalCount f:ℤ))-1+3059*((f.WF:ℤ)-1048574) <= (27667076437:ℤ)
   omega
 . change 2*(267:ℤ)*(exceptionalCount f:ℤ)+3059*((f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235680) <= (283098738:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8002
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8003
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
private theorem ufcAux0:affineMoments 1048575 3043 13571 3044 = ![4634490,9401835380,0,9858524832665810,22502082930559711325,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3043 13571 13572 = ![36676458,275590487172,0,288977241641617074,2651614720564652981229,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3043 13571 16614 = ![41306382,343121786982,4698601206,359788864947315336,3686958749527058637918,74359489080774543087,70914812773116,7150095806490]:= udB_t ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 3043 13571 16615 = ![41306382,343121786982,4698601206,359788864947315336,3686958749527058637918,74359489080774543087,70914812773116,7150095806490]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3042 13567 3043 = ![4631446,9392572488,0,9848812000318356,22472526781726408803,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3042 13567 13567 = ![36650716,275296602834,0,288669081927069138,2647813916530575195945,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux2:affineMoments 1048575 3042 13567 13568 = ![36653758,275337873648,0,288712357466233827,2648401035770422531608,0,0,0]:= udB_s ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 3042 13567 16610 = ![41280640,342804753024,4693971282,359456431124605824,3682449950651033115264,74264067557477700357,70823811616896,7140703234002]:= udB_t ufaAux2 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨4567,3043,1083,694,230,13571,25743,27689307967,386611420,533416911,533544717,1000000000000000000000,true,155978949011,2,⟨true,1408,12137741214,146,96,427989,14493044899,26628688961,0,0⟩,⟨true,1408,12137741214,146,96,427989,14493044899,46011956861,0,0⟩,41306382,343121786982,4698601206,359788864947315336,3686958749527058637918,74359489080774543087,70914812773116,7150095806490,41280640,342804753024,4693971282,359456431124605824,3682449950651033115264,74264067557477700357,70823811616896,7140703234002,47038139798,196866227106067,47026546720,196798017452381,47003384928,196671122793608,52528454043,227563256393967,52466290306,227205021372145,75701940869,369551259448051,75623079657,369037940611384,64584621955,299046719384687,64486183302,298439945410664⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 17421025050 3043 17415782175 3042 18030243671 (-2166) (-778) (-1706) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6239128824349809711922) 22019448503027456 49412608809122320 24703079700005178 (-24177508298422578) 172619477153956 (-2469612231574878) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6239905170800819485490) 22019446975643776 49412976689370860 24703449294226326 (-24176312422733266) 172316150911532 (-2469785908512312) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6240373850907236826698) 22019273298706342 49413347740740068 24703820345595534 (-24176179145741002) 172608400974260 (-2469438383330256) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12478257637003652670124) 44038896964774272 98825217525609642 49406159353698942 (-48355016551518900) 345238953984072 (-4939224458519832) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12479810329905672217260) 44038893910006912 98825953286106722 49406898542141238 (-48352624800140276) 344632301499224 (-4939571812394700) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12480747690118506899676) 44038546556132044 98826695388845138 49407640644879654 (-48352358246155748) 345216801624680 (-4938876762030588) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-609218621) + 1*t + 2166*n₀ + 2166*n₁ + 778*n₃ + 1706*E + 3042*tau ∨ 0≤(-935686844) + 3043*t + 1388*n₃ + 460*E ∨ 0≤(-43324018) + 460*E ∨ 0≤283405077710431 - 1000000000*t - 2244095300*n₀ - 1121918058*n₁ + 1097955361*n₃ - 7838969*E + 112148951*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-609218621) + 1*((f.WF:ℤ)-5242874) + 2166*(count f.k 0:ℤ) + 2166*(count f.k 1:ℤ) + 778*(count f.k 3:ℤ) + 1706*(exceptionalCount f:ℤ) + 3042*(d.natDegree:ℤ) ∨ 0≤(-935686844) + 3043*((f.WF:ℤ)-5242874) + 1388*(count f.k 3:ℤ) + 460*(exceptionalCount f:ℤ) ∨ 0≤(-43324018) + 460*(exceptionalCount f:ℤ) ∨ 0≤283405077710431 - 1000000000*((f.WF:ℤ)-5242874) - 2244095300*(count f.k 0:ℤ) - 1121918058*(count f.k 1:ℤ) + 1097955361*(count f.k 3:ℤ) - 7838969*(exceptionalCount f:ℤ) + 112148951*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 27186754183 296805917 5939999900000000000 ⟨true,1083,10943071033,159,121,427964,11131355762,(if q=1 then 22072329643 else 38580081836),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((4567:ℤ)*1476660+694*(count f.k 3:ℤ)+230*(exceptionalCount f:ℤ))-1+3043*((f.WF:ℤ)-1048574) <= (27186754183:ℤ)
   omega
 . change 2*(230:ℤ)*(exceptionalCount f:ℤ)+3043*83300 <= (296805917:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8003
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8303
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
private theorem ufcAux0:affineMoments 1048575 3195 19810 3196 = ![5108806,10881756780,0,11410332674710110,27344862254942778615,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3195 19810 19810 = ![58198843,621549911526,0,651741608239433385,8673255730771340316495,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3195 19810 19811 = ![58202038,621613204476,0,651807975639377220,8674570468964227687845,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 3195 19810 23005 = ![63306050,728162005385,5438323189,763532373680986335,11009908252480547091930,122077458312042835935,116422260060505,8689077686415]:= udB_t ufcAux2 (by decide +kernel)
theorem ufc:affineMoments 1048575 3195 19810 23006 = ![63306051,728162028390,5438326384,763532397803451015,11009908807417847055330,122077535383317488535,116422333561480,8689087894440]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3194 19806 3195 = ![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3194 19806 19807 = ![58172644,621168974230,0,651342166982660854,8666607261959724307075,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
theorem ufa:affineMoments 1048575 3194 19806 23001 = ![63273462,727628997909,5433222371,762973475450525952,10999514282735108718549,121937325260848280486,116288618625711,8678216345685]:= udB_t ufaAux1 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6832,3195,1106,556,485,19810,32590,35228092399,546873140,506606768,506740958,1000000000000000000000,true,259104038445,2,⟨true,1995,14735878399,153,74,428011,20492253591,35226034838,0,0⟩,⟨true,1995,14735878399,153,74,428011,20492253591,60207058648,0,0⟩,63306051,728162028390,5438326384,763532397803451015,11009908807417847055330,122077535383317488535,116422333561480,8689087894440,63273462,727628997909,5433222371,762973475450525952,10999514282735108718549,121937325260848280486,116288618625711,8678216345685,119729950708,683720149759347,119699993477,683502102623718,119661446244,683203926775815,139183647483,838915622304717,139065091670,837965069475275,166287153981,1069946824023813,166153173149,1068802936621670,142157653806,863446157444463,141995286735,862126091789165⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 24122467875 3195 24117225000 3194 24815982463 (-2212) (-1100) (-1242) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9432452574859464906159) 32054036201899059 78105548134631980 39049566543759762 (-37693247672746942) 734631135030860 (-2585620986040083) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9432898879866415826381) 32054033860780965 78105960499865080 39049981761488104 (-37691881835894406) 732609260887938 (-2585822015267810) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9433451536638164905423) 32053832831553238 78106378232705052 39050399494328076 (-37691674102565306) 732843810701340 (-2585419767963875) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-18864905131101672017309) 64108072340524656 156211096115087806 78099133010437836 (-75386495271089326) 1469262268610600 (-5171241966976153) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-18865797741115573857753) 64108067658288468 156211920845554006 78099963445894520 (-75383763597384254) 1465218520324756 (-5171644025431607) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-18866903054659072015837) 64107665599833014 156212756311233950 78100798911574464 (-75383348130726054) 1465687619951560 (-5170839530823737) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-693514588) + 1*t + 2212*n₀ + 2212*n₁ + 1100*n₃ + 1242*E + 3194*tau ∨ 0≤(-778760205) + 3195*t + 1112*n₃ + 970*E ∨ 0≤(-32322334) + 970*E ∨ 0≤294300266678048 - 1000000000*t - 2436725075*n₀ - 1218275508*n₁ + 1175886650*n₃ - 22862907*E + 80658678*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-693514588) + 1*((f.WF:ℤ)-5242874) + 2212*(count f.k 0:ℤ) + 2212*(count f.k 1:ℤ) + 1100*(count f.k 3:ℤ) + 1242*(exceptionalCount f:ℤ) + 3194*(d.natDegree:ℤ) ∨ 0≤(-778760205) + 3195*((f.WF:ℤ)-5242874) + 1112*(count f.k 3:ℤ) + 970*(exceptionalCount f:ℤ) ∨ 0≤(-32322334) + 970*(exceptionalCount f:ℤ) ∨ 0≤294300266678048 - 1000000000*((f.WF:ℤ)-5242874) - 2436725075*(count f.k 0:ℤ) - 1218275508*(count f.k 1:ℤ) + 1175886650*(count f.k 3:ℤ) - 22862907*(exceptionalCount f:ℤ) + 80658678*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 34356630944 298465833 5939999900000000000 ⟨true,1140,10994109645,200,121,427964,11719587204,(if q=1 then 22711599697 else 39564519898),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((6832:ℤ)*1476660+556*(count f.k 3:ℤ)+485*(exceptionalCount f:ℤ))-1+3195*((f.WF:ℤ)-1048574) <= (34356630944:ℤ)
   omega
 . change 2*(485:ℤ)*(exceptionalCount f:ℤ)+3195*83300 <= (298465833:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8303
namespace ProximityPrize.SubmissionBinaryLower.Swift78x8304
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
private theorem ufcAux0:affineMoments 1048575 3112 17697 3113 = ![4846941,10055786928,0,10544241750134136,24612896305250606958,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 3112 17697 17697 = ![50239641,482344137724,0,505773928566354988,6020871018806241418390,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 3112 17697 17698 = ![50242753,482399210788,0,505831676799598072,6021892989289944275938,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
theorem ufc:affineMoments 1048575 3112 17697 20810 = ![55085025,573118369144,5025470772,600957508226639944,7806791414869123330084,101456586814819045362,96756644535336,7820888283252]:= udB_t ufcAux2 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 3111 17693 3112 = ![4843828,10046099272,0,10534083521087764,24581283896458297294,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 3111 17693 17694 = ![50215721,482027219850,0,505441616466525703,6015879769141181343616,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
private theorem ufaAux3:affineMoments 1048575 3111 17693 20804 = ![55054881,572667106230,5020628500,600484325291016363,7798805554833660285486,101335138460765694490,96640822234480,7810842183980]:= udB_t ufaAux1 (by decide +kernel)
theorem ufa:affineMoments 1048575 3111 17693 20805 = ![55054881,572667106230,5020628500,600484325291016363,7798805554833660285486,101335138460765694490,96640822234480,7810842183980]:= udB_s ufaAux3 (by decide +kernel)
end
section
private def _cfg : UgZCore.Cfg :=
  ⟨6044,3112,1119,1243,414,17697,30145,32476268987,498862736,507100952,507231656,1000000000000000000000,true,223869596951,2,⟨true,1814,13949523213,149,79,428006,18695034027,32642460088,0,0⟩,⟨true,1814,13949523213,149,79,428006,18695034027,55938513682,0,0⟩,55085025,573118369144,5025470772,600957508226639944,7806791414869123330084,101456586814819045362,96756644535336,7820888283252,55054881,572667106230,5020628500,600484325291016363,7798805554833660285486,101335138460765694490,96640822234480,7810842183980,89465190954,462067571003922,89442623186,461915342701314,89409852090,461688049680682,103570899387,562808523750264,103473755132,562105009352326,130046925522,766550908043754,129933597287,765662434186266,135023654300,806846159919826,134866882886,805592220208234⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel)), (ubt.ubs' (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 21819797175 3112 21814554300 3111 22543292255 (-2238) 248 (-1410) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8116590790732029164968) 27917809680020958 66465847939651964 33229794828495212 (-31641310850610966) 526582989366348 (-2455430026726860) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8117170583633991402012) 27917807642990361 66466244373911096 33230193687815448 (-31639211753505492) 525217559645754 (-2455615789981360) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8117689875541952286632) 27917621879735861 66466645343086328 33230594656990680 (-31639256186193364) 525470180975994 (-2455244084308296) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16233181565459378420940) 55835619304987035 132931695748231990 66459589591460678 (-63282621638824562) 1053165977693556 (-4910860048611448) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16234341151263302895028) 55835615230925841 132932488616750254 66460387310101150 (-63278423444613614) 1050435118252368 (-4911231575120448) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16235379735079224664268) 55835243704416841 132933290555100718 66461189248451614 (-63278512309989358) 1050940360912848 (-4910488163774320) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<= n₀) (hn1:0<= n₁) (hv:0<= n₃) (he:0<= E) (hz:0<= tau)
  (plane:t+2*(n₀+n₁)<=531401) (ec:E+3*n₃<=289412)
  (tight42:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃) (upper:t<=428636) (ht:tau<= t)
  (bad : ¬ (0≤(-723495080) + 1*t + 2238*n₀ + 2238*n₁ - 248*n₃ + 1410*E + 3111*tau ∨ 0≤(-889670276) + 3112*t + 2486*n₃ + 828*E ∨ 0≤(-38953152) + 828*E ∨ 0≤290772972084797 - 1000000000*t - 2380813295*n₀ - 1190308931*n₁ + 1133307713*n₃ - 18822168*E + 87946033*tau)):
  udx q t n₀ n₁ n₃ E tau:=by
 push Not at bad
 obtain ⟨width,_,_,row⟩:=bad
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[width,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5671510) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (bad : ¬ (0≤(-723495080) + 1*((f.WF:ℤ)-5242874) + 2238*(count f.k 0:ℤ) + 2238*(count f.k 1:ℤ) - 248*(count f.k 3:ℤ) + 1410*(exceptionalCount f:ℤ) + 3111*(d.natDegree:ℤ) ∨ 0≤(-889670276) + 3112*((f.WF:ℤ)-5242874) + 2486*(count f.k 3:ℤ) + 828*(exceptionalCount f:ℤ) ∨ 0≤(-38953152) + 828*(exceptionalCount f:ℤ) ∨ 0≤290772972084797 - 1000000000*((f.WF:ℤ)-5242874) - 2380813295*(count f.k 0:ℤ) - 1190308931*(count f.k 1:ℤ) + 1133307713*(count f.k 3:ℤ) - 18822168*(exceptionalCount f:ℤ) + 87946033*(d.natDegree:ℤ)))
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 push Not at bad
 obtain ⟨_,hw,hg,_⟩:=bad
 refine UgZAFuCore.ugZ78G _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap 31792197955 298182751 5939999900000000000 ⟨true,1140,10597345963,192,120,427965,11708452574,(if q=1 then 22303701385 else 38754285697),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl <;> decide +kernel
 . change 2 * ((6044:ℤ)*1476660+1243*(count f.k 3:ℤ)+414*(exceptionalCount f:ℤ))-1+3112*((f.WF:ℤ)-1048574) <= (31792197955:ℤ)
   omega
 . change 2*(414:ℤ)*(exceptionalCount f:ℤ)+3112*83300 <= (298182751:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.Swift78x8304
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uwG (u:G):Finset L:=
 (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset
private theorem uACJ (u:E) (un:u≠0) (s:Finset L) (h:uwG (ext u) ⊆ s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem uCDh {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)
  (On:rationalOdd (udN D)≠0):
  4*(1048576+spatialDegree (rationalOdd (udN D))) +
   spatialDegree A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ) <=
   4*spatialDegree (planeMap q*ud5 s q r) +
   4*spatialDegree (udG p q r)+2*spatialDegree A.P +
    4*spatialDegree A.discriminant+17*((D.n0+D.n1:ℕ):ℤ)-16*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ) /\
  19*(1048576+spatialDegree (rationalOdd (udN D))) +
   11*spatialDegree A.layer.next+7*((uby.denominator (D.gj 2)).natDegree:ℤ) <=
   19*spatialDegree (planeMap q*ud5 s q r) +
   19*spatialDegree (udG p q r)+5*spatialDegree A.P +
    28*spatialDegree A.discriminant+87*((D.n0+D.n1:ℕ):ℤ)-8*(D.n1:ℤ)-76*(D.n3:ℤ) +
     7*((D.gj 2).natDegree:ℤ) /\
  4*(1048576+spatialDegree (rationalOdd (udN D))) +
   2*spatialDegree A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ) <=
   4*spatialDegree (planeMap q*ud5 s q r) +
   4*spatialDegree (udG p q r)+spatialDegree A.P +
    6*spatialDegree A.discriminant+18*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)-17*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ):=by
 let a:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let u:=ud5 s q r
 let k:=udG p q r
 let set0:=((uwG (ext u) ∪ uwG (ext k)) ∪
  (uwG (ext A.P) ∪ uwG (ext A.discriminant))) ∪ ((uil D ∪ lead) ∪ (uwG (ext a) ∪ uwG (ext A.layer.next)))
 let set:=set0 ∪ ui8 D
 have one:ui8 D ⊆ set:=Finset.subset_union_right
 have uw:uwG (ext u) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have kw:uwG (ext k) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have pw:uwG (ext A.P) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have cw:uwG (ext A.discriminant) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have tw:uil D ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have lc:lead ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have ca:uwG (ext a) ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have cf:uwG (ext A.layer.next) ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have xs:=uACJ A.layer.next A.layer.next_ne set cf
 have asum:=uACJ a (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   lc
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 have row (x:L):=uCDn A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap primitive x
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2)
 change (∑ x∈set,(-19*ord x (ext u)+11*ord x (ext A.layer.next)+7*odd x)) <=
   ∑ x∈set,(19*ord x (ext k)+5*ord x (ext A.P)+28*ord x (ext A.discriminant) +
    87*ucY D x-8*uem D x-76*udQ D x+7*ord x (ext a)) at h₂
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h₂
 change (∑ x∈set,(-4*ord x (ext u)+2*ord x (ext A.layer.next)+odd x)) <=
   ∑ x∈set,(4*ord x (ext k)+ord x (ext A.P)+6*ord x (ext A.discriminant) +
    18*ucY D x-uem D x-17*udQ D x+ord x (ext a)) at h₃
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h₃
 change (∑ x∈set,(-4*ord x (ext u)+ord x (ext A.layer.next)+odd x)) <=
   ∑ x∈set,(4*ord x (ext k)+2*ord x (ext A.P)+4*ord x (ext A.discriminant) +
    17*ucY D x-16*udQ D x+ord x (ext a)) at h
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h
 rw[uACJ u (ukT s p0 q r q2 r2) set uw,
  uACJ k (ukF s p q r p2 q2 r2) set kw,
  uACJ A.P (A.P_ne_of_discriminant_ne Cn) set pw,
  uACJ A.discriminant Cn set cw,
  uo9 D cap set tw] at h h₂ h₃
 rw[urE D set one] at h₂ h₃
 have hlow:=umP D set
 have un:=ukT s p0 q r q2 r2
 rw[uc8 (nz _ qn) un,spatialDegree_algebraMap,
  utm bn q qn q2 width On]
 refine ⟨?_,?_,?_⟩
 .unfold z at h
  linarith only[h,hlow]
 .unfold z at h₂
  linarith only[h₂,hlow]
 .unfold z at h₃
  linarith only[h₃,hlow]
private theorem uCDq {t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc:ℤ}
  (hn0:0<=n0) (hn1:0<=n1) (hn3:0<=n3) (hz:0<=z)
  (hzCap:z<=a) (hl:l=n0+n1)
  (gateI:1000*t+1360*l<334947001+1053*n3)
  (h2:19*(1048576+phi)+11*d1+7*z<=19*e+19*k+5*dp+28*dc+87*l-8*n1-76*n3+7*a)
  (h3:4*(1048576+phi)+2*d1+z<=4*e+4*k+dp+6*dc+18*l-n1-17*n3+a)
  (u1B:1000*t+1300*(2*n0+n1)<=318958000+1197*n3)
  (nq:1000000*t+2282276*n0+1140995*n1-1098913*n3-99221*z<286427512232)
  (ha:a<=t) (hh:h+2<=t) (heps:0<=eps)
  (hk:k+eps+5<=2*t) (hphi:2*phi+eps+3<=2*t)
  (hfdeg:phi=d1+2*dy) (hdy:0<=dy)
  (hP:2*dp<=a+h-d1-1) (hF:2*fo+1<=d1) (hC:4*dc<=d1+2*fo)
  (hR:524288+4*n3<=rho+k+3*l)
  (h10:4*(1048576+phi)+d1+z<=4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
  (hcomp:e<=phi+t-4\/e<=2*phi+2*eps-2)
  (hpol:e<=k\/e<=2*a+4*rho)
  (hsp:2*(a+rho+fo-d1-dy)<=t-2\/4*(a+rho+fo-d1-dy)<=2*(a+t-phi)-eps-7)
  (hfp:2*(dp+rho)<=2*dy+t-4\/4*(dp+rho)<=4*dy+2*(h+t-phi)-eps-7):
  279401*1000000<=1000000*t+2137647*n0+1068663*n1-1070781*n3-129025*z \/
  291205*1000000<=1000000*t+2350477*n0+1175133*n1-1103560*n3-85519*z:=by
 by_cases row11:279401*1000000<=1000000*t+2137647*n0+1068663*n1-1070781*n3-129025*z
 .exact Or.inl row11
 right
 rcases hcomp with hcomp|hcomp
 .linarith only[nq,hn0,hn1,hn3,hz,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,hcomp,row11]
 rcases hpol with hpol|hpol
 .linarith only[nq,hn0,hn1,hn3,hz,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,hcomp,row11,hpol]
 rcases hsp with hsp|hsp <;> rcases hfp with hfp|hfp <;> linarith only[nq,hn0,hn1,hn3,hz,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,hcomp,row11,hpol,hsp,hfp]
def eighthPrice76 (D:ubN):Prop:=
 272428343462<=1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-
  961668*(D.n3:ℤ)-592*(ucu.nativeExceptional D:ℤ)-171022*((uby.denominator (D.gj 2)).natDegree:ℤ)
def eighthEFPrice76 (D:ubN):Prop:=
 273849079149<=1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-
  989228*(D.n3:ℤ)+11*(ucu.nativeExceptional D:ℤ)-163876*((uby.denominator (D.gj 2)).natDegree:ℤ)
def nqFourPrice76 (D:ubN):Prop:=
 286427512232<=1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)+95*(ucu.nativeExceptional D:ℤ)
def nqNonflatPrice76 (D:ubN):Prop:=
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)<=1304178514 /\
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)+2795*((uby.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)<=1304178515 /\
 283440892223<=1000000*((D.W_F:ℤ)-5242874)+2228049*(D.n0:ℤ)+1113873*(D.n1:ℤ)-1112974*(D.n3:ℤ)-110522*((uby.denominator (D.gj 2)).natDegree:ℤ)+92*(ucu.nativeExceptional D:ℤ)
def haRootPrice76 (D:ubN):Prop:=
 276502993196<=1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-
 1026443*(D.n3:ℤ)+42*(ucu.nativeExceptional D:ℤ)-145541*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAYi (D:ubN):Prop:=
 274041000000<=1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAZA (D:ubN):Prop:=
 283415000000<=1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uADH (D:ubN):Prop:=
 287576000000<=1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-
  1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uADI (D:ubN):Prop:=
 286831199304<=1000000*((D.W_F:ℤ)-5242874)+2277384*(D.n0:ℤ)+1138549*(D.n1:ℤ)-
  1095446*(D.n3:ℤ)-99008*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uADB (D:ubN):Prop:=
 (280349131667<=1000000*((D.W_F:ℤ)-5242874)+2143824*(D.n0:ℤ)+1071734*(D.n1:ℤ)-
  1075335*(D.n3:ℤ)-123822*((uby.denominator (D.gj 2)).natDegree:ℤ) \/
 280249941513<=1000000*((D.W_F:ℤ)-5242874)+2149203*(D.n0:ℤ)+1074423*(D.n1:ℤ)-
  1080019*(D.n3:ℤ)-124132*((uby.denominator (D.gj 2)).natDegree:ℤ))
def rear78x0 (D:ubN):Prop:=
 278295036372761<=1000000000*((D.W_F:ℤ)-5242874)+2092939255*(D.n0:ℤ)+1046283803*(D.n1:ℤ)-
  1035102589*(D.n3:ℤ)-133680368*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x1 (D:ubN):Prop:=
 280542096787445<=1000000000*((D.W_F:ℤ)-5242874)+2148867626*(D.n0:ℤ)+1074266110*(D.n1:ℤ)-
  1055398976*(D.n3:ℤ)-122612627*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x2 (D:ubN):Prop:=
 282310135286726<=1000000000*((D.W_F:ℤ)-5242874)+2189819046*(D.n0:ℤ)+1094755376*(D.n1:ℤ)-
  1083876827*(D.n3:ℤ)-114785941*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x3 (D:ubN):Prop:=
 281238326336110<=1000000000*((D.W_F:ℤ)-5242874)+2170124855*(D.n0:ℤ)+1084900539*(D.n1:ℤ)-
  1064040140*(D.n3:ℤ)-119488544*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x4 (D:ubN):Prop:=
 281215929691515<=1000000000*((D.W_F:ℤ)-5242874)+2169647791*(D.n0:ℤ)+1084661362*(D.n1:ℤ)-
  1063765070*(D.n3:ℤ)-119589481*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x5 (D:ubN):Prop:=
 281612005815976<=1000000000*((D.W_F:ℤ)-5242874)+2179817749*(D.n0:ℤ)+1089750100*(D.n1:ℤ)-
  1067478624*(D.n3:ℤ)-117846493*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x6 (D:ubN):Prop:=
 281397910661384<=1000000000*((D.W_F:ℤ)-5242874)+2173704607*(D.n0:ℤ)+1086692991*(D.n1:ℤ)-
  1065091353*(D.n3:ℤ)-118773737*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x7 (D:ubN):Prop:=
 282209268095945<=1000000000*((D.W_F:ℤ)-5242874)+2193001925*(D.n0:ℤ)+1096345481*(D.n1:ℤ)-
  1071505619*(D.n3:ℤ)-115256171*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x8 (D:ubN):Prop:=
 282507078591950<=1000000000*((D.W_F:ℤ)-5242874)+2194806455*(D.n0:ℤ)+1097249294*(D.n1:ℤ)-
  1256530130*(D.n3:ℤ)-113958577*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x9 (D:ubN):Prop:=
 281639244697248<=1000000000*((D.W_F:ℤ)-5242874)+2174142805*(D.n0:ℤ)+1086912710*(D.n1:ℤ)-
  1063966058*(D.n3:ℤ)-117670274*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x10 (D:ubN):Prop:=
 281693431231869<=1000000000*((D.W_F:ℤ)-5242874)+2174730525*(D.n0:ℤ)+1087207055*(D.n1:ℤ)-
  1063693440*(D.n3:ℤ)-117433749*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x11 (D:ubN):Prop:=
 287120060416704<=1000000000*((D.W_F:ℤ)-5242874)+2287638184*(D.n0:ℤ)+1143694591*(D.n1:ℤ)-
  1116588699*(D.n3:ℤ)-96826071*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x12 (D:ubN):Prop:=
 283735855652648<=1000000000*((D.W_F:ℤ)-5242874)+2223575869*(D.n0:ℤ)+1111642556*(D.n1:ℤ)-
  1079888166*(D.n3:ℤ)-108988003*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x13 (D:ubN):Prop:=
 285898798717905<=1000000000*((D.W_F:ℤ)-5242874)+2265362860*(D.n0:ℤ)+1132549388*(D.n1:ℤ)-
  1089772041*(D.n3:ℤ)-100966144*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x14 (D:ubN):Prop:=
 288124422947504<=1000000000*((D.W_F:ℤ)-5242874)+2306547202*(D.n0:ℤ)+1153151548*(D.n1:ℤ)-
  1167783513*(D.n3:ℤ)-93616072*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x15 (D:ubN):Prop:=
 288921964290625<=1000000000*((D.W_F:ℤ)-5242874)+2327496264*(D.n0:ℤ)+1163630087*(D.n1:ℤ)-
  1110853359*(D.n3:ℤ)-91277320*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x16 (D:ubN):Prop:=
 287886620410967<=1000000000*((D.W_F:ℤ)-5242874)+2301647400*(D.n0:ℤ)+1150702869*(D.n1:ℤ)-
  1101721729*(D.n3:ℤ)-94360119*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x17 (D:ubN):Prop:=
 288196010950366<=1000000000*((D.W_F:ℤ)-5242874)+2290423886*(D.n0:ℤ)+1145090550*(D.n1:ℤ)-
  1087308884*(D.n3:ℤ)-93630231*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear78x18 (D:ubN):Prop:=
 290249395553618<=1000000000*((D.W_F:ℤ)-5242874)+2262165050*(D.n0:ℤ)+1130956044*(D.n1:ℤ)-
  1058454749*(D.n3:ℤ)-90865110*((uby.denominator (D.gj 2)).natDegree:ℤ)
def rear77 (D:ubN):Prop:=
 281972894429<=1000000*((D.W_F:ℤ)-5242874)+2170494*(D.n0:ℤ)+1085083*(D.n1:ℤ)-
  1059403*(D.n3:ℤ)-116374*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAQ7 (D:ubN):Prop:=
 0<=1301961094-1*((D.W_F:ℤ)-5242874)-2330*(D.n0:ℤ)-2330*(D.n1:ℤ)-504*(D.n3:ℤ)-1674*(ucu.nativeExceptional D:ℤ)-2622*((uby.denominator (D.gj 2)).natDegree:ℤ) /\ 1<=-289093248142538+1000000000*((D.W_F:ℤ)-5242874)+2320632483*(D.n0:ℤ)+1160179016*(D.n1:ℤ)-1101088056*(D.n3:ℤ)+19823068*(ucu.nativeExceptional D:ℤ)-90825385*((uby.denominator (D.gj 2)).natDegree:ℤ)
def missSP52 (D:ubN):Prop:=
 (0≤(-737028925) + 1*((D.W_F:ℤ)-5242874) + 2308*(D.n0:ℤ) + 2308*(D.n1:ℤ) + 1974*(D.n3:ℤ) + 2252*(ucu.nativeExceptional D:ℤ) + 3137*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-883375587) + 3138*((D.W_F:ℤ)-5242874) + 334*(D.n3:ℤ) + 56*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-984715191) + 3138*((D.W_F:ℤ)-5242874) + 12552*(D.n0:ℤ) + 6276*(D.n1:ℤ) - 6276*(D.n3:ℤ) + 56*(ucu.nativeExceptional D:ℤ) ∨ 0≤272865180116445 - 1000000000*((D.W_F:ℤ)-5242874) - 1937956611*(D.n0:ℤ) - 968682090*(D.n1:ℤ) + 968515373*(D.n3:ℤ) - 45780*(ucu.nativeExceptional D:ℤ) + 167198447*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP94 (D:ubN):Prop:=
 (0≤(-889708496) + 1*((D.W_F:ℤ)-5242874) + 2196*(D.n0:ℤ) + 2196*(D.n1:ℤ) + 1818*(D.n3:ℤ) + 2142*(ucu.nativeExceptional D:ℤ) + 2837*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-920564899) + 2838*((D.W_F:ℤ)-5242874) + 378*(D.n3:ℤ) + 54*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-907132358) + 2838*((D.W_F:ℤ)-5242874) + 11352*(D.n0:ℤ) + 5676*(D.n1:ℤ) - 5676*(D.n3:ℤ) + 54*(ucu.nativeExceptional D:ℤ) ∨ 0≤273182177965843 - 1000000000*((D.W_F:ℤ)-5242874) - 1948137210*(D.n0:ℤ) - 973835150*(D.n1:ℤ) + 973754650*(D.n3:ℤ) - 206209*(ucu.nativeExceptional D:ℤ) + 165020481*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP99 (D:ubN):Prop:=
 (0≤(-745552568) + 1*((D.W_F:ℤ)-5242874) + 2262*(D.n0:ℤ) + 2262*(D.n1:ℤ) - 3872*(D.n3:ℤ) + 2202*(ucu.nativeExceptional D:ℤ) + 3056*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-865912090) + 3057*((D.W_F:ℤ)-5242874) + 6134*(D.n3:ℤ) + 60*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-961178661) + 3057*((D.W_F:ℤ)-5242874) + 12228*(D.n0:ℤ) + 6114*(D.n1:ℤ) - 6114*(D.n3:ℤ) + 60*(ucu.nativeExceptional D:ℤ) ∨ 0≤272879010551814 - 1000000000*((D.W_F:ℤ)-5242874) - 1938302296*(D.n0:ℤ) - 968853906*(D.n1:ℤ) + 1611685512*(D.n3:ℤ) - 57152*(ucu.nativeExceptional D:ℤ) + 167085351*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP142 (D:ubN):Prop:=
 (0≤(-393841012) + 1*((D.W_F:ℤ)-5242874) + 1924*(D.n0:ℤ) + 1924*(D.n1:ℤ) - 144*(D.n3:ℤ) + 1246*(ucu.nativeExceptional D:ℤ) + 2974*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-709841308) + 2975*((D.W_F:ℤ)-5242874) + 2068*(D.n3:ℤ) + 678*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-45563886) + 678*(ucu.nativeExceptional D:ℤ) ∨ 0≤290179073464007 - 1000000000*((D.W_F:ℤ)-5242874) - 2381167394*(D.n0:ℤ) - 1190472495*(D.n1:ℤ) + 1147164508*(D.n3:ℤ) - 14276105*(ucu.nativeExceptional D:ℤ) + 92866751*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8001 (D:ubN):Prop:=
 (0≤(-699658289) + 1*((D.W_F:ℤ)-5242874) + 2160*(D.n0:ℤ) + 2160*(D.n1:ℤ) + 922*(D.n3:ℤ) + 1736*(ucu.nativeExceptional D:ℤ) + 2879*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-991719926) + 2880*((D.W_F:ℤ)-5242874) + 1238*(D.n3:ℤ) + 424*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-81374888) + 424*(ucu.nativeExceptional D:ℤ) ∨ 0≤282182611553051 - 1000000000*((D.W_F:ℤ)-5242874) - 2201805155*(D.n0:ℤ) - 1100761714*(D.n1:ℤ) + 1077537377*(D.n3:ℤ) - 7593134*(ucu.nativeExceptional D:ℤ) + 115701896*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8002 (D:ubN):Prop:=
 (0≤(-758731775) + 1*((D.W_F:ℤ)-5242874) + 2328*(D.n0:ℤ) + 2328*(D.n1:ℤ) - 4108*(D.n3:ℤ) + 1794*(ucu.nativeExceptional D:ℤ) + 3058*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-1100821418) + 3059*((D.W_F:ℤ)-5242874) + 6436*(D.n3:ℤ) + 534*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-1004043859) + 3059*((D.W_F:ℤ)-5242874) + 12236*(D.n0:ℤ) + 6118*(D.n1:ℤ) - 6118*(D.n3:ℤ) + 534*(ucu.nativeExceptional D:ℤ) ∨ 0≤283613232831154 - 1000000000*((D.W_F:ℤ)-5242874) - 2225335316*(D.n0:ℤ) - 1112543184*(D.n1:ℤ) + 1353895201*(D.n3:ℤ) - 10124472*(ucu.nativeExceptional D:ℤ) + 109494285*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8003 (D:ubN):Prop:=
 (0≤(-609218621) + 1*((D.W_F:ℤ)-5242874) + 2166*(D.n0:ℤ) + 2166*(D.n1:ℤ) + 778*(D.n3:ℤ) + 1706*(ucu.nativeExceptional D:ℤ) + 3042*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-935686844) + 3043*((D.W_F:ℤ)-5242874) + 1388*(D.n3:ℤ) + 460*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-43324018) + 460*(ucu.nativeExceptional D:ℤ) ∨ 0≤283405077710431 - 1000000000*((D.W_F:ℤ)-5242874) - 2244095300*(D.n0:ℤ) - 1121918058*(D.n1:ℤ) + 1097955361*(D.n3:ℤ) - 7838969*(ucu.nativeExceptional D:ℤ) + 112148951*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8301 (D:ubN):Prop:=
 (0≤(-1042480000) + 4490*((D.W_F:ℤ)-5242874) + 4080*(D.n3:ℤ) + 1360*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-27289801) + 1360*(ucu.nativeExceptional D:ℤ) ∨ 0≤293546350456680 - 1000000000*((D.W_F:ℤ)-5242874) - 2429109673*(D.n0:ℤ) - 1214480979*(D.n1:ℤ) + 1151811473*(D.n3:ℤ) - 20798552*(ucu.nativeExceptional D:ℤ) + 82912118*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293522951684801 - 1000000000*((D.W_F:ℤ)-5242874) - 2429109673*(D.n0:ℤ) - 1214480979*(D.n1:ℤ) + 1151689960*(D.n3:ℤ) - 20660737*(ucu.nativeExceptional D:ℤ) + 82923760*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293507947476867 - 1000000000*((D.W_F:ℤ)-5242874) - 2429137935*(D.n0:ℤ) - 1214495109*(D.n1:ℤ) + 1151735087*(D.n3:ℤ) - 20650402*(ucu.nativeExceptional D:ℤ) + 82901448*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293546350456742 - 1000000000*((D.W_F:ℤ)-5242874) - 2429109673*(D.n0:ℤ) - 1214480979*(D.n1:ℤ) + 1151811473*(D.n3:ℤ) - 20798552*(ucu.nativeExceptional D:ℤ) + 82912118*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293522951684834 - 1000000000*((D.W_F:ℤ)-5242874) - 2429109673*(D.n0:ℤ) - 1214480979*(D.n1:ℤ) + 1151689960*(D.n3:ℤ) - 20660737*(ucu.nativeExceptional D:ℤ) + 82923760*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293507947476881 - 1000000000*((D.W_F:ℤ)-5242874) - 2429137935*(D.n0:ℤ) - 1214495109*(D.n1:ℤ) + 1151735087*(D.n3:ℤ) - 20650402*(ucu.nativeExceptional D:ℤ) + 82901448*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8302 (D:ubN):Prop:=
 (0≤(-830686415) + 4494*((D.W_F:ℤ)-5242874) + 3908*(D.n3:ℤ) + 1528*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-3145881) + 1528*(ucu.nativeExceptional D:ℤ) ∨ 0≤293545749878670 - 1000000000*((D.W_F:ℤ)-5242874) - 2429138954*(D.n0:ℤ) - 1214495690*(D.n1:ℤ) + 1151684960*(D.n3:ℤ) - 20214567*(ucu.nativeExceptional D:ℤ) + 82906527*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293523715381012 - 1000000000*((D.W_F:ℤ)-5242874) - 2429138954*(D.n0:ℤ) - 1214495690*(D.n1:ℤ) + 1151574354*(D.n3:ℤ) - 20063504*(ucu.nativeExceptional D:ℤ) + 82917489*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293509589423122 - 1000000000*((D.W_F:ℤ)-5242874) - 2429165562*(D.n0:ℤ) - 1214508994*(D.n1:ℤ) + 1151615554*(D.n3:ℤ) - 20052547*(ucu.nativeExceptional D:ℤ) + 82896482*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293545749878725 - 1000000000*((D.W_F:ℤ)-5242874) - 2429138954*(D.n0:ℤ) - 1214495690*(D.n1:ℤ) + 1151684960*(D.n3:ℤ) - 20214567*(ucu.nativeExceptional D:ℤ) + 82906527*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293523715381041 - 1000000000*((D.W_F:ℤ)-5242874) - 2429138954*(D.n0:ℤ) - 1214495690*(D.n1:ℤ) + 1151574354*(D.n3:ℤ) - 20063504*(ucu.nativeExceptional D:ℤ) + 82917489*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤293509589423134 - 1000000000*((D.W_F:ℤ)-5242874) - 2429165562*(D.n0:ℤ) - 1214508994*(D.n1:ℤ) + 1151615554*(D.n3:ℤ) - 20052547*(ucu.nativeExceptional D:ℤ) + 82896482*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8303 (D:ubN):Prop:=
 (0≤(-693514588) + 1*((D.W_F:ℤ)-5242874) + 2212*(D.n0:ℤ) + 2212*(D.n1:ℤ) + 1100*(D.n3:ℤ) + 1242*(ucu.nativeExceptional D:ℤ) + 3194*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-778760205) + 3195*((D.W_F:ℤ)-5242874) + 1112*(D.n3:ℤ) + 970*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-32322334) + 970*(ucu.nativeExceptional D:ℤ) ∨ 0≤294300266678048 - 1000000000*((D.W_F:ℤ)-5242874) - 2436725075*(D.n0:ℤ) - 1218275508*(D.n1:ℤ) + 1175886650*(D.n3:ℤ) - 22862907*(ucu.nativeExceptional D:ℤ) + 80658678*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP8304 (D:ubN):Prop:=
 (0≤(-723495080) + 1*((D.W_F:ℤ)-5242874) + 2238*(D.n0:ℤ) + 2238*(D.n1:ℤ) - 248*(D.n3:ℤ) + 1410*(ucu.nativeExceptional D:ℤ) + 3111*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-889670276) + 3112*((D.W_F:ℤ)-5242874) + 2486*(D.n3:ℤ) + 828*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-38953152) + 828*(ucu.nativeExceptional D:ℤ) ∨ 0≤290772972084797 - 1000000000*((D.W_F:ℤ)-5242874) - 2380813295*(D.n0:ℤ) - 1190308931*(D.n1:ℤ) + 1133307713*(D.n3:ℤ) - 18822168*(ucu.nativeExceptional D:ℤ) + 87946033*((uby.denominator (D.gj 2)).natDegree:ℤ))
def missSP441 (D:ubN):Prop:=
 (0≤(-532577018) + 1*((D.W_F:ℤ)-5242874) + 2142*(D.n0:ℤ) + 2142*(D.n1:ℤ) - 234*(D.n3:ℤ) + 1364*(ucu.nativeExceptional D:ℤ) + 3198*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨ 0≤(-789996119) + 3199*((D.W_F:ℤ)-5242874) + 2376*(D.n3:ℤ) + 778*(ucu.nativeExceptional D:ℤ) ∨ 0≤(-40722632) + 778*(ucu.nativeExceptional D:ℤ) ∨ 0≤290696091724604 - 1000000000*((D.W_F:ℤ)-5242874) - 2387232727*(D.n0:ℤ) - 1193518986*(D.n1:ℤ) + 1144477675*(D.n3:ℤ) - 16175625*(ucu.nativeExceptional D:ℤ) + 90266155*((uby.denominator (D.gj 2)).natDegree:ℤ))
def matchCompanion77x0 (D:ubN):Prop:=
 0<=574693067+(-1)*((D.W_F:ℤ)-5242874)+(-2122)*(D.n0:ℤ)+(-2122)*(D.n1:ℤ)+(-1952)*(D.n3:ℤ)+(-2074)*(ucu.nativeExceptional D:ℤ)+(-2973)*((uby.denominator (D.gj 2)).natDegree:ℤ) /\ 0<=-272311666211973+1000000000*((D.W_F:ℤ)-5242874)+1919898428*(D.n0:ℤ)+959314212*(D.n1:ℤ)+(-959276640)*(D.n3:ℤ)+(-599884)*(ucu.nativeExceptional D:ℤ)+(-171411608)*((uby.denominator (D.gj 2)).natDegree:ℤ)
def matchCompanion77x1 (D:ubN):Prop:=
 0<=526389123+(-1)*((D.W_F:ℤ)-5242874)+(-2090)*(D.n0:ℤ)+(-2090)*(D.n1:ℤ)+(-1928)*(D.n3:ℤ)+(-2040)*(ucu.nativeExceptional D:ℤ)+(-2963)*((uby.denominator (D.gj 2)).natDegree:ℤ) /\ 0<=-271779249370138+1000000000*((D.W_F:ℤ)-5242874)+1901719224*(D.n0:ℤ)+949727848*(D.n1:ℤ)+(-951163660)*(D.n3:ℤ)+(-1565815)*(ucu.nativeExceptional D:ℤ)+(-175321543)*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAQ6 (D:ubN):Prop:=
 0<=1242171020-1*((D.W_F:ℤ)-5242874)-2238*(D.n0:ℤ)-2238*(D.n1:ℤ)-530*(D.n3:ℤ)-1576*(ucu.nativeExceptional D:ℤ)-2510*((uby.denominator (D.gj 2)).natDegree:ℤ) /\ 1<=-288867340852783+1000000000*((D.W_F:ℤ)-5242874)+2312719386*(D.n0:ℤ)+1156215107*(D.n1:ℤ)-1097861693*(D.n3:ℤ)+19751674*(ucu.nativeExceptional D:ℤ)-91522917*((uby.denominator (D.gj 2)).natDegree:ℤ)
def u9r (D:ubN):Prop:=
 289807175297<=1000000*((D.W_F:ℤ)-5242874)+2308008*(D.n0:ℤ)+1153875*(D.n1:ℤ)-
  1087569*(D.n3:ℤ)-89769*((uby.denominator (D.gj 2)).natDegree:ℤ)
def uAC7 (D:ubN):Prop:=
 2388*((D.n0:ℤ)+(D.n1:ℤ))+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)<=620832000 /\
 284111000000<=1000000*((D.W_F:ℤ)-5242874)+2221727*(D.n0:ℤ)+1110712*(D.n1:ℤ)-
  1106960*(D.n3:ℤ)-110208*((uby.denominator (D.gj 2)).natDegree:ℤ)
def evenPrice75 (D:ubN):Prop:=
 2372*((D.n0:ℤ)+(D.n1:ℤ))+2770*((uby.denominator (D.gj 2)).natDegree:ℤ)<=567090294 /\
 (279314297785<=1000000*((D.W_F:ℤ)-5242874)+2110680*(D.n0:ℤ)+1055170*(D.n1:ℤ)-
  1040835*(D.n3:ℤ)-129311*((uby.denominator (D.gj 2)).natDegree:ℤ) \/
 279136519869<=1000000*((D.W_F:ℤ)-5242874)+2112604*(D.n0:ℤ)+1056116*(D.n1:ℤ)-
  1042144*(D.n3:ℤ)-129445*((uby.denominator (D.gj 2)).natDegree:ℤ))
def Line60 (D:ubN):Prop:=
 294641*1000000<=1000000*((D.W_F:ℤ)-5242874)+2377302*(D.n0:ℤ)+1188543*(D.n1:ℤ)-
  1089606*(D.n3:ℤ)-77161*((uby.denominator (D.gj 2)).natDegree:ℤ)
theorem uCDm {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)
  (On:rationalOdd (udN D)≠0) (nq:¬nqFourPrice76 D):
  279401*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((uby.denominator (D.gj 2)).natDegree:ℤ) \/
  291205*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let dc:=spatialDegree A.discriminant
 have bn:D.gj 1≠0:=fun z=> p0 (uAVd s z)
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  have w:(wY:ℤ)=1048575:=by decide
  unfold t;omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold a t;omega
 have hCap:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold h t;omega
 have ⟨Rn,Rlo⟩:=uAii s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 obtain ⟨fin10,fin2,fin3⟩:=uCDh A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap primitive width On
 have Pcap:2*dp<=a+h-d₁-1:=by
  have hh:=A.uAeb bn (A.P_ne_of_discriminant_ne cn)
  change 2*dp<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
  unfold a h;linarith only[hh]
 have Fcap:2*fo+1<=d₁:=u5M _ A.nextOdd_ne
 have Ccap:4*dc<=d₁+2*fo:=A.uBlw cn
 have companion:e<=φ+t-4\/e<=2*φ+2*ε-2:=by
  have rcap:=uAGm s r r2
  exact uAGp s q r qn uN qdeg rcap
 let bPol:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
 have cnPol:=nz _ (C_ne_zero.mpr ue4.2.1)
 have anPol:=nz _ D.ucc
 have relPol:E₀=Kd+bPol:=utn s p q r p2 q2 r2 R T norm
 have bdegPol:spatialDegree bPol=2*a+4*ρ:=by
  unfold bPol
  rw[uc8 (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
   uc8 cnPol (pow_ne_zero _ anPol),udA anPol,udA Rn,
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  push_cast;simp only[a,ρ,zero_add]
 have polar:e<=k\/e<=2*a+4*ρ:=by
  have hd:=ukm (relPol ▸ EN)
  rw[<- relPol,bdegPol] at hd
  exact le_max_iff.mp hd
 have plane:2*(dp+ρ)<=2*dy+t-4\/4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=
  A.uAec bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
 have zCap:((uby.denominator (D.gj 2)).natDegree:ℤ)<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.denominator (D.gj 2)≠0:=
   fun h=> D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold a
  omega
 have nq78:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-
     1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)<286427512232:=by
  unfold nqFourPrice76 at nq
  have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
  linarith only[lt_of_not_ge nq,en]
 have row:=uCDq (t:=t) (z:=((uby.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
  zCap (by simp[l]) gateI fin2 fin3 u1B nq78 aCap hCap (le_max_left 0 _) kcap phiCap fdeg (by unfold dy;positivity)
  Pcap Fcap Ccap Rlo fin10 companion polar (A.uBFg bn qn Rn p2 q2 width) plane
 exact row
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucP
open ucB ubl
open ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem uCrT {D:ubN} (S:ubh D) (n d:K[X])
  (dn:d≠0) (rep:planeValue S=planeMap n/planeMap d):
  (D.Az.card:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575)+
   ((D.a0+D.a1:ℕ):ℤ)+(u4v D n d).card:=by
 let diff:=d*D.P+n
 let low:=(Finset.univ:Finset I)\ugY D
 let highFits:=D.Az\low
 let good:=highFits\u4v D n d
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have df:diff≠0:=by
  intro z
  have nForm:n=d*D.P:=by
   unfold diff at z
   exact (eq_neg_of_add_eq_zero_right z).trans (CharTwo.neg_eq _)
  have vForm:planeValue S=planeMap D.P:=by
   rw[rep,nForm,map_mul]
   field_simp[nz _ dn]<;>ring
  let δ:=S.p.comp (X^2)
  have δn:δ≠0:=fun e=> S.hp ((uhb _).mp e)
  change planeMap S.R/planeMap δ=planeMap D.P at vForm
  have Ve:=(div_eq_iff (nz _ δn)).mp vForm
  apply S.UP_ne_zero
  change δ*D.P+S.R=0
  apply IsFractionRing.injective K[X] E
  rw[map_add,map_mul,map_zero,Ve]
  linear_combination CharTwo.two_eq_zero (R:=E)*planeMap δ*planeMap D.P
 have roots (i:I) (hi:i∈good):(X-C (BinaryIRSProfile.domain i))^1∣diff:=by
  obtain ⟨h,nMiss⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨fit,notLow⟩:=Finset.mem_sdiff.mp h
  have high:i∈ugY D:=by
   by_contra h
   exact notLow (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  have matched:n.eval (BinaryIRSProfile.domain i)=D.y i*d.eval (BinaryIRSProfile.domain i):=by
   by_contra neu
   exact nMiss (Finset.mem_filter.mpr ⟨high,neu⟩)
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  change diff.eval (BinaryIRSProfile.domain i)=0
  unfold diff
  rw[eval_add,eval_mul,D.hagree i fit,matched,mul_comm (d.eval (BinaryIRSProfile.domain i)),CharTwo.add_self_eq_zero]
 have rootCount:=utE good BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  diff df (fun _=> 1) roots
 simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
 have lowFits:(D.Az ∩ low).card<=D.a0+D.a1:=by
  have sub:D.Az ∩ low ⊆ (D.Az.filter fun i=> D.k i=0) ∪
    (D.Az.filter fun i=> D.k i=1):=by
   intro i hi
   obtain ⟨hit,lo⟩:=Finset.mem_inter.mp hi
   have small:D.k i<2:=by
    by_contra! h
    exact (Finset.mem_sdiff.mp lo).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   simp only[Finset.mem_union,Finset.mem_filter,hit,true_and]
   omega
  have card₀:(D.Az.filter fun i=> D.k i=0).card=D.a0:=by
   unfold ubN.a0
   congr 1
  have card₁:(D.Az.filter fun i=> D.k i=1).card=D.a1:=by
   unfold ubN.a1
   congr 1
  rw[<- card₀,<- card₁]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le
   (D.Az.filter fun i=> D.k i=0) (D.Az.filter fun i=> D.k i=1))
 have count₁:highFits.card+(D.Az ∩ low).card=D.Az.card:=
  Finset.card_sdiff_add_card_inter D.Az low
 have count₂:highFits.card<= good.card+(u4v D n d).card:=Finset.card_le_card_sdiff_add_card
 have vD:(n.natDegree:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575):=by
  by_cases nn:n=0
  .rw[nn,natDegree_zero];omega
  have g:=congrArg spatialDegree rep
  rw[ufz (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  omega
 have p:=(natDegree_add_le (d*D.P) n)
 have e:=natDegree_mul_le (p:=d) (q:=D.P)
 have cap:=D.hPdeg
 change D.P.natDegree<=1048575 at cap
 change diff.natDegree<= max (d*D.P).natDegree n.natDegree at p
 omega
theorem uCa3 {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)
  (gap:udD.G_val D.W_F D.k D.Az<83301) (few:D.Az.card<=1483004)
  (fine:D.W_F-5242874+2*(D.n0+D.n1)<430000 ∨ udD.G_val D.W_F D.k D.Az<54601)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (udN D))
  (nonflat:rationalDerivative ratioRoot≠0) (small: ∀ i,D.k i<=3):False:=by
 have On:rationalOdd (udN D)≠0:=by
  intro z
  rw[z,div_zero] at ratio
  have h:=sq_eq_zero_iff.mp ratio
  apply nonflat
  rw[h]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402:=by omega
 obtain ⟨data⟩:=uCaK S p0 bn width74 q r qn q2 r2 On ratioRoot ratio nonflat
 obtain ⟨n,d,dn,cop,rep⟩:=uASm (planeValue S)
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have centre:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mn)
  (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
 have cost:=uCaJ S q data bn qn p r n d dn cop rep p2 q2 r2 centre small
 have count:=uCrT S n d dn rep
 have fit:=D.hAz_card
 change 1476660<= D.Az.card at fit
 have lo:=D.hWF_lo
 change 5242875<= D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<531402 at width
 rw[gap_native] at gap fine
 have sum:=D.u9z
 obtain ⟨a0,a1,_,a3⟩:=D.a_le_n
 omega
theorem uCa5 {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (high:utS D)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)
  (gap:udD.G_val D.W_F D.k D.Az<83301) (few:D.Az.card<=1483004)
  (fine:D.W_F-5242874+2*(D.n0+D.n1)<430000 ∨ udD.G_val D.W_F D.k D.Az<54601)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (small: ∀ i,D.k i<=3):(∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r):=by
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402:=by omega
 rcases uCa2 S p0 bn high width74 p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
 .exact Or.inl sq
 .exact (uCa3 S p0 bn width gap few fine p q r qn p2 q2 r2 L eq nf small).elim
 .exact Or.inr data
theorem uCWN {u₀ u₁:I-> K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:LowRepresentative native) (geometry:ujF.Geometry f)
  (plane6410:f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<531402)
  (gap:udD.G_val f.WF f.k Az<83301) (window:ResidualWindow f)
  (gap49:430000<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
   udD.G_val f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44000-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-430000)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3))
  (S:ubh native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
  (cross:ubQ.upf native.D):
  let D:=native.D
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative /\
   ((∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r)):=by
 obtain ⟨high,width74⟩:=uAGn native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geometry
 specialize high cross
 have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<531402:=by
  have tight:=geometry.plane6408
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1]
  norm_num[wY]
  omega
 have gapD:udD.G_val native.D.W_F native.D.k native.D.Az<83301:=by
  rw[native.weight,native.orders,native.fitSet]
  exact gap
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN bn width74
 have fine:native.D.W_F-5242874+2*(native.D.n0+native.D.n1)<430000 ∨
     udD.G_val native.D.W_F native.D.k native.D.Az<54601:=by
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1,native.orders,native.fitSet]
  by_cases small:f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<430000
  .exact Or.inl small
  right
  specialize gap49 (by omega)
  clear * - gap49
  split at gap49 <;> omega
 exact ⟨p,q,r,qn,p2,q2,r2,uCa5 S p0 bn high width gapD low.shell fine p q r qn p2 q2 r2 low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 1950000
theorem uDeC [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (gate:StableGuard63 (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (base:Core48 (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) /\
  (Fits60 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) \/ T60.u9Z A B r):=by
 have no:¬terminalPrices (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
  rintro (t|t|t)
  .exact (not_le.mpr base.op3) t
  .exact (not_le.mpr base.op2) t
  exact (not_le.mpr base.op1) t
 have hs:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ):=by
  have h:=base.short39
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have ht:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ):=by
  have h:=base.tight42
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 obtain ⟨_,proof⟩:=(uBPA 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  free input zero nb hs ht gate e8gate).resolve_left no
 rcases proof with proof|route
 .simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at proof
  have fit:=uDeF base (uAig input zero) gate proof
  exact ⟨fit.uBPO base.uii.n3,.inl fit⟩
 have ws:=route.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 dsimp only at ws
 simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
 exact ⟨uBXe (P:=128) (by decide) (by unfold ube.ubf.uwV;decide) (uAig input zero) gate base.uii route.1 route.2.1 rfl ws,.inr route⟩
theorem uDeE [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (hp:T60.uoJ A B r)
  (gate:StableGuard63 (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (base:BareCore69 (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have pay:=hp 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 simp only[natDegree_one,Nat.cast_zero] at pay
 exact T60.MoveProof69.fit base gate pay
end ProximityPrize.SubmissionBinaryLower.ucl
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK ubY
open udD (G_val)
open ucg (count)
open ucP udR uby
open ujF ubQ ucB
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1950000
set_option maxRecDepth 12400
def PureSquarePricing:Prop:=
 ∀ {u₀ u₁:I-> K} {q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,
  ResidualWindow f->Geometry f->DerivativeGate f ->
  (f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401) ->
  ∀ (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<83301) ->
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d ->
    ∀ s:ubh d.D,s.P0=0→d.D.gj 1≠0 ->
     rationalDerivative (udN d.D)=0 -> upf d.D ->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den ->
     (denominator (d.D.gj 2)).natDegree=den.natDegree ->
     FamilyPayment u₀ u₁ q S P Az (uhT q)
open ubQ.ub2 udk uee uea
open ubY.ubh
private theorem uCGX (wf n m z v:ℕ)
  (part:n+m+z+v=2097152)
  (old: ¬7*wf+2097152+8<8*(z+2*v)+3*v+23*1048575):
  2097163+11*v<=7*(wf+1-5*1048575)+8*(n+m):=by omega
private theorem uCGZ {D:ubN} {s:ubh D} (ng: ¬ u1W s):
  ¬7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY:=by
 intro num
 exact ng (uCcx s (uCaD s num))
private theorem uCGY {D:ubN} {s:ubh D} (ng: ¬ u1W s):
  2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1):=
 uCGX _ _ _ _ _ D.n_sum_eq_N (uCGZ ng)
private theorem uCGa {D:ubN} (cross:upf D) {s:ubh D}
  (p0:s.P0≠0) (mid:D.gj 1≠0) (ng: ¬ u1W s)
  (wronskians:D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
    p^2=(D.gj 2*D.gj 0).derivative/\qWr^2=(D.gj 2*D.gj 1).derivative /\
    r^2=(D.gj 1*D.gj 0).derivative)
  (obj: ¬ ujH D) (sm:(tags47 D).card<=289412)
  (sh:1000*cost D+1300*(2*D.n0+D.n1)<=318958000+1197*D.n3)
  (sh41b:1000*cost D+1278*(2*D.n0+D.n1)<=317877000+1210*D.n3)
  (wr72:1000*cost D+1275*(2*D.n0+D.n1)<=317987000+1200*D.n3)
  (sh63:1000*cost D+1266*(2*D.n0+D.n1)<=318269000+1186*D.n3):uAYD s:=by
 obtain ⟨κ,kd,mh⟩:=u7l
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians mid
 obtain ⟨twin⟩:=twin47 cross s p Q r κ p0 p2 q2 r2 mid qn (by omega) (by omega) (by omega) mh kd
  (fun h=> ng ⟨κ,kd,mh,h⟩)
 exact ⟨twin,obj,uCGY ng,sh,mid,sh41b⟩
private theorem uCGM {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}
  (window:ResidualWindow f) (gates:Geometry f)
  (d:NativeAt f z P Az) (low:LowRepresentative d) (s:ubh d.D)
  (wronskians:d.D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
    p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative /\
    r^2=(d.D.gj 1*d.D.gj 0).derivative)
  (obj: ¬ ujH d.D) (cross:upf d.D):
  u1W s\/uAYD s:=by
 rcases gates.fourth d low.orderCap cross s with gate|⟨p0,_,mid,ng⟩
 .exact Or.inl gate
 .right
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have sh:1000*cost d.D+1300*(2*d.D.n0+d.D.n1)<=318958000+1197*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short39
   clear * - sh
   omega
  have sh41b:1000*cost d.D+1278*(2*d.D.n0+d.D.n1)<=317877000+1210*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short41b
   clear * - sh
   omega
  have wr72:1000*cost d.D+1275*(2*d.D.n0+d.D.n1)<=317987000+1200*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.wr72
   clear * - sh
   omega
  have sh63:1000*cost d.D+1266*(2*d.D.n0+d.D.n1)<=318269000+1186*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short63
   clear * - sh
   omega
  exact uCGa cross p0 mid ng wronskians obj (tags_small d low.orderCap window.charge) sh sh41b wr72 sh63
open ucg udj ujF ucu ucF in
private theorem uCiD {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (untame: ¬Tame47 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold Tame47 at untame
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at untame
 have row:295979*1000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)
   -1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=by omega
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  u51.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh2 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.Line60 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.Line60 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 rcases uAFH hq window plane tight42 native gap cap den red with paid|saved
 .exact paid
 have pass:=uAYl.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAYl.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem haRootPay76 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.haRootPrice76 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.haRootPrice76 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B76Ha.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B76Ha.ugZ hq f window cap (upper.trans (by decide)) (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem eighthPay76 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.eighthPrice76 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.eighthPrice76 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B76Eighth.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B76Eighth.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem eighthEFPay76 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.eighthEFPrice76 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.eighthEFPrice76 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71EF.cross_pass_tight76 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71EF.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh0 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uAYi d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAYi at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71EF.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71EF.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCiA {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uAZA d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAZA at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71QA.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71QA.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh4 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uADH d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uADH at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQf.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQf.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
open ucg udj ujF ucu ucF in
open ucg udj ujF ucu ucF in
private theorem uCh7 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uAQ7 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAQ7 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQ5.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQ5.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x52 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP52 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP52 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x52.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x52.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x94 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP94 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP94 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x94.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x94.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x99 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP99 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP99 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x99.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x99.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x142 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP142 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP142 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x142.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x142.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8001 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8001 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8001 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8001.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8001.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8002 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8002 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8002 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8002.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8002.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8003 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8003 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8003 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8003.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8003.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8301 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8301 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8301 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8301.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8301.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8302 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8302 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8302 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8302.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8302.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8303 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8303 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8303 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8303.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8303.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x8304 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP8304 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP8304 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x8304.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x8304.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem paySwift78x441 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.missSP441 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.missSP441 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Swift78x441.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Swift78x441.ugZ hq f window cap upper (by omega) den red S P Az native gap row pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payCompanion77x0 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.matchCompanion77x0 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.matchCompanion77x0 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Companion77x0.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Companion77x0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payCompanion77x1 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.matchCompanion77x1 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.matchCompanion77x1 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Companion77x1.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Companion77x1.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh6 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uAQ6 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAQ6 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<-uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQ4.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQ4.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem nqFourPay76 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.nqFourPrice76 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 by_cases hit:ujB.uAYi d.D
 .exact uCh0 hq window plane tight42 native gap d low den red stable hit
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAYi at hit
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at hit
 unfold ujB.nqFourPrice76 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQh.crossPassF76 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   hit row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQh.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh5 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uADI d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uADI at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQh.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQh.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh1 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uADB d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uADB at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQg.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQg.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x0 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x0 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x0 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x0.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x0.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x1 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x1 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x1 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x1.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x1.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x2 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x2 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x2 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x2.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x2.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x3 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x3 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x3 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x3.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x3.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x4 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x4 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x4 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x4.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x4.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x5 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x5 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x5 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x5.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x5.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x6 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x6 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x6 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x6.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x6.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x7 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x7 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x7 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x7.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x7.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x8 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x8 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x8 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x8.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x8.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x9 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x9 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x9 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x9.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x9.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x10 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x10 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x10 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x10.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x10.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x11 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x11 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x11 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x11.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x11.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x12 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x12 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x12 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x12.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x12.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x13 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x13 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x13 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x13.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x13.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x14 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x14 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x14 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x14.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x14.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x15 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x15 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x15 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x15.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x15.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x16 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x16 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x16 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x16.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x16.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x17 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x17 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x17 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x17.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x17.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear78x18 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear78x18 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear78x18 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RateCross78x18.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RateCross78x18.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem payRear77 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.rear77 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.rear77 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=RearPrice77.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  RearPrice77.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem evenPay75 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.evenPrice75 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.evenPrice75 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=Cross43.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  Cross43.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uCh8 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.u9r d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.u9r at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQi.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQi.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem nqNonflatPay76 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.nqNonflatPrice76 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.nqNonflatPrice76 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,<- ucu.uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAC3.crossPassF76 q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   (by unfold uAC3.affineWeight; linarith only[row.1])
   (by unfold uAC3.affineWeight; linarith only[row.2.1]) row.2.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAC3.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
open ucg udj ujF ucu ucF in
private theorem uChz {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K-> K[X]} {Az:K-> Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.uAC7 d.D):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.uAC7 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAC3.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 (by linarith only [row.2,en])
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAC3.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
section
open ubQ.ub2 udk uee uea
open ubY.ubh
local notation "Lx" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:Lx}
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X])
private theorem priceCore78 (obj:¬ujH D) : ((fun (x:ℕ→ℚ) (z:ℚ)=>x 20≤x 7) (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):=by
 have sub : ucl.urW D ⊆ (Finset.univ.filter fun i:BinaryIRSProfile.Index =>
   D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0) := by
  intro i hi
  have hi':=(Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.1,hi'.2.1⟩
 change ((ucl.urW D).card:ℚ) ≤ (ucu.nativeExceptional D:ℚ)
 unfold ucu.nativeExceptional
 exact_mod_cast Finset.card_le_card sub
private theorem priceWide78 (obj:¬ujH D) : ((fun (x:ℕ→ℚ) (z:ℚ)=>(0≤321323510+700*(x 1)+658*(x 4+x 5)+2110*(x 6)-2014*(x 7+x 6) ∨ 0≤(-1073354064)+700*(x 1)-2110*(x 6)+2672*(x 7+x 6) ∨ 0≤(-1023525965)+700*(x 1)+2800*(x 4+x 5)-4072*(x 6)+2672*(x 7+x 6) ∨ 0≤459886567588876-1000000000*(x 1)-1365497417*(x 4+x 5)+1699608650*(x 6)-558894241*(x 7+x 6))) (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):=by
 have ok : (0≤321323510+700*((D.W_F:ℤ)-5242874)+658*((D.n0:ℤ)+D.n1)+2110*(D.n3:ℤ)-2014*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤(-1073354064)+700*((D.W_F:ℤ)-5242874)-2110*(D.n3:ℤ)+2672*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤(-1023525965)+700*((D.W_F:ℤ)-5242874)+2800*((D.n0:ℤ)+D.n1)-4072*(D.n3:ℤ)+2672*((ucu.nativeExceptional D:ℤ)+D.n3) ∨ 0≤459886567588876-1000000000*((D.W_F:ℤ)-5242874)-1365497417*((D.n0:ℤ)+D.n1)+1699608650*(D.n3:ℤ)-558894241*((ucu.nativeExceptional D:ℤ)+D.n3)):=by
  by_contra miss
  apply obj
  unfold ujH
  iterate 12 right
  exact .inl (.inr miss)
 suffices ((fun x:ℕ→ℚ => (0≤321323510+700*(x 1)+658*(x 4+x 5)+2110*(x 6)-2014*(x 7+x 6) ∨ 0≤(-1073354064)+700*(x 1)-2110*(x 6)+2672*(x 7+x 6) ∨ 0≤(-1023525965)+700*(x 1)+2800*(x 4+x 5)-4072*(x 6)+2672*(x 7+x 6) ∨ 0≤459886567588876-1000000000*(x 1)-1365497417*(x 4+x 5)+1699608650*(x 6)-558894241*(x 7+x 6))) (ucl.terminalCoordinates A B r)) by exact this
 simp only [ucl.terminalCoordinates]
 simp only [ucu.nativeExceptional] at ok
 rcases ok with h|h|h|h
 .left
  exact_mod_cast h
 .right;left
  exact_mod_cast h
 .right;right;left
  exact_mod_cast h
 .right;right;right
  exact_mod_cast h
private theorem priceSmall78 (obj:¬ujH D) : ((fun (x:ℕ→ℚ) (z:ℚ)=>¬((x 20)+(x 5)≤80000) ∨ ¬((x 6)≤10000) ∨ ¬(1328*(x 20)+586*(x 25)≤90000000) ∨ ¬(0≤837152878-(x 1)-1459*z+1328*(x 20)-1342*(x 4)-1342*(x 5)+156*(x 6)-1342*(x 7)+586*(x 25)) ∨ ¬(0<(-290841694849505)+1000000000*(x 1)+2347598262*(x 4)+1173560531*(x 5)-1108896337*(x 6)+754*(x 7)-87196386*z+152512834*(x 20)+190897331*(x 25) ∧ 0<(-290851728508936)+1000000000*(x 1)+2347604063*(x 4)+1173566332*(x 5)-1108866505*(x 6)+6555*(x 7)-87198487*z+152397287*(x 20)+190926343*(x 25) ∧ 0<(-290860350371806)+1000000000*(x 1)+2347614777*(x 4)+1173574585*(x 5)-1108869503*(x 6)+12347*(x 7)-87194472*z+152391876*(x 20)+190924214*(x 25) ∧ 0<(-290841694849797)+1000000000*(x 1)+2347598262*(x 4)+1173560531*(x 5)-1108896337*(x 6)+754*(x 7)-87196386*z+152512834*(x 20)+190897331*(x 25) ∧ 0<(-290851728509234)+1000000000*(x 1)+2347604063*(x 4)+1173566332*(x 5)-1108866505*(x 6)+6555*(x 7)-87198487*z+152397287*(x 20)+190926343*(x 25) ∧ 0<(-290860350372110)+1000000000*(x 1)+2347614777*(x 4)+1173574585*(x 5)-1108869503*(x 6)+12347*(x 7)-87194472*z+152391876*(x 20)+190924214*(x 25))) (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):=by
 by_contra miss
 apply obj
 unfold ujH
 iterate 12 right
 right;right;right;left;right;right
 simp only [not_or,not_not] at miss
 obtain ⟨h1,h2,h3,h4,h5⟩:=miss
 simp only [ucl.terminalCoordinates] at h1 h2 h3 h4 h5
 unfold ucu.nativeExceptional
 refine ⟨?_,?_,?_,?_,?_⟩
 . exact_mod_cast h1
 . exact_mod_cast h2
 . exact_mod_cast h3
 . exact_mod_cast h4
 . obtain ⟨r0,r1,r2,r3,r4,r5⟩:=h5
   refine ⟨?_,?_,?_,?_,?_,?_⟩
   ·exact_mod_cast r0
   ·exact_mod_cast r1
   ·exact_mod_cast r2
   ·exact_mod_cast r3
   ·exact_mod_cast r4
   ·exact_mod_cast r5
end
theorem uCZs [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (price:ujy.uAQv (AlgebraicClosure K))
  (pureCase:PureSquarePricing):uAn8:=by
 intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
  wronskians den red stable clean middle outerReady
 have same:=stable z hz d
 by_cases hitNqFour76:ujB.nqFourPrice76 d.D
 .exact Or.inl (nqFourPay76 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitNqFour76)
 by_cases hitNqNonflat76:ujB.nqNonflatPrice76 d.D
 .exact Or.inl (nqNonflatPay76 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitNqNonflat76)
 by_cases hitHaRoot76:ujB.haRootPrice76 d.D
 .exact Or.inl (haRootPay76 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitHaRoot76)
 by_cases hitEighthEF76:ujB.eighthEFPrice76 d.D
 .exact Or.inl (eighthEFPay76 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitEighthEF76)
 by_cases hitEighth76:ujB.eighthPrice76 d.D
 .exact Or.inl (eighthPay76 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitEighth76)
 by_cases hit67:ujB.uAC7 d.D
 .exact Or.inl (uChz hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hit67)
 by_cases hitEF:ujB.uAYi d.D
 .exact Or.inl (uCh0 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitEF)
 by_cases hitQA:ujB.uAZA d.D
 .exact Or.inl (uCiA hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitQA)
 by_cases hitF68:ujB.uADH d.D
 .exact Or.inl (uCh4 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF68)
 by_cases hitF73:ujB.uADI d.D
 .exact Or.inl (uCh5 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF73)
 by_cases hitP6x7:ujB.uAQ7 d.D
 .exact Or.inl (uCh7 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitP6x7)
 by_cases hSP52:ujB.missSP52 d.D
 case neg => exact Or.inl (paySwift78x52 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP52)
 by_cases hSP94:ujB.missSP94 d.D
 case neg => exact Or.inl (paySwift78x94 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP94)
 by_cases hSP99:ujB.missSP99 d.D
 case neg => exact Or.inl (paySwift78x99 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP99)
 by_cases hSP142:ujB.missSP142 d.D
 case neg => exact Or.inl (paySwift78x142 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP142)
 by_cases hSP8001:ujB.missSP8001 d.D
 case neg => exact Or.inl (paySwift78x8001 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8001)
 by_cases hSP8002:ujB.missSP8002 d.D
 case neg => exact Or.inl (paySwift78x8002 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8002)
 by_cases hSP8003:ujB.missSP8003 d.D
 case neg => exact Or.inl (paySwift78x8003 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8003)
 by_cases hSP8301:ujB.missSP8301 d.D
 case neg => exact Or.inl (paySwift78x8301 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8301)
 by_cases hSP8302:ujB.missSP8302 d.D
 case neg => exact Or.inl (paySwift78x8302 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8302)
 by_cases hSP8303:ujB.missSP8303 d.D
 case neg => exact Or.inl (paySwift78x8303 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8303)
 by_cases hSP8304:ujB.missSP8304 d.D
 case neg => exact Or.inl (paySwift78x8304 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP8304)
 by_cases hSP441:ujB.missSP441 d.D
 case neg => exact Or.inl (paySwift78x441 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red same hSP441)
 by_cases hitCompanion77x0:ujB.matchCompanion77x0 d.D
 .exact Or.inl (payCompanion77x0 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitCompanion77x0)
 by_cases hitCompanion77x1:ujB.matchCompanion77x1 d.D
 .exact Or.inl (payCompanion77x1 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitCompanion77x1)
 by_cases hitP6x2:ujB.uAQ6 d.D
 .exact Or.inl (uCh6 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitP6x2)
 by_cases hitE73:ujB.uADB d.D
 .exact Or.inl (uCh1 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitE73)
 by_cases hitRear78x0:ujB.rear78x0 d.D
 .exact Or.inl (payRear78x0 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x0)
 by_cases hitRear78x1:ujB.rear78x1 d.D
 .exact Or.inl (payRear78x1 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x1)
 by_cases hitRear78x2:ujB.rear78x2 d.D
 .exact Or.inl (payRear78x2 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x2)
 by_cases hitRear78x3:ujB.rear78x3 d.D
 .exact Or.inl (payRear78x3 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x3)
 by_cases hitRear78x4:ujB.rear78x4 d.D
 .exact Or.inl (payRear78x4 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x4)
 by_cases hitRear78x5:ujB.rear78x5 d.D
 .exact Or.inl (payRear78x5 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x5)
 by_cases hitRear78x6:ujB.rear78x6 d.D
 .exact Or.inl (payRear78x6 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x6)
 by_cases hitRear78x7:ujB.rear78x7 d.D
 .exact Or.inl (payRear78x7 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x7)
 by_cases hitRear78x8:ujB.rear78x8 d.D
 .exact Or.inl (payRear78x8 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x8)
 by_cases hitRear78x9:ujB.rear78x9 d.D
 .exact Or.inl (payRear78x9 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x9)
 by_cases hitRear78x10:ujB.rear78x10 d.D
 .exact Or.inl (payRear78x10 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x10)
 by_cases hitRear78x11:ujB.rear78x11 d.D
 .exact Or.inl (payRear78x11 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x11)
 by_cases hitRear78x12:ujB.rear78x12 d.D
 .exact Or.inl (payRear78x12 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x12)
 by_cases hitRear78x13:ujB.rear78x13 d.D
 .exact Or.inl (payRear78x13 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x13)
 by_cases hitRear78x14:ujB.rear78x14 d.D
 .exact Or.inl (payRear78x14 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x14)
 by_cases hitRear78x15:ujB.rear78x15 d.D
 .exact Or.inl (payRear78x15 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x15)
 by_cases hitRear78x16:ujB.rear78x16 d.D
 .exact Or.inl (payRear78x16 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x16)
 by_cases hitRear78x17:ujB.rear78x17 d.D
 .exact Or.inl (payRear78x17 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x17)
 by_cases hitRear78x18:ujB.rear78x18 d.D
 .exact Or.inl (payRear78x18 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear78x18)
 by_cases hitRear77:ujB.rear77 d.D
 .exact Or.inl (payRear77 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitRear77)
 by_cases hitE75:ujB.evenPrice75 d.D
 .exact Or.inl (evenPay75 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitE75)
 by_cases hitPlus73:ujB.u9r d.D
 .exact Or.inl (uCh8 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitPlus73)
 have pay:=uChy hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same clean outerReady hz
 by_cases obj:ujH d.D
 .exact Or.inl (pay obj)
 have cross:upf d.D:=by
  have hw:5242874<=d.D.W_F:=by rw[d.weight];exact window.lower
  have rest:=(not_or.mp obj).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have rest:=(not_or.mp rest).2
  have a22:=(not_or.mp rest).1
  have ur:=Int.natCast_nonneg (ucl.urW d.D).card
  unfold upf
  have a3:=(not_or.mp (not_or.mp (not_or.mp (not_or.mp obj).2).2).2).1
  have en:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
  have ax:=(not_or.mp a22).1
  clear * - hw ax ur a3 en
  rw[← Int.ofNat_le,Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hw]
  push_cast
  linarith only[ax,a3,ur,en,Int.natCast_nonneg d.D.n0,Int.natCast_nonneg d.D.n3,
   Int.natCast_nonneg (uby.denominator (d.D.gj 2)).natDegree]
 rcases uCGM window gates d low s wronskians obj cross with ⟨κ,kd,mh,kill⟩|ab
 case inr=>
  rcases uCiC hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same s ab with yes|thin
  .exact Or.inl yes
  exact Or.inr (Or.inr thin)
 obtain ⟨R,T,normal⟩:=uA9i s κ kd mh kill
 by_cases middle0:d.D.gj 1=0
 .left;exact uCiE price hq window gates derivativeGate plane native gap hz d low s middle0 middle
   R T normal den red same
 by_cases pn:s.P0=0
 .left
  obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩:=
   uCWN d low gates (by omega) (gap z hz) window (fun h=> gap49 h z hz) s pn middle0 cross
  rcases branches with ⟨u,hu⟩|flatCase
  .exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
    (by rw[hu,uhJ]) cross den red same
  .obtain ⟨data⟩:=flatCase
   exact uCh3 hq window derivativeGate gates.short41b (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low s pn data
    ⟨middle0,qn,p2,q2,r2⟩ den red same (by
     intro alt
     apply obj
     unfold ujH
     right;right;right;right;right;left
     unfold ufn.J60.other ufn.betaWeight at alt
     exact le_trans alt (le_add_of_nonneg_right (by positivity)))
 obtain ⟨high,width⟩:=uAGn d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ gates
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians middle0
 by_cases square:rationalDerivative (udN d.D)=0
 .left
  obtain ⟨data⟩:=uCaM s pn (high cross) p Q r p2 q2 r2 square
  rcases uxZ.uCbi data pn middle0 qn p2 q2 r2
    low.orderCap (by
     have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
     rw[f.fw] at w
     change den.natDegree+4*1048575+(1048575-1)<= f.WF at w
     rw[same,d.weight]
     omega) d.primitiveFibre (by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     rw[d.weight,hs.1,hs.2.1]
     norm_num[wY]
     omega) (by rw[d.weight];exact window.weightCap) (lt_of_not_ge hitEF) with x|beta
  .exact pay x
  .exact uCiB hq window (Nat.le_of_lt_succ gates.plane6408) gates.short39 native gap d low den red same beta
 by_cases hit:ujB.Line60 d.D
 .exact Or.inl (uCh2 hq window (Nat.le_of_lt_succ gates.plane6408)
   gates.tight42 native gap d low den red same hit)
 by_cases tame:Tame47 d.D
 case neg=> exact Or.inl (uCiD hq window (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same tame)
 right;left
 refine ⟨?_,tame⟩
 let D:=d.D
 have On:rationalOdd (udN D)≠0:=by
  intro zero
  apply square
  change (rationalOdd (udN D))^2=0
  rw[zero,zero_pow (by decide:(2:ℕ)≠0)]
 have loD:5242874<= D.W_F:=by rw[show D.W_F=f.WF from d.weight];exact window.lower
 have gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ):=by
  have bound:=uCaZ d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ derivativeGate
  have asI:((1000*(D.W_F-5242874)+1360*(D.n0+D.n1):ℕ):ℤ)<334947001+1053*(D.n3:ℤ):=by exact_mod_cast bound
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
 have short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.short39
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.tight42
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have Tn:T≠0:=by
  intro zero
  have eq:=normal
  rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
  exact uCaL s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
 have flat:umN D Q=0:=by
  by_contra ne
  exact uCZ1 s pn middle0 p Q r qn p2 q2 r2 R T normal
   low.orderCap width gateI Tn ne
 by_cases qd:Q.derivative=0
 .exfalso;apply obj
  exact uCEK s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI short39
   low.orderCap d.primitiveFibre
 obtain ⟨A,_,first⟩:=uCZe s p Q p2 q2 On flat qd R T normal
 rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
 .exfalso;apply obj
  rcases ujB.uCDm A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
   low.orderCap d.primitiveFibre width On hitNqFour76 with paid|paid
  .unfold ujH
   iterate 9 right
   left
   iterate 2 right
   left
   exact le_trans paid (le_add_of_nonneg_right (by positivity))
  .unfold ujH
   iterate 9 right
   left
   iterate 6 right
   left
   exact le_trans paid (le_add_of_nonneg_right (by positivity))
 .have input:ucl.NativeInputs A r:=⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩
  have extra65:ucl.StableGuard63 (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
   constructor
   . have key:1000*((D.W_F:ℤ)-5242874)+1278*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317877000+1210*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short41b
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000*((D.W_F:ℤ)-5242874)+1275*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317987000+1200*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.wr72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000*((D.W_F:ℤ)-5242874)+1240*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318920000+1170*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.highPeak72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318269000+1186*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short63
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ)<283831000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 3 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-1123419*(D.n3:ℤ)-78860*((uby.denominator (D.gj 2)).natDegree:ℤ)<294240000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 4 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ)<291205000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 6 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have key:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-1098466*(D.n3:ℤ)-78933*((uby.denominator (D.gj 2)).natDegree:ℤ)<294297000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 11 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.uAC7 D at hit67
     unfold ujB.uAC7 at hit67
     rcases not_and_or.mp hit67 with h|h
     . left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
     . right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
   . change ¬ujB.uADH D at hitF68
     unfold ujB.uADH at hitF68
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF68)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.nqFourPrice76 D at hitNqFour76
     unfold ujB.nqFourPrice76 at hitNqFour76
     have key:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-
        1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)<286427512232:=by
      have strict:=lt_of_not_ge hitNqFour76
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      linarith only[strict,en]
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have ex8:ucl.uqt (ucl.terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
      by_contra h
      exact obj (uATH A B r h)
     unfold ucl.uqt at ex8
     have n8 : 0 <= ucl.terminalCoordinates A B r 20 := by
      simp only [ucl.terminalCoordinates]
      positivity
     linarith only [ex8.1,n8]
   . change ¬ujB.uADI D at hitF73
     unfold ujB.uADI at hitF73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF73)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.uADB D at hitE73
     unfold ujB.uADB at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp hitE73).1)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.uADB D at hitE73
     unfold ujB.uADB at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp hitE73).2)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x0 D at hitRear78x0
     unfold ujB.rear78x0 at hitRear78x0
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x0)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x1 D at hitRear78x1
     unfold ujB.rear78x1 at hitRear78x1
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x1)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x2 D at hitRear78x2
     unfold ujB.rear78x2 at hitRear78x2
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x2)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x3 D at hitRear78x3
     unfold ujB.rear78x3 at hitRear78x3
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x3)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x4 D at hitRear78x4
     unfold ujB.rear78x4 at hitRear78x4
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x4)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x5 D at hitRear78x5
     unfold ujB.rear78x5 at hitRear78x5
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x5)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x6 D at hitRear78x6
     unfold ujB.rear78x6 at hitRear78x6
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x6)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x7 D at hitRear78x7
     unfold ujB.rear78x7 at hitRear78x7
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x7)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x8 D at hitRear78x8
     unfold ujB.rear78x8 at hitRear78x8
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x8)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x9 D at hitRear78x9
     unfold ujB.rear78x9 at hitRear78x9
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x9)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x10 D at hitRear78x10
     unfold ujB.rear78x10 at hitRear78x10
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x10)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x11 D at hitRear78x11
     unfold ujB.rear78x11 at hitRear78x11
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x11)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x12 D at hitRear78x12
     unfold ujB.rear78x12 at hitRear78x12
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x12)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x13 D at hitRear78x13
     unfold ujB.rear78x13 at hitRear78x13
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x13)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x14 D at hitRear78x14
     unfold ujB.rear78x14 at hitRear78x14
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x14)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x15 D at hitRear78x15
     unfold ujB.rear78x15 at hitRear78x15
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x15)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x16 D at hitRear78x16
     unfold ujB.rear78x16 at hitRear78x16
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x16)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x17 D at hitRear78x17
     unfold ujB.rear78x17 at hitRear78x17
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x17)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear78x18 D at hitRear78x18
     unfold ujB.rear78x18 at hitRear78x18
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear78x18)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.rear77 D at hitRear77
     unfold ujB.rear77 at hitRear77
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear77)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.u9r D at hitPlus73
     unfold ujB.u9r at hitPlus73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitPlus73)
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . change ¬ujB.evenPrice75 D at hitE75
     unfold ujB.evenPrice75 at hitE75
     rcases not_and_or.mp hitE75 with h|h
     . left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
     . right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp h).1)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
   . change ¬ujB.evenPrice75 D at hitE75
     unfold ujB.evenPrice75 at hitE75
     rcases not_and_or.mp hitE75 with h|h
     . left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
     . right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp h).2)
       simp only[ucl.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
   . have key:10000*((D.W_F:ℤ)-5242874)+12712*(2*(D.n0:ℤ)+(D.n1:ℤ))<=3178094000+12117*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.shortK9
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   . have ha:=uqZ window
     rw[ucu.uss d] at ha
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hn:= (ucg.ueQ d cap).2.2.2
     change _+3*count f.k 3≤289412 at ha
     rw[←hn] at ha
     change ((ucu.nativeExceptional D:ℕ):ℚ)+3*(D.n3:ℚ)≤289412
     exact_mod_cast ha
   . have sub : ucl.uo7 D ⊆ ucl.urW D := by
      intro i hi
      have hi':=(Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.1,hi'.2.1,hi'.2.2.1⟩
     change ((ucl.uo7 D).card:ℚ) ≤ (ucl.urW D).card
     exact_mod_cast Finset.card_le_card sub
   . have hs : uiU.spots D ⊆ ((D.gj 2).map (algebraMap K (AlgebraicClosure K))).roots.toFinset :=
      Finset.filter_subset _ _
     have hd : (uiU.spots D).card ≤ (D.gj 2).natDegree :=
      (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
     change ((uiU.spots D).card:ℚ)≤((D.gj 2).natDegree:ℤ)
     exact_mod_cast hd
   .change 0≤((uiU.spots D).card:ℚ)
    positivity
   . exact priceCore78 A B r obj
   . exact priceWide78 A B r obj
   . exact priceSmall78 A B r obj
  obtain ⟨zero,base⟩:=(uDKf A B r input On gateI short39 extra65 (lt_of_not_ge hitEF) (lt_of_not_ge hitQA) tight42
   (by unfold ujB.rear77 at hitRear77;clear * - hitRear77;omega)
   (by unfold ujB.uADB at hitE73; clear * - hitE73;omega)
   (by unfold ujB.matchCompanion77x0 at hitCompanion77x0;clear * - hitCompanion77x0;omega)
   (by unfold ujB.matchCompanion77x1 at hitCompanion77x1;clear * - hitCompanion77x1;omega)
   (by unfold ujB.uAQ6 at hitP6x2;clear * - hitP6x2;omega)
   (by
     have ha:=uqZ window
     rw[ucu.uss d] at ha
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hn:=(ucg.ueQ d cap).2.2.2
     change _+3*count f.k 3≤289412 at ha
     rw[←hn] at ha
     have bound:(ucu.nativeExceptional d.D:ℤ)+3*(d.D.n3:ℤ)≤289412:=by exact_mod_cast ha
     linarith only[bound]) hSP52 hSP94 hSP99 hSP142 hSP441 hSP8001 hSP8002 hSP8003 hSP8301 hSP8302 hSP8303 hSP8304
   (by unfold ujB.uAQ7 at hitP6x7;clear * - hitP6x7;omega)
   (lt_of_not_ge hitEighth76) (lt_of_not_ge hitEighthEF76)
   (lt_of_not_ge hitNqFour76)
   (by unfold ujB.nqNonflatPrice76 at hitNqNonflat76; clear * - hitNqNonflat76; omega)
   (lt_of_not_ge hitHaRoot76)
   (by unfold ujB.u9r at hitPlus73;clear * - hitPlus73;omega)).resolve_left obj
  refine ⟨p,Q,r,R,T,A,B,input,On,gateI,short39,tight42,obj,zero,extra65,?_⟩
  rcases base with ⟨core,nb⟩|⟨bare,hp⟩
  .have fit:=ucl.uDeC input zero nb (by by_contra h;exact obj (uATH A B r h)) extra65 core
   exact ⟨fit.1,.inl ⟨fit.2,nb⟩⟩
  .exact ⟨ucl.uDeE hp extra65 bare,.inr hp⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubY ucP uby
open ubQ ucB
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
theorem uDAr:PureSquarePricing:=by
 intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat cross den red stable
 apply uCh9 hq window (Nat.le_of_lt_succ geom.plane6408) geom.short39 native gap d low den red stable
 exact uxZ.uDAn d low geom s p0 bn flat cross
theorem uCaX [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]
  (close:uAQj):JetStabilizedPricing:=⟨uCZs (ujy.uCRU _) uDAr,close⟩

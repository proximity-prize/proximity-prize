import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda ueS
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def famPure {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) : SqFam f where
  Fset := uns f
  S1 := uze f
  S2 := urV f
  S4 := uri f
  S14 := uy3 f
  eq_F := uAEW
  card_F := uBjK
  card_S14 := uD1k
  sdiff_S1 h₁ t := Finset.mem_sdiff.mpr ⟨h₁, t⟩
  mem_S2 h := let ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp h).2; ⟨kd, ex⟩
  mem_S14 h := (uir.mp (Finset.mem_inter.mp h).2).1
  van_S1 h := (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  van_S4 h := (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  tail1 height i hi := uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  tail2 height i hi := uxN f height i (Finset.mem_inter.mp hi).2
  tail4 height i hi := by
    have h2 := (Finset.mem_inter.mp hi).2
    obtain ⟨L, n, b, h⟩ := uACU f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L, n, b, h⟩
end ProximityPrize.SubmissionBinaryLower.ufn.SqCore
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 3022 7082 3023 =
 ![4570776,9208590048,0,9655892705286576,21887494789708346148,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 3022 7082 7083 =
 ![16842126,71209586938,0,74668569480275806,368039180397744401518,0,0,0]:=udB_m ufcPrefix (by decide +kernel)
private theorem ufc2:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=udB_t ufc1 (by decide +kernel)
theorem ufc:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 3021 7078 3022 =
 ![4567753,9199454542,0,9646313446650379,21858546270109758814,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 3021 7078 7078 =
 ![16822957,71082108154,0,74534898449430931,367130571536165253694,0,0,0]:=udB_m ufaPrefix (by decide +kernel)
private theorem ufa2:
 affineMoments 1048575 3021 7078 7079 =
 ![16825978,71103490792,0,74557319744510071,367289269462735406614,0,0,0]:=udB_s ufa1 (by decide +kernel)
private theorem ufa3:
 affineMoments 1048575 3021 7078 10099 =
 ![21389198,107999404592,4597442640,113245443367019991,682528126848633121039,41404318385772500665,39486282623420,6945583617500]:=udB_t ufa2 (by decide +kernel)
private theorem ufa4:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=udB_s ufa3 (by decide +kernel)
theorem ufa:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2263,3022,1015,393,38,7082,19170,20347275855,200371311,754244211,754371135,5939900000000000000,5559424,17094,241132,0,
  ⟨true,766,10762098773,121,158,428007,7873205341,18633206962,0,0⟩,⟨true,766,10762098773,121,158,428007,7873205341,33330898639,0,0⟩,
  21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505,
  21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941,
  4631445,78046195045,
  9654248422,26581913500506,9663641377,26613476393283,9673039616,26645065196154,9675601332,26656669769634,22078272002,74304303595121,22114161582,74462188097049,13789362368,41216151830488,13751194086,41070951191844,10036746473,27876830706478,10014903800,27799626685875,10024498250,27832183207725⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10594801800 3022 10589558925 3021 10940943799 (-2030) (-1244) 76 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4299990089455086406951) 16132571438705502 27911123782150920 13734052316253716 (-14436704183093842) (-435048348684100) 137730193041766 0 (-3444024658953557) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4301124027907699866981) 16132570647305139 27911470947393054 13734400176965536 (-14436036760597170) (-434699792893610) 137675406456304 0 (-3444194764443014) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4301539334287936397260) 16132400541815682 27911813917829674 13734743147402156 (-14435826585610394) (-434356822456990) 137662566183800 0 (-3443854384513146) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8599980173209218898846) 32265142856021805 55822247527296292 27468104614298362 (-28873408347046934) (-870096696791360) 275460385900904 0 (-6888049313340872) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8602248050114445818906) 32265141273221079 55822941857780560 27468800335722002 (-28872073502053590) (-869399585210380) 275350812729980 0 (-6888389524319786) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8603078662874918879464) 32264801062242165 55823627798653800 27469486276595242 (-28871653152080038) (-868713644337140) 275325132184972 0 (-6887708764460050) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1\/q=2) (t k e n m v z exc f refund:ℤ)
 (hn : 0 <= n)
 (hm : 0 <= m)
 (hv : 0 <= v)
 (nf : 0 <= f)
 (paid : 1076029767918+761999*z <= 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 <= e)
 (res : 10*k-2*e <= 8*t-2097176)
 (lower : exc-n <= k)
 (finite : 3*e <= 10*k+9*(n+m)+4*n-27*v)
 (joint : 3*e+2*z <= 11*k+8*(n+m)+8*n-27*v)
 (den : z <= k+2*n)
 (cross : 1000*t+1200*(n+m) <= 297500000+1090*v+68*z)
 (region : t+4*n+2*m-2*v <= 296160)
 (cash : 241132<=f \/ exc-z<=f)
 (degree : 1048576 <= 3*t+4*e-5*k \/ 80000 < e \/ t < 190000 \/ 275000 < t \/ k < -51000 \/ 25000 < k) :
 t <= 316550 /\
 v <= 17094 /\
 t+4*n+2*m-2*v-235920 <= 60240 /\
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 .   linarith only[hn,hm,apos,res,finite,joint,cross]
 .   linarith only[hm,apos,res,finite,joint,cross,region]
 .   linarith only[region]
 . rcases hq with rfl|rfl
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     . apply SqCore.aw2_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm10]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm11]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm12]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     . apply SqCore.aw2_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm20]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm21]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     . rw [SqCore.rawMargin_of_check _rm22]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5559424)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (threeCap:(three f).card<=17094)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<60241)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 60241 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card <= 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWLow
namespace ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ueS ucK
open ucF (cut)
open udH (diagonalTop)
open udj (three)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:
 affineMoments 1048575 2688 7124 2689 =
 ![3616705,6481135360,0,6795953269544320,13702340779718735200,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2688 7124 7125 =
 ![15542891,64996968078,0,68154176536008178,335263504489356748060,0,0,0]:=udB_m ufcPrefix (by decide +kernel)
private theorem ufc2:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=udB_t ufc1 (by decide +kernel)
theorem ufc:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 2687 7120 2688 =
 ![3614016,6473907328,0,6788374139503936,13681968078170183008,0,0,0]:=
 uel' (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2687 7120 7120 =
 ![15525016,64879496936,0,68030999263261232,334429190153085201848,0,0,0]:=udB_m ufaPrefix (by decide +kernel)
private theorem ufa2:
 affineMoments 1048575 2687 7120 7121 =
 ![15527703,64898628376,0,68051060009350591,334572022665241437928,0,0,0]:=udB_s ufa1 (by decide +kernel)
private theorem ufa3:
 affineMoments 1048575 2687 7120 9807 =
 ![19137687,93836860441,3235145985,98394960230223294,579332104935688938794,28711512697833855506,27381464575311,4347225162111]:=udB_t ufa2 (by decide +kernel)
private theorem ufa4:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=udB_s ufa3 (by decide +kernel)
theorem ufa:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2320,2688,929,386,23,7124,17876,18994355263,231857511,652059911,652172807,5939900000000000000,5556108,19350,241132,0,
  ⟨true,887,11255803146,108,137,428028,9106964062,20360670056,0,0⟩,⟨true,887,11255803146,108,137,428028,9106964062,36168942885,0,0⟩,
  19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096,
  19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080,
  3941747,61968596625,
  9300410567,24473600819654,9309331760,24502654814660,9318257960,24531732953420,9320950320,24543132405660,19850423320,63516495357056,19883559305,63656016119360,13151070635,37697599074162,13114623752,37563194530624,9527690788,25218890879490,9506866548,25147972944633,9515903155,25177585371796⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel),
  ubt.ubs' (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874<= f.WF) (height:mixed q f.F<=42*q) (cap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10288617900 2688 10283375025 2687 10748582015 (-1858) (-1086) 46 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3368586926218611561276) 12478825220604768 23186499628431306 11545723500982026 (-11835164924523834) (-88522946846064) 71709044949368 0 (-2355649610968192) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3369345108140396027940) 12478824512510312 23186747429947962 11545971963037482 (-11834651405155754) (-88273824622326) 71680645390984 0 (-2355769311469056) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3369657691023111028964) 12478704812009448 23186995786697274 11546220319786794 (-11834506240769450) (-88025467873014) 71674496623240 0 (-2355529776798464) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6737173847271257871374) 24957650422071848 46372999221303618 23091446984257458 (-23670329830897116) (-177045893556336) 143418089788750 0 (-4711299218323712) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6738690211114826804702) 24957649005882936 46373494824336930 23091943908368370 (-23669302792160956) (-176547649108860) 143361290671982 0 (-4711538619325440) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6739315376880256806750) 24957409604881208 46373991537835554 23092440621866994 (-23669012463388348) (-176050935610236) 143348993136494 0 (-4711059549984256) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1\/q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 <= m)
 (hv : 0 <= v)
 (sz : 0 <= z)
 (nn : 0 <= exc)
 (nf : 0 <= f)
 (short41b : 1000*t+1278*(2*n+m) <= 317310000+1210*v)
 (paid : 1076029767918+761999*z <= 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 <= e)
 (res : 10*k-2*e <= 8*t-2097176)
 (lower : exc-n <= k)
 (finite : 3*e <= 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e <= 11*k+6*(n+m)+8*n-27*v)
 (joint : 3*e+2*z <= 11*k+8*(n+m)+8*n-27*v)
 (den : z <= k+2*n)
 (cross : 1000*t+1200*(n+m) <= 297500000+1090*v+68*z)
 (region : 296160 <= t+4*n+2*m-2*v)
 (cash : 241132<=f \/ exc-z<=f)
 (degree : 1048576 <= 3*t+4*e-5*k \/ 80000 < e \/ t < 190000 \/ 275000 < t \/ k < -51000 \/ 25000 < k) :
 t <= 313234 /\
 v <= 19350 /\
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 .   linarith only[hm,apos,res,joint,den,cross,region]
 .   linarith only[hm,short41b,apos,res,finite,joint,cross]
 . rcases hq with rfl|rfl
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . rw [SqCore.rawMargin_of_check _rm10]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . rw [SqCore.rawMargin_of_check _rm20]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with full|feeLower
       . linarith only[hm,hv,sz,nn,paid,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5556108)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=285945)
  (threeCap:(three f).card<=19350)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 82131 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card <= 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh

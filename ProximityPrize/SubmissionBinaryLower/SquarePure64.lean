import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.SqCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted ucZ udR uzs uld ubi ubw ucq ucz uck uf8 ucK udC ueF uby uda ueS
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def famPure {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : SqFam f where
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 3022 7082 7083 =
 ![16842126,71209586938,0,74668569480275806,368039180397744401518,0,0,0]:=by
 apply udB 1048575 3022 7082 3023 2030 0 3022 0 3023 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=by
 apply udB 1048575 3022 7082 7083 1511 1 3021 2 3021 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 3022 7082 10105 =
 ![21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 3021 7078 3022 =
 ![4567753,9199454542,0,9646313446650379,21858546270109758814,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 3021 7078 7078 =
 ![16822957,71082108154,0,74534898449430931,367130571536165253694,0,0,0]:=by
 apply udB 1048575 3021 7078 3022 2028 0 3021 0 3022 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 3021 7078 7079 =
 ![16825978,71103490792,0,74557319744510071,367289269462735406614,0,0,0]:=by
 rw[show (7079:ℕ)=7078+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 3021 7078 10099 =
 ![21389198,107999404592,4597442640,113245443367019991,682528126848633121039,41404318385772500665,39486282623420,6945583617500]:=by
 apply udB 1048575 3021 7078 7079 1510 1 3021 2 3019 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=by
 rw[show (10100:ℕ)=10099+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 3021 7078 10100 =
 ![21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2263,3022,1015,393,38,7082,19170,20347637935,199646031,757118702,757245626,5939900000000000000,5559424,17094,241132,0,
  ⟨true,764,11035995813,118,158,428087,7843313010,18877211671,0,0⟩,⟨true,764,11035995813,118,158,428087,7843313010,33833854222,0,0⟩,
  21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505,
  21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941,
  4631445,78046195045,
  9654248422,26581913500506,9663641377,26613476393283,9673039616,26645065196154,9675601332,26656669769634,22078272002,74304303595121,22114161582,74462188097049,13789362368,41216151830488,13751194086,41070951191844,10036746473,27876830706478,10014903800,27799626685875,10024498250,27832183207725⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10594801800 3022 10589558925 3021 10941305879 (-2030) (-1244) 76 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4311122503372646842807) 16194054498728211 28017495896826988 13786394124087086 (-14491724096702092) (-436706470072540) 138255155584114 0 (-3457150280486379) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4312256155275016867797) 16194053707327848 28017843062069122 13786741984798906 (-14491056674205420) (-436357914282050) 138200368998652 0 (-3457320385975836) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4312671522829014822396) 16193883601838391 28018186032505742 13787084955235526 (-14490846499218644) (-436014943845430) 138187528726148 0 (-3456980006045968) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8622245001051280482078) 32388108976067223 56034991756648428 27572788229965102 (-28983448174263434) (-873412939568240) 276510310985600 0 (-6914300556406516) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8624512304856020532058) 32388107393266497 56035686087132696 27573483951388742 (-28982113329270090) (-872715827987260) 276400737814676 0 (-6914640767385430) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8625343039964016441256) 32387767182287583 56036372028005936 27574169892261982 (-28981692979296538) (-872029887114020) 276375057269668 0 (-6913960007525694) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hn : 0 ≤ n)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (nf : 0 ≤ f)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : t+4*n+2*m-2*v ≤ 296160)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 74500 < e ∨ t < 194500 ∨ 275000 < t ∨ k < -45000 ∨ 23100 < k) :
 t ≤ 316550 ∧
 v ≤ 17094 ∧
 t+4*n+2*m-2*v-236160 ≤ 60000 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 ·   linarith only[hn,hm,apos,res,finite,joint,cross]
 ·   linarith only[hm,apos,res,finite,joint,cross,region]
 ·   linarith only[region]
 · rcases hq with rfl|rfl
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · apply SqCore.aw2_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm10]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm11]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm12]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · apply SqCore.aw2_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm20]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm21]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm22]
       linarith only[hm,hv,nf,paid,res,lower,joint,den,region]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5559424)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (threeCap:(three f).card≤17094)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<60001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 60001 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:
 affineMoments 1048575 2688 7124 7125 =
 ![15542891,64996968078,0,68154176536008178,335263504489356748060,0,0,0]:=by
 apply udB 1048575 2688 7124 2689 2218 0 2688 0 2689 0 0 (by decide) _ _ ufcPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=by
 apply udB 1048575 2688 7124 7125 1344 1 2687 2 2687 2 (-2) (by decide) _ _ ufc1
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:
 affineMoments 1048575 2688 7124 9813 =
 ![19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096]:=
 ufc2
private theorem ufaPrefix:
 affineMoments 1048575 2687 7120 2688 =
 ![3614016,6473907328,0,6788374139503936,13681968078170183008,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:
 affineMoments 1048575 2687 7120 7120 =
 ![15525016,64879496936,0,68030999263261232,334429190153085201848,0,0,0]:=by
 apply udB 1048575 2687 7120 2688 2216 0 2687 0 2688 0 0 (by decide) _ _ ufaPrefix
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:
 affineMoments 1048575 2687 7120 7121 =
 ![15527703,64898628376,0,68051060009350591,334572022665241437928,0,0,0]:=by
 rw[show (7121:ℕ)=7120+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:
 affineMoments 1048575 2687 7120 9807 =
 ![19137687,93836860441,3235145985,98394960230223294,579332104935688938794,28711512697833855506,27381464575311,4347225162111]:=by
 apply udB 1048575 2687 7120 7121 1343 1 2687 2 2685 2 (-2) (by decide) _ _ ufa2
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro i hi
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa4:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=by
 rw[show (9808:ℕ)=9807+1 by decide,momentsNext,ufa3]
 decide +kernel
theorem ufa:
 affineMoments 1048575 2687 7120 9808 =
 ![19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080]:=
 ufa4
private abbrev cfg : SqCore.Cfg :=
 ⟨2320,2688,927,386,23,7124,17876,18994611435,229626471,658504280,658617176,5939900000000000000,5556108,19201,241132,0,
  ⟨true,878,10663539623,114,139,428106,9017875212,19679317683,0,0⟩,⟨true,878,10663539623,114,139,428106,9017875212,34850782564,0,0⟩,
  19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096,
  19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080,
  3935115,61861035534,
  9300410567,24473600819654,9309331760,24502654814660,9318257960,24531732953420,9320950320,24543132405660,19822746101,63403220587400,19855852968,63542559525312,13151070635,37697599074162,13114623752,37563194530624,9527690788,25218890879490,9506866548,25147972944633,9515903155,25177585371796⟩
private theorem cert : SqCore.Cert cfg :=
 ⟨ufc,ufa,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel),
  ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) (uns f).card (uri f).card tau
abbrev NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.NativeSurplus f (SqCore.famPure f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=
 SqCore.uzX cert hq f (SqCore.famPure f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem _aw : cfg.checkAW 10288617900 2688 10283375025 2687 10740564607 (-1854) (-1082) 46 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3397508944952861636294) 12602155543883640 23415654871382460 11659831290797580 (-11952133814819154) (-89398076254944) 72417835318202 0 (-2378931002412160) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3398265742219829777326) 12602154835789184 23415902137978350 11660079217932270 (-11951620830371840) (-89149488951972) 72389435759818 0 (-2379050702913024) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3398577253424725193838) 12602035135288320 23416149960052206 11660327040006126 (-11951476200660992) (-88901666878116) 72383286992074 0 (-2378811168242432) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-6795017884746393221410) 25204311068629592 46831309707205926 23319662563888566 (-23904267611487756) (-178796152374096) 144835670526418 0 (-4757862001211648) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-6796531479280329503474) 25204309652440680 46831804240397706 23320158418157946 (-23903241642593128) (-178298977768152) 144778871409650 0 (-4758101402213376) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-6797154501690120336498) 25204070251438952 46832299884545418 23320654062305658 (-23902952383171432) (-177803333620440) 144766573874162 0 (-4757622332872192) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 316745000+1210*v)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : 296160 ≤ t+4*n+2*m-2*v)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 74500 < e ∨ t < 194500 ∨ 275000 < t ∨ k < -45000 ∨ 23100 < k) :
 t ≤ 313234 ∧
 v ≤ 19201 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 ·   linarith only[hm,apos,res,joint,den,cross,region]
 ·   linarith only[hm,short41b,apos,res,finite,joint,cross]
 · rcases hq with rfl|rfl
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · rw [SqCore.rawMargin_of_check _rm10]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     · rw [SqCore.rawMargin_of_check _rm20]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with full|feeLower
       · linarith only[hm,hv,sz,nn,paid,region,full]
       · rcases degree with d0|d1|d2|d3|d4|d5
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
         · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556108)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤282504)
  (threeCap:(three f).card≤19201)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 81301 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh


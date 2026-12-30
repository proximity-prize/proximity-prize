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
 ⟨2247,3022,1027,355,14,7082,19170,20286787175,191986045,934909364,935036288,5939900000000000000,5559424,17094,241132,0,
  ⟨true,618,10819626599,120,192,427893,6352008876,17169538323,0,0⟩,⟨true,618,10819626599,120,192,427893,6352008876,31164159478,0,0⟩,
  21408368,108149724685,4602011903,113403065218880278,683824067919423233057,41467188700881960835,39546240498551,6954792201505,
  21389199,107999414691,4597445661,113245453956575895,682528233792558195535,41404350376820886649,39486313132499,6945592743941,
  4706741,79264547063,
  9504678950,26080420530390,9513987497,26111570604231,9523301312,26142746383278,9525826940,26154160538086,22017379712,74045183806953,22053206824,74202665786177,13173496670,38948685751456,13136385600,38809277061750,9656805613,26593494166148,9635478360,26518865393925,9644860750,26550376504995⟩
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
private theorem _aw : cfg.checkAW 10594801800 3022 10589558925 3021 10943660247 (-2054) (-1344) 28 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-5331574133509910796055) 19996854348587949 34258092355737268 16843009065678562 (-17686118702847416) (-562224070773596) 66249372241234 0 (-4268985468518583) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-5332731784797600694517) 19996853557187586 34258443940269614 16843361339433218 (-17685472592294652) (-561871108186462) 66229899789844 0 (-4269155574008040) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-5333147550124318316188) 19996683451698129 34258790965529130 16843708364692734 (-17685245522212476) (-561524082926946) 66225169163132 0 (-4268815194078172) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-10663148261317134737054) 39993708675786699 68516184674831212 33686018113341430 (-35372237386777262) (-1124448140945792) 132498744411600 0 (-8537970932470924) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-10665463563892514533978) 39993707092985973 68516887843895904 33686722660850742 (-35370945165671734) (-1123742215771524) 132459799508820 0 (-8538311143449838) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-10666295094545949777320) 39993366882007059 68517581894414936 33687416711369774 (-35370491025507382) (-1123048165252492) 132450338255396 0 (-8537630383590102) = true := by decide +kernel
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
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 316550 ∧
 v ≤ 17094 ∧
 t+4*n+2*m-2*v-235680 ≤ 60480 ∧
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
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
     · rw [SqCore.rawMargin_of_check _rm11]
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
     · rw [SqCore.rawMargin_of_check _rm12]
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
   · unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     · apply SqCore.aw1_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · apply SqCore.aw2_of_check _aw
       linarith only[hn,hm,hv,nf,res,lower,joint,den,region]
     · rw [SqCore.rawMargin_of_check _rm20]
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
     · rw [SqCore.rawMargin_of_check _rm21]
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
     · rw [SqCore.rawMargin_of_check _rm22]
       linarith only[hm,hv,nf,res,lower,joint,den,paid,region]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5559424)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (threeCap:(three f).card≤17094)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<60481)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 60481 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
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
 ⟨2320,2688,929,386,23,7124,17876,18994004135,234871659,764615384,764728280,5939900000000000000,5556108,19376,241132,0,
  ⟨true,756,10853660380,112,159,427926,7766626933,18618190161,0,0⟩,⟨true,756,10853660380,112,159,427926,7766626933,33354151660,0,0⟩,
  19155563,93972404750,3238761344,98537088570441906,580470254540810951100,28758884718148324768,27426642106752,4353706292096,
  19137688,93836870248,3235148672,98394970513595632,579332205784721457560,28711540329255327712,27381490926720,4347232382080,
  3941747,61968596625,
  9300410567,24473600819654,9309331760,24502654814660,9318257960,24531732953420,9320950320,24543132405660,19850423320,63516495357056,19883559305,63656016119360,13151070635,37697599074162,13114623752,37563194530624,9527690788,25218890879490,9506866548,25147972944633,9515903155,25177585371796⟩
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
private theorem _aw : cfg.checkAW 10288617900 2688 10283375025 2687 10748210815 (-1858) (-1086) 46 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3955117949778208944070) 14632876745571192 27188859017505468 13538697563870988 (-13878108890094930) (-103807079635680) 84088571202746 0 (-2762275616722048) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3955876394544655477934) 14632876037476736 27189106819022124 13538946025926444 (-13877595370726850) (-103557957411942) 84060171644362 0 (-2762395317222912) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3956188927809488162158) 14632756336975872 27189355175771436 13539194382675756 (-13877450206340546) (-103309600662630) 84054022876618 0 (-2762155782552320) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7910235894383817436962) 29265753472004696 54377717999451942 27077395110035382 (-27756217762039308) (-207614159135568) 168177142295506 0 (-5524551229831424) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7911752783916710504690) 29265752055815784 54378213602485254 27077892034146294 (-27755190723303148) (-207115914688092) 168120343178738 0 (-5524790630833152) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7912377850446375873138) 29265512654814056 54378710315983878 27078388747644918 (-27754900394530540) (-206619201189468) 168108045643250 0 (-5524311561491968) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 317867000+1210*v)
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
 (fc : f≤exc+m)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 313234 ∧
 v ≤ 19376 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 have feeLower:exc-z≤f:=by
  rcases cash with full|h
  · linarith only[hm,hv,res,lower,finite,joint,cross,fc,short41b,full]
  · exact h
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
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm11]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm12]
       rcases degree with d0|d1|d2|d3|d4|d5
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
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm21]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     · rw [SqCore.rawMargin_of_check _rm22]
       rcases degree with d0|d1|d2|d3|d4|d5
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d0]
       · linarith only[hv,res,lower,finite,parity,joint,region,feeLower,d1]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d2]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
       · linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
       · linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556108)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤289395)
  (threeCap:(three f).card≤19376)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 83001 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh


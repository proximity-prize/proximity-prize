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
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:affineMoments 1048575 3272 6582 3273 = ![5357901,11687368048,0,12255076107247576,30077020536212363398,0,0,0]:=uel' (by decide +kernel)
private theorem ufcMid:affineMoments 1048575 3272 6582 6583 = ![16189876,65061925688,0,68222285166207056,316225521317919266018,0,0,0]:=udB_m ufcPrefix (by decide +kernel)
theorem ufc:affineMoments 1048575 3272 6582 9855 = ![21542868,106136326560,5841007528,111291863383904028,650044071966603138932,50334586819802403210,48002862125176,9557350575880]:=udB_t ufcMid (by decide +kernel)
private theorem ufaPrefix:affineMoments 1048575 3271 6578 3271 = ![5351356,11665956080,0,12232624063607960,30003568672014423890,0,0,0]:=uel' (by decide +kernel)
private theorem ufaMid:affineMoments 1048575 3271 6578 6579 = ![16173478,64959495042,0,68114878983811696,315543853148949961864,0,0,0]:=udB_m ufaPrefix (by decide +kernel)
private theorem ufaTail:affineMoments 1048575 3271 6578 9849 = ![21523198,105985604467,5835651265,111133820008174991,648783335066392308164,50260887859180591790,47932577235545,9545663214375]:=udB_t ufaMid (by decide +kernel)
theorem ufa:affineMoments 1048575 3271 6578 9850 = ![21523199,105985614316,5835654536,111133830335586895,648783436781072150660,50260921640144929774,47932609451624,9545673913816]:=udB_s ufaTail (by decide +kernel)
private abbrev cfg : SqCore.Cfg :=
 ⟨2075,3272,1197,197,158,6582,19670,20970965371,313352271,505298392,505435816,5939900000000000000,5559424,18090,241132,0,
  ⟨true,1143,10324053449,130,112,427973,11750620216,22072576513,0,0⟩,⟨true,1143,10324053449,130,112,427973,11750620216,38270931492,0,0⟩,
  21542868,106136326560,5841007528,111291863383904028,650044071966603138932,50334586819802403210,48002862125176,9557350575880,
  21523199,105985614316,5835654536,111133830335586895,648783436781072150660,50260921640144929774,47932609451624,9545673913816,
  5394879,93676762347,
  8518548496,23527504347014,8527484325,23557127032875,8536425500,23586775093525,8538579350,23596800547325,23326564075,81044865828440,23364026840,81214086417686,10405975840,29951392444936,10373368820,29834419075975,10019446437,28610405834934,9997360872,28530921350406,10007153772,28564713536898⟩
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
private theorem _aw : cfg.checkAW 10332658050 3272 10327415175 3271 11148720887 (-2394) (-2000) 316 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-2861818569911523993536) 10875531773688896 17341763708807936 8305900376277436 (-9518080118013370) (-724560356638146) 287180809945310 0 (-2704817180940984) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-2863415759108691450630) 10875530977330533 17342257948403976 8306395277520426 (-9517408047027988) (-724064794143810) 286902168872932 0 (-2705033100158816) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-2864030308006494229986) 10875315058112701 17342732105729352 8306869434845802 (-9517011925619988) (-723590636818434) 286839581690468 0 (-2704601063662448) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-5723637134159602066962) 21751063525854593 34683527383295870 16611800736117220 (-19036160217189988) (-1449120711842286) 574361619322136 0 (-5409634356528976) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-5726831512553936981150) 21751061933137867 34684515862487950 16612790538603200 (-19034816075219224) (-1448129586853614) 573804337177380 0 (-5410066194964640) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-5728060610349542539862) 21750630094702203 34685464177138702 16613738853253952 (-19034023832403224) (-1447181272202862) 573679162812452 0 (-5409202121971904) = true := by decide +kernel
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
 (region : t+4*n+2*m-2*v <= 308160)
 (cash : 241132<=f \/ exc-z<=f)
 (degree : 1048576 <= 3*t+4*e-5*k \/ 80000 < e \/ t < 190000 \/ 275000 < t \/ k < -51000 \/ 25000 < k) :
 t <= 316550 /\
 v <= 18090 /\
 t+4*n+2*m-2*v-235680 <= 72480 /\
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 .   linarith only[hn,hm,apos,res,finite,joint,cross]
 .   linarith only[hm,apos,res,finite,joint,cross,region]
 .   linarith only[region]
 . rcases hq with rfl|rfl
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,region]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,region]
     . rw [SqCore.rawMargin_of_check _rm10]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,region]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,region]
     . rw [SqCore.rawMargin_of_check _rm20]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
     . rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with full|feeLower
       . linarith only[hm,hv,paid,res,lower,joint,den,region,full]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d0]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,region,feeLower,d4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,d5]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5559424)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (threeCap:(three f).card<=18090)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72481)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 72481 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card <= 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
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
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcPrefix:affineMoments 1048575 2667 7179 2668 = ![3560446,6330472988,0,6637972548155606,13279264082585289803,0,0,0]:=uel' (by decide +kernel)
private theorem ufcMid:affineMoments 1048575 2667 7179 7180 = ![15596206,65588538476,0,68774482520557622,340619030730000723803,0,0,0]:=udB_m ufcPrefix (by decide +kernel)
private theorem ufcTail:affineMoments 1048575 2667 7179 9846 = ![19152650,94283706890,3163456938,98863512416910240,584865998665644562330,28237822309728393905,26929717604404,4219260246502]:=udB_t ufcMid (by decide +kernel)
theorem ufc:affineMoments 1048575 2667 7179 9847 = ![19152650,94283706890,3163456938,98863512416910240,584865998665644562330,28237822309728393905,26929717604404,4219260246502]:=udB_s ufcTail (by decide +kernel)
private theorem ufaPrefix:affineMoments 1048575 2666 7175 2666 = ![3555111,6316247210,0,6623055760102145,13239488464444187855,0,0,0]:=uel' (by decide +kernel)
private theorem ufaMid:affineMoments 1048575 2666 7175 7176 = ![15581026,65489760840,0,68670906787140615,339920112785554653030,0,0,0]:=udB_m ufaPrefix (by decide +kernel)
theorem ufa:affineMoments 1048575 2666 7175 9842 = ![19134804,94148018484,3159900494,98721232979949372,583722369538646946036,28191166319689461531,26885222933520,4212936889070]:=udB_t ufaMid (by decide +kernel)
private abbrev cfg : SqCore.Cfg :=
 ⟨2339,2667,930,476,2,7179,17847,18938355733,223125627,709225080,709337094,5939900000000000000,5552184,19378,241132,0,
  ⟨true,815,10271637227,118,149,427936,8373104960,18642645035,0,0⟩,⟨true,815,10271637227,118,149,427936,8373104960,33099822287,0,0⟩,
  19152650,94283706890,3163456938,98863512416910240,584865998665644562330,28237822309728393905,26929717604404,4219260246502,
  19134804,94148018484,3159900494,98721232979949372,583722369538646946036,28191166319689461531,26885222933520,4212936889070,
  3941340,61857306845,
  9413399387,24786839277263,9422366786,24816107938244,9431339190,24845400823425,9434075820,24856964909595,20012612542,64101507169023,20045890459,64241881264617,14291912846,41785214968805,14253582447,41640522938338,9452040328,24915646837383,9431339190,24845400823425,9440316600,24874717945155⟩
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
private theorem _aw : cfg.checkAW 10324269450 2667 10319026575 2666 10808518199 (-1860) (-908) 4 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-3672544071426084857966) 13570788673126620 25370086595053956 12643237363218910 (-13068417952085318) (-76512574053776) 7068834047018 0 (-2522290588803550) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-3673285192893894396990) 13570787965138872 25370330607050444 12643482039173294 (-13067856781753752) (-76267234511866) 7066446447970 0 (-2522407505121828) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-3673594174589760421446) 13570671048820594 25370575361526524 12643726793649374 (-13067737299461128) (-76022480035786) 7065920094258 0 (-2522173540896844) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-7345088137674017292028) 27141577327118436 50740173154336218 25286474708610934 (-26136835885744184) (-153025147999640) 14137668084068 0 (-5044581174050656) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-7346570380609636370076) 27141575911142940 50740661178329194 25286964060519702 (-26135713545081052) (-152534468915820) 14132892885972 0 (-5044815006687212) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-7347188344001368418988) 27141342078506384 50741150687281354 25287453569471862 (-26135474580495804) (-152044959963660) 14131840178548 0 (-5044347078237244) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1\/q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 <= m)
 (hv : 0 <= v)
 (sz : 0 <= z)
 (nn : 0 <= exc)
 (nf : 0 <= f)
 (short41b : 1000*t+1278*(2*n+m) <= 317877000+1210*v)
 (paid : 1076029767918+761999*z <= 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 <= e)
 (res : 10*k-2*e <= 8*t-2097176)
 (lower : exc-n <= k)
 (finite : 3*e <= 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e <= 11*k+6*(n+m)+8*n-27*v)
 (joint : 3*e+2*z <= 11*k+8*(n+m)+8*n-27*v)
 (den : z <= k+2*n)
 (cross : 1000*t+1200*(n+m) <= 297500000+1090*v+68*z)
 (region : 308160 <= t+4*n+2*m-2*v)
 (cash : 241132<=f \/ exc-z<=f)
 (degree : 1048576 <= 3*t+4*e-5*k \/ 80000 < e \/ t < 190000 \/ 275000 < t \/ k < -51000 \/ 25000 < k) :
 t <= 309310 /\
 v <= 19378 /\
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
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with full|feeLower
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with full|feeLower
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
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
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with full|feeLower
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
     . rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with full|feeLower
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d0]
         . linarith only[hv,res,lower,finite,parity,joint,region,full,d1]
         . linarith only[hm,hv,nn,res,lower,finite,joint,full,d2]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d3]
         . linarith only[hm,hv,nn,res,lower,joint,den,full,d4]
         . linarith only[hm,hv,res,lower,joint,den,region,full,d5]
       . rcases degree with d0|d1|d2|d3|d4|d5
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d0]
         . linarith only[hv,nf,res,lower,finite,parity,joint,region,d1]
         . linarith only[hm,hv,nn,nf,res,lower,finite,joint,d2]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,d4]
         . linarith only[hm,hv,nf,res,lower,joint,den,region,d5]
theorem uzB {u₀ u₁:I->K} {q:ℕ} {marks:Bool} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5552184)
  (height:mixed q f.F<=42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i<=3) (ev:exceptionalCount f+3*(three f).card<=289413)
  (threeCap:(three f).card<=19378)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 83301 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card <= 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh

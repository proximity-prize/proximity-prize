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
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ufcP:affineMoments 1048575 2949 7271 2950 = ![4352725,8557457350,0,8973131562047575,19848567015249235900,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcM:affineMoments 1048575 2949 7271 7272 = ![17100464,73704778590,0,77284965137925814,389763746907818539165,0,0,0]:=by
 apply udB 1048575 2949 7271 2950 2161 0 2949 0 2950 0 0 (by decide) _ _ ufcP
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcT:affineMoments 1048575 2949 7271 10220 = ![21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950]:=by
 apply udB 1048575 2949 7271 7272 1474 1 2948 2 2948 2 (-2) (by decide) _ _ ufcM
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2949 7271 10221 = ![21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950]:=by
 rw[show (10221:ℕ)=10220+1 by decide,momentsNext,ufcT]
 decide +kernel
private theorem ufaP:affineMoments 1048575 2948 7267 2948 = ![4346826,8540064148,0,8954893493957026,19794792068392005973,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaM:affineMoments 1048575 2948 7267 7268 = ![17084346,73596946468,0,77171895100730386,388984753154801949013,0,0,0]:=by
 apply udB 1048575 2948 7267 2948 2160 0 2949 0 2948 0 0 (by decide) _ _ ufaP
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2948 7267 10216 = ![21429698,109446824202,4272204750,114763172105593814,701318967609454486864,39158404460310006575,37344409227400,6298297309150]:=by
 apply udB 1048575 2948 7267 7268 1474 1 2948 2 2946 2 (-2) (by decide) _ _ ufaM
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : SqCore.Cfg :=
 ⟨2347,2949,1017,463,2,7271,19067,20252067563,261352380,709569502,709693360,5939900000000000000,5559424,19342,241132,0,
  ⟨true,814,9745291896,133,151,427775,8368863306,18112058050,0,0⟩,⟨true,814,9745291896,133,151,427775,8368863306,32040771651,0,0⟩,
  21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950,
  21429698,109446824202,4272204750,114763172105593814,701318967609454486864,39158404460310006575,37344409227400,6298297309150,
  4585653,76923272073,
  10260971945,28411575969560,10270640984,28444447519811,10280315318,28477345507997,10283070696,28489780528911,22992941153,77856458600747,23029662870,78019513788615,15348898615,46789177587180,15308266428,46630498805982,10302439950,28555680748500,10280315318,28477345507997,10289994948,28510269947055⟩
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
private theorem _aw : cfg.checkAW 10716436500 2949 10711193625 2948 11196302861 (-2034) (-1108) 4 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4090845673249584684174) 15205750605327402 27193253602524918 13464094758772626 (-14031469982127768) (-257549796871716) 7287881107294 0 (-3085385176852550) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4091885427813263531178) 15205749812428576 27193582289336202 13464424161484626 (-14030779139385748) (-257219678650830) 7285154760370 0 (-3085543248428300) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4092294216435045277978) 15205591740852826 27193909533697602 13464751405846026 (-14030600876478948) (-256892434289430) 7284511211970 0 (-3085226944389700) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-8181691340734031831664) 30411501189225106 54386507166726096 26928189498570180 (-28062939944480774) (-515099593380426) 14575762204316 0 (-6170770349356800) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-8183770849861389525672) 30411499603427454 54387164540348664 26928848303994180 (-28061558258996734) (-514439356938654) 14570309510468 0 (-6171086492508300) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-8184588427104953019272) 30411183460275954 54387819029071464 26929502792716980 (-28061201733183134) (-513784868215854) 14569022413668 0 (-6170453884431100) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (nn : 0 ≤ exc) (hn : 0 ≤ n)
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
 (band : t+4*n+2*m-2*v ≤ 323500)
 (sz : 0 ≤ z)
 (fc : f≤exc+m)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v-2*exc)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 316550 ∧
 v ≤ 19342 ∧
 t+4*n+2*m-2*v-235203 ≤ 88297 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 . linarith only[hn,hm,apos,res,finite,joint,cross]
 . linarith only[hm,apos,res,finite,joint,cross,band]
 . linarith only[band]
 . rcases hq with rfl|rfl
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,den,cross,band,parity]
     . rw [SqCore.rawMargin_of_check _rm10]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,res,lower,joint,den,cross,band]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,res,lower,den,cross,band,parity]
     . rw [SqCore.rawMargin_of_check _rm20]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree0]
         . linarith only[hv,nf,res,finite,joint,band,parity,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,cross,band,sz,fc,parity,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5559424)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤296265)
  (threeCap:(three f).card≤19342)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<88298)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 88298 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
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
private theorem ufcP:affineMoments 1048575 2913 7894 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufcM:affineMoments 1048575 2913 7894 7895 = ![18759298,86671595782,0,90881643289815007,494746251843165876673,0,0,0]:=by
 apply udB 1048575 2913 7894 2913 2491 0 2914 0 2913 0 0 (by decide) _ _ ufcP
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufcT:affineMoments 1048575 2913 7894 10807 = ![23002082,124285995878,4121863200,130323154630991679,846512245439504405881,40414703069089880440,38542509666752,6004521565952]:=by
 apply udB 1048575 2913 7894 7895 1456 1 2913 2 2911 2 (-2) (by decide) _ _ ufcM
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 2913 7894 10808 = ![23002083,124286006685,4121866113,130323165962938791,846512367903856845265,40414736079051817696,38542541147543,6004530051521]:=by
 rw[show (10808:ℕ)=10807+1 by decide,momentsNext,ufcT]
 decide +kernel
private theorem ufaP:affineMoments 1048575 2912 7890 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufaM:affineMoments 1048575 2912 7890 7891 = ![18742666,86552730410,0,90757004063839670,493821998401889514500,0,0,0]:=by
 apply udB 1048575 2912 7890 2913 2489 0 2912 0 2913 0 0 (by decide) _ _ ufaP
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2912 7890 10803 = ![22982538,124122943818,4117623328,130152182357127942,845003661512024509820,40353706376090529240,38484338620000,5996290562080]:=by
 apply udB 1048575 2912 7890 7891 1456 1 2911 2 2911 2 (-2) (by decide) _ _ ufaM
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : SqCore.Cfg :=
 ⟨2573,2913,1011,550,1,7894,19546,20724389280,251000263,738772862,738895208,5939900000000000000,5547141,19552,241132,0,
  ⟨true,782,10281832290,129,156,427770,8038097850,18317832988,0,0⟩,⟨true,782,10281832290,129,156,427770,8038097850,32617705155,0,0⟩,
  23002083,124286006685,4121866113,130323165962938791,846512367903856845265,40414736079051817696,38542541147543,6004530051521,
  22982538,124122943818,4117623328,130152182357127942,845003661512024509820,40353706376090529240,38484338620000,5996290562080,
  4701150,80788627505,
  12463671518,35984866307393,12474470060,36023538054491,12485274087,36062238948879,12488585538,36077563240290,26302981265,92247540096486,26342896160,92431927046200,19289818823,62172965332115,19243085576,61978249743800,12499397625,36116307416475,12474470060,36023538054491,12485274087,36062238948879⟩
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
private theorem _aw : cfg.checkAW 11331950025 2913 11326707150 2912 11838515489 (-2022) (-922) 2 = true := by decide +kernel
private theorem _rm10 : cfg.checkRM 1 5 0 (-4608960445508293786418) 16978751159409786 31833002949491432 15869636541881876 (-16441200738199746) (-85625585770000) 4052475204268 0 (-3134416807132552) = true := by decide +kernel
private theorem _rm11 : cfg.checkRM 1 42 0 (-4609920777937066304590) 16978750309055880 31833319433520972 15869953825409414 (-16440448942923792) (-85307503150354) 4051045820194 0 (-3134569159195688) = true := by decide +kernel
private theorem _rm12 : cfg.checkRM 1 42 37 (-4610319887655708528496) 16978597956992744 31833636853237962 15870271245126404 (-16440304204556302) (-84990083433364) 4050731854104 0 (-3134264298086371) = true := by decide +kernel
private theorem _rm20 : cfg.checkRM 2 10 0 (-9217920884778038958031) 33957502295837034 63666005855893666 31739273062282608 (-32882401454144598) (-171251171424060) 8104950403050 0 (-6268833610022319) = true := by decide +kernel
private theorem _rm21 : cfg.checkRM 2 84 0 (-9219841549635583994375) 33957500595129222 63666638823952746 31739907629337684 (-32880897863592690) (-170615006184768) 8102091634902 0 (-6269138314148591) = true := by decide +kernel
private theorem _rm22 : cfg.checkRM 2 84 74 (-9220639769072868442187) 33957195891002950 63667273663386726 31740542468771664 (-32880608386857710) (-169980166750788) 8101463702722 0 (-6268528591929957) = true := by decide +kernel
theorem squareProjection (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 318991000+1210*v)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (parity : 3*e ≤ 11*k+6*(n+m)+8*n-27*v-2*exc)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (cross : 1000*t+1200*(n+m) ≤ 297500000+1090*v+68*z)
 (region : 323500 ≤ t+4*n+2*m-2*v)
 (fc : f≤exc+m)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+4*e-5*k ∨ 82000 < e ∨ t < 188000 ∨ 275000 < t ∨ k < -50000 ∨ 25000 < k) :
 t ≤ 304267 ∧
 v ≤ 19552 ∧
 cfg.AffinePass q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 . linarith only[hm,apos,res,joint,den,cross,region]
 . linarith only[hm,short41b,apos,res,finite,joint,cross]
 . rcases hq with rfl|rfl
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,parity,den,cross]
     . rw [SqCore.rawMargin_of_check _rm10]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
     . rw [SqCore.rawMargin_of_check _rm11]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
     . rw [SqCore.rawMargin_of_check _rm12]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
   . unfold SqCore.Cfg.AffinePass
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply SqCore.aw1_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,cross]
     . apply SqCore.aw2_of_check _aw
       linarith only[hm,hv,nf,short41b,res,lower,parity,den,cross]
     . rw [SqCore.rawMargin_of_check _rm20]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
     . rw [SqCore.rawMargin_of_check _rm21]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
     . rw [SqCore.rawMargin_of_check _rm22]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,parity,joint,den,cross,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree0]
         . linarith only[hv,nn,nf,res,finite,parity,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree2]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,parity,den,degree4]
         . linarith only[hm,hv,nf,res,parity,joint,den,region,degree5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5547141)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤296265)
  (threeCap:(three f).card≤19552)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=
 SqCore.uzB_gap cert 86001 (by decide) hq f (SqCore.famPure f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [uBFp]; exact min_le_left _ _) S P Az native gap surplus
end ProximityPrize.SubmissionBinaryLower.ufn.uARWHigh

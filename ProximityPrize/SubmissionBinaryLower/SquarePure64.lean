import ProximityPrize.SubmissionBinaryLower.SquarePayer60
set_option Elab.async false
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.ufn.agG
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld ubi ubw ucq ucz uck uf8 ucK LA Sc sY MX Sf
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def cvy {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : biO f where
  Fset := uns f
  S1 := uze f
  S2 := urV f
  S4 := uri f
  S14 := uy3 f
  eq_F := hCp
  card_F := ltz
  card_S14 := mfR
  sdiff_S1 h₁ t := Finset.mem_sdiff.mpr ⟨h₁, t⟩
  mem_S2 h := let ⟨kd, ex, _⟩ := ukj.mp (Finset.mem_inter.mp h).2; ⟨kd, ex⟩
  mem_S14 h := (uir.mp (Finset.mem_inter.mp h).2).1
  van_S1 h := (uir.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2).2.1
  van_S4 h := (uir.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).1).2.1
  tail1 height i hi := uyg f height i (Finset.mem_inter.mp (Finset.mem_sdiff.mp hi).1).2
  tail2 height i hi := uxN f height i (Finset.mem_inter.mp hi).2
  tail4 height i hi := by
    have h2 := (Finset.mem_inter.mp hi).2
    obtain ⟨L, n, b, h⟩ := cpe f height i h2
    rw [(uir.mp (Finset.mem_filter.mp h2).1).1] at h
    exact ⟨L, n, b, h⟩
end ProximityPrize.SubmissionBinaryLower.ufn.agG

namespace ProximityPrize.SubmissionBinaryLower.ufn.dDV
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ejL:oN 1048575 2949 7271 2950 = ![4352725,8557457350,0,8973131562047575,19848567015249235900,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejK:oN 1048575 2949 7271 7272 = ![17100464,73704778590,0,77284965137925814,389763746907818539165,0,0,0]:=by
 apply Iq 1048575 2949 7271 2950 2161 0 2949 0 2950 0 0 (by decide) _ _ ejL
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem fyD:oN 1048575 2949 7271 10220 = ![21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950]:=by
 apply Iq 1048575 2949 7271 7272 1474 1 2948 2 2948 2 (-2) (by decide) _ _ ejK
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:oN 1048575 2949 7271 10221 = ![21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950]:=by
 rw[show (10221:ℕ)=10220+1 by decide,Xp,fyD]
 decide +kernel
private theorem ejJ:oN 1048575 2948 7267 2948 = ![4346826,8540064148,0,8954893493957026,19794792068392005973,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejI:oN 1048575 2948 7267 7268 = ![17084346,73596946468,0,77171895100730386,388984753154801949013,0,0,0]:=by
 apply Iq 1048575 2948 7267 2948 2160 0 2949 0 2948 0 0 (by decide) _ _ ejJ
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem VA:oN 1048575 2948 7267 10216 = ![21429698,109446824202,4272204750,114763172105593814,701318967609454486864,39158404460310006575,37344409227400,6298297309150]:=by
 apply Iq 1048575 2948 7267 7268 1474 1 2948 2 2946 2 (-2) (by decide) _ _ ejI
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : agG.qZ :=
 ⟨2347,2949,1017,463,2,7271,19067,20254641011,262060140,709309101,709432959,5939900000000000000,5560348,19584,241132,0,
  ⟨true,814,11079415336,117,149,427697,8371899148,19449217332,0,0⟩,⟨true,814,11079415336,117,149,427697,8371899148,34713572298,0,0⟩,
  21448764,109597820940,4276553050,114921503471319264,702637456759772165640,39218439629849851525,37401663293500,6306846066950,21429698,109446824202,4272204750,114763172105593814,701318967609454486864,39158404460310006575,37344409227400,6298297309150,4585653,76923272073,10260971945,28411575969560,10270640984,28444447519811,10280315318,28477345507997,10283070696,28489780528911,22992941153,77856458600747,23029662870,78019513788615,15348898615,46789177587180,15308266428,46630498805982,10302439950,28555680748500,10280315318,28477345507997,10289994948,28510269947055⟩
private theorem cert : agG.Cert cfg :=
 ⟨Vi,VA,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev an8 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (uns f).card (uri f).card tau
abbrev ajm {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f (agG.cvy f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 agG.uzX cert hq f (agG.cvy f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem Xj : cfg.agN 10716436500 2949 10711193625 2948 11195927341 (-2034) (-1108) 4 = true := by decide +kernel
private theorem acz : cfg.DN 1 5 0 (-4094422824273441185570) 15200170290538504 27183274062305178 13459153631048754 (-14026320614328206) (-257455269746310) 7285206268222 0 (-3084252875184250) = true := by decide +kernel
private theorem acA : cfg.DN 1 42 0 (-4095462876586487172094) 15200169497639678 27183602749116462 13459483033760754 (-14025629771586186) (-257125151525424) 7282479921298 0 (-3084410946760000) = true := by decide +kernel
private theorem acB : cfg.DN 1 42 37 (-4095871604791945126894) 15200011426063928 27183929993477862 13459810278122154 (-14025451508679386) (-256797907164024) 7281836372898 0 (-3084094642721400) = true := by decide +kernel
private theorem acC : cfg.DN 2 10 0 (-8188845642774585170136) 30400340559647310 54366548086286616 26918307243122436 (-28052641208881650) (-514910539129614) 14570412526172 0 (-6168505746020200) = true := by decide +kernel
private theorem acD : cfg.DN 2 84 0 (-8190925747400677143184) 30400338973849658 54367205459909184 26918966048546436 (-28051259523397610) (-514250302687842) 14564959832324 0 (-6168821889171700) = true := by decide +kernel
private theorem acE : cfg.DN 2 84 74 (-8191743203811593052784) 30400022830698158 54367859948631984 26919620537269236 (-28050902997584010) (-513595813965042) 14563672735524 0 (-6168189281094500) = true := by decide +kernel
theorem bNM (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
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
 (ab7 : 1000*t+1200*(n+m) ≤ 298100000+1090*v+68*z)
 (band : t+4*n+2*m-2*v ≤ 323500)
 (sz : 0 ≤ z)
 (fc : f≤exc+m)
 (agX : 3*e ≤ 11*k+6*(n+m)+8*n-27*v-2*exc)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+3*e+z-5*k ∨ 90000 < e ∨ t < 183000 ∨ 278000 < t ∨ k < -53000 ∨ 30000 < k) :
 t ≤ 317474 ∧
 v ≤ 19584 ∧
 t+4*n+2*m-2*v-234963 ≤ 88537 ∧
 cfg.ai0 q t n m v exc f refund z := by
 refine ⟨?_,?_,?_,?_⟩
 . linarith only[hn,hm,apos,res,finite,joint,ab7]
 . linarith only[hm,apos,res,finite,joint,ab7,band]
 . linarith only[band]
 . rcases hq with rfl|rfl
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hm,hv,nf,res,lower,joint,den,ab7,band]
     . apply agG.agm Xj
       linarith only[hm,hv,nf,res,lower,den,ab7,band,agX]
     . rw [agG.CI acz]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [agG.CI acA]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [agG.CI acB]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hm,hv,nf,res,lower,joint,den,ab7,band]
     . apply agG.agm Xj
       linarith only[hm,hv,nf,res,lower,den,ab7,band,agX]
     . rw [agG.CI acC]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [agG.CI acD]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
     . rw [agG.CI acE]
       rcases cash with cash0|cash1
       . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nf,res,finite,joint,band,agX,nn,degree1]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree2]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree3]
         . linarith only[hn,hm,hv,nf,paid,apos,res,lower,finite,joint,den,ab7,band,sz,fc,agX,nn,cash1,degree4]
         . linarith only[hn,hm,hv,nf,res,lower,joint,den,degree5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5560348)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:tM f+3*(three f).card≤299640)
  (threeCap:(three f).card≤19584)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<88538)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 agG.btk cert 88538 (by decide) hq f (agG.cvy f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [ejw]; exact min_le_left _ _) S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.dDV
namespace ProximityPrize.SubmissionBinaryLower.ufn.esU
open ubl (wY N)
open Og (aax)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx Fa Fe.Gl ucZ LG uzs uld Sf ucK
open BE (jS)
open KW (qJ)
open udj (three)
open udD (G_val)
open ucg (count)
open Ef (tM)
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem ejL:oN 1048575 2913 7894 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejK:oN 1048575 2913 7894 7895 = ![18759298,86671595782,0,90881643289815007,494746251843165876673,0,0,0]:=by
 apply Iq 1048575 2913 7894 2913 2491 0 2914 0 2913 0 0 (by decide) _ _ ejL
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem fyD:oN 1048575 2913 7894 10807 = ![23002082,124285995878,4121863200,130323154630991679,846512245439504405881,40414703069089880440,38542509666752,6004521565952]:=by
 apply Iq 1048575 2913 7894 7895 1456 1 2913 2 2911 2 (-2) (by decide) _ _ ejK
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem Vi:oN 1048575 2913 7894 10808 = ![23002083,124286006685,4121866113,130323165962938791,846512367903856845265,40414736079051817696,38542541147543,6004530051521]:=by
 rw[show (10808:ℕ)=10807+1 by decide,Xp,fyD]
 decide +kernel
private theorem ejJ:oN 1048575 2912 7890 2913 = ![4244241,8239486528,0,8639715466354336,18871298507384458408,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ejI:oN 1048575 2912 7890 7891 = ![18742666,86552730410,0,90757004063839670,493821998401889514500,0,0,0]:=by
 apply Iq 1048575 2912 7890 2913 2489 0 2912 0 2913 0 0 (by decide) _ _ ejJ
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem VA:oN 1048575 2912 7890 10803 = ![22982538,124122943818,4117623328,130152182357127942,845003661512024509820,40353706376090529240,38484338620000,5996290562080]:=by
 apply Iq 1048575 2912 7890 7891 1456 1 2911 2 2911 2 (-2) (by decide) _ _ ejI
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro v hv;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide +kernel
private abbrev cfg : agG.qZ :=
 ⟨2575,2913,1011,550,1,7894,19546,20733255312,251000263,740497369,740619715,5939900000000000000,5548197,19821,241132,0,
  ⟨true,780,10531165006,126,156,427690,8019375568,18548443422,0,0⟩,⟨true,780,10531165006,126,156,427690,8019375568,33088287182,0,0⟩,
  23002083,124286006685,4121866113,130323165962938791,846512367903856845265,40414736079051817696,38542541147543,6004530051521,22982538,124122943818,4117623328,130152182357127942,845003661512024509820,40353706376090529240,38484338620000,5996290562080,4697106,80728377971,12485274087,36062238948879,12496083600,36100969004100,12506898600,36139728233700,12510215200,36155080775100,26336246384,92397109985992,26376193095,92581715364832,19317743264,62286709588501,19270968395,62091736694106,12521038264,36193883329716,12496083600,36100969004100,12506898600,36139728233700⟩
private theorem cert : agG.Cert cfg :=
 ⟨Vi,VA,by decide +kernel,by decide +kernel,by decide,by decide +kernel,
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel),
  lK.oO _ _ _ _ (by decide +kernel) (by decide +kernel)⟩
abbrev an8 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (_marks:Bool:=true):Prop:=
 cfg.ai0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) (uns f).card (uri f).card tau
abbrev ajm {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 cfg.ajm f (agG.cvy f) d marks
theorem uzX {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q) (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:an8 f d.natDegree marks):ajm f d marks:=
 agG.uzX cert hq f (agG.cvy f) ((uri f).card : ℤ) (by simp [cfg]) wfLo height cap d red pass
private theorem Xj : cfg.agN 11331950025 2913 11326707150 2912 11844009493 (-2022) (-922) 2 = true := by decide +kernel
private theorem acz : cfg.DN 1 5 0 (-4626460333784241020693) 17018384707068552 31940814855814972 15923934369324172 (-16500091101561748) (-84819957431876) 4056011847418 0 (-3141733519564547) = true := by decide +kernel
private theorem acA : cfg.DN 1 42 0 (-4627419328598020809097) 17018383856714646 31941131329516628 15924251643335828 (-16499339779728322) (-84501883516258) 4054581651342 0 (-3141885871627683) = true := by decide +kernel
private theorem acB : cfg.DN 1 42 37 (-4627819300782140195183) 17018231504651510 31941448749233618 15924569063052818 (-16499195041360832) (-84184463799268) 4054267685252 0 (-3141581010518366) = true := by decide +kernel
private theorem acC : cfg.DN 2 10 0 (-9252920661320829524073) 34036769391154566 63881629668495500 31847868717143900 (-33000182180840902) (-169639914749170) 8112023689358 0 (-6283467034886309) = true := by decide +kernel
private theorem acD : cfg.DN 2 84 0 (-9254838650948389100881) 34036767690446754 63882262615898812 31848503265167212 (-32998679537174050) (-169003766917934) 8109163297206 0 (-6283771739012581) = true := by decide +kernel
private theorem acE : cfg.DN 2 84 74 (-9255638595316627873053) 34036462986320482 63882897455332792 31849138104601192 (-32998390060439070) (-168368927483954) 8108535365026 0 (-6283162016793947) = true := by decide +kernel
theorem bNM (q:ℕ) (hq:q=1∨q=2) (t k e n m v z exc f refund:ℤ)
 (hm : 0 ≤ m)
 (hv : 0 ≤ v)
 (sz : 0 ≤ z)
 (nn : 0 ≤ exc)
 (nf : 0 ≤ f)
 (short41b : 1000*t+1278*(2*n+m) ≤ 319555000+1210*v)
 (paid : 1076029767918+761999*z ≤ 4000000*t+7374062*n+3669377*m-3862504*v+7115*f-33241*exc)
 (apos : 0 ≤ e)
 (res : 10*k-2*e ≤ 8*t-2097176)
 (lower : exc-n ≤ k)
 (finite : 3*e ≤ 10*k+9*(n+m)+4*n-27*v)
 (agX : 3*e ≤ 11*k+6*(n+m)+8*n-27*v-2*exc)
 (joint : 3*e+2*z ≤ 11*k+8*(n+m)+8*n-27*v)
 (den : z ≤ k+2*n)
 (ab7 : 1000*t+1200*(n+m) ≤ 298100000+1090*v+68*z)
 (region : 323500 ≤ t+4*n+2*m-2*v)
 (fc : f≤exc+m)
 (cash : 241132≤f ∨ exc-z≤f)
 (degree : 1048576 ≤ 3*t+3*e+z-5*k ∨ 90000 < e ∨ t < 183000 ∨ 278000 < t ∨ k < -53000 ∨ 30000 < k) :
 t ≤ 305323 ∧
 v ≤ 19821 ∧
 cfg.ai0 q t n m v exc f refund z := by
 refine ⟨?_,?_,?_⟩
 . linarith only[hm,apos,res,joint,den,ab7,region]
 . linarith only[hm,short41b,apos,res,finite,joint,ab7]
 . rcases hq with rfl|rfl
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,ab7]
     . apply agG.agm Xj
       linarith only[hm,hv,nf,short41b,res,lower,agX,den,ab7]
     . rw [agG.CI acz]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
     . rw [agG.CI acA]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
     . rw [agG.CI acB]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
   . unfold agG.qZ.ai0
     refine ⟨?_,?_,?_,?_,?_⟩
     . apply agG.agl Xj
       linarith only[hm,hv,nf,short41b,res,lower,joint,den,ab7]
     . apply agG.agm Xj
       linarith only[hm,hv,nf,short41b,res,lower,agX,den,ab7]
     . rw [agG.CI acC]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
     . rw [agG.CI acD]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
     . rw [agG.CI acE]
       rcases cash with cash0|cash1
       . linarith only[hm,hv,sz,nn,nf,short41b,paid,apos,res,lower,finite,agX,joint,den,ab7,region,fc,cash0]
       . rcases degree with degree0|degree1|degree2|degree3|degree4|degree5
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,hm,den,cash1,fc,apos,paid,lower,ab7,sz,degree0]
         . linarith only[hv,nn,nf,res,finite,agX,joint,region,degree1]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree2]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree3]
         . linarith only[hm,hv,nn,nf,res,lower,agX,den,degree4]
         . linarith only[hm,hv,nf,res,agX,joint,den,region,degree5]
theorem uzB {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5548197)
  (height:mixed q f.F≤42*q) (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:tM f+3*(three f).card≤299640)
  (threeCap:(three f).card≤19821)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (fy8:ajm f den marks):
  PC u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-acI q-acH q):=
 agG.btk cert 86001 (by decide) hq f (agG.cvy f) wfLo wfHi height den red cap threeCap (by change (uns f).card ≤ 241132; rw [ejw]; exact min_le_left _ _) S P Az native gap fy8
end ProximityPrize.SubmissionBinaryLower.ufn.esU

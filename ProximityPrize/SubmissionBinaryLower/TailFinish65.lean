import ProximityPrize.SubmissionBinaryLower.ColdGate80
import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.Miss80
import ProximityPrize.SubmissionBinaryLower.MuTail72
import ProximityPrize.SubmissionBinaryLower.NewTail711
import ProximityPrize.SubmissionBinaryLower.NewTail713
import ProximityPrize.SubmissionBinaryLower.TwinPayment64
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
section UnitTailBridge47
namespace ProximityPrize.SubmissionBinaryLower.exL
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem aDQ:oN 1048575 1410 22942 1411 = ![996166,936396040,0,981881009444980,1038584637740427595,0,0,0]:=awh (by decide+kernel)
private theorem aDR:oN 1048575 1410 22942 22943 = ![31367052,370747494802,0,388756532489924530,5953171409388257716465,0,0,0]:=avX aDQ (by decide+kernel)
theorem Vi:oN 1048575 1410 22942 24353 = ![32361102,394020690897,467700995,413160223150831920,6524637954623864990065,11597074093069932220,11059842727135,329846499845]:=avZ aDR (by decide+kernel)
private theorem aDO:oN 1048575 1409 22938 1410 = ![994755,934406530,0,979794859991485,1035643167010999645,0,0,0]:=awh (by decide+kernel)
private theorem aDP:oN 1048575 1409 22938 22938 = ![31338471,370323638638,0,388312087548072901,5945062680235297508533,0,0,0]:=avX aDO (by decide+kernel)
private theorem aWZ:oN 1048575 1409 22938 22939 = ![31339880,370355958280,0,388345977115691115,5945840039137324101265,0,0,0]:=avY aDP (by decide+kernel)
private theorem aS4:oN 1048575 1409 22938 24347 = ![32332520,393591840136,466705536,412710541000426475,6516284593070802604401,11570187545418815456,11034201691392,328910106624]:=avZ aWZ (by decide+kernel)
theorem VA:oN 1048575 1409 22938 24348 = ![32332521,393591864483,466706945,412710566530080591,6516285214641291366653,11570223516701464900,11034235996315,328912091905]:=avY aS4 (by decide+kernel)
end
section
private def tT:sN.qZ :=
 ⟨7820,1410,0,3900,983,22942,28582,30397197131,710350273,646789663,646848883,1000000000000000000000,false,0,2,⟨true,2183,129694590567,15,52,427794,22436399829,152128893244,0,0⟩,⟨true,2183,129694590567,15,52,427794,22436399829,293040693128,0,0⟩,32361102,394020690897,467700995,413160223150831920,6524637954623864990065,11597074093069932220,11059842727135,329846499845,32332521,393591864483,466706945,412710566530080591,6516285214641291366653,11570223516701464900,11034235996315,328912091905,78954709475,449850693022640,78903582110,449531407946400,78882530875,449359040382035,101026398726,641639639601713,100912674194,640747574333505,78954709475,449850693022640,78861482459,449186716901192,182569228925,1513962737659840,182351263112,1511727682323933⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC(q:ℕ)(G:ℤ):=tT.gaB (2*G*a8i.aeP tT (tT.aux1*q)) q
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private theorem acz:tT.DN 1 5 0 (-7240640302645024408895) 20911946640335856 54458548446527602 27227450967298602 (-17169521798961028) 3741330526109528 (-642917992303105)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-7240531212364251096535) 20911945444032579 54458545331153428 27227449409715818 (-17167848877168750) 3737131215557668 (-642935260460070)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-7240477567563748900140) 20911928175875614 54458545331153428 27227449409715818 (-17168135759998750) 3737058906372568 (-642900687366290)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-14481280594096569042070) 41823893248339191 108917096808855902 54454901892500372 (-34339043571376262) 7482661046433118 (-1285835983612160)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-14481062413535022417350) 41823890855732637 108917090578107554 54454898777334804 (-34335697727791706) 7474262425329398 (-1285870519926090)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-14480955123934018024560) 41823856319418707 108917090578107554 54454898777334804 (-34336271493451706) 7474117806959198 (-1285801373738530)=true:=by decide+kernel
private theorem eyS(G:ℤ):2*G*a8i.aeP tT (tT.aux1*1)=1248699886794368*G:=by
 change 2*G*(983*(983-1)*(646789663+1))=_;ring
private theorem eyT(G:ℤ):2*G*a8i.aeP tT (tT.aux1*2)=2497399771658124*G:=by
 change 2*G*(983*(983-1)*(1293579326+1))=_;ring
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau G a c e b:ℤ)
  (hn0:0<=n₀)(hv:0<=n₃)(ng:0<=G)(tag:b<=E+n₃)
  (row:2097166+7*n₃<=6*t+7*(n₀+n₁)+b)
  (bJP:4194332+16*n₃<=11*t+16*(n₀+n₁)+3*b)
  (ta:tau<=a)(atop:a<=t)(hi:3*n₃<=e)
  (sc:e+2*c+2097166<=2*a+5*t+8*(n₀+n₁))
  (sv:e+8*n₃+2097166<=2*a+5*t+8*(n₀+n₁))
  (ab:a+(n₀+n₁)+3*n₃<=b+c+e)
  (ab2:a+tau+(n₀+n₁)+3*n₃<=2*b+2*c+e)
  (jS:4*b<=3*t+4*(n₀+n₁)+4*c+3*e \/ 5*a+4<=4*t+2*(n₀+n₁)+8*c+3*e+4*(G+n₃)):
  MC q G t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_⟩
 ·rcases hq with rfl|rfl
  ·rw[sN.CI acz,eyS]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
  ·rw[sN.CI acC,eyT]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
 ·rcases hq with rfl|rfl
  ·rw[sN.CI acA,eyS]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
  ·rw[sN.CI acD,eyT]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
 ·rcases hq with rfl|rfl
  ·rw[sN.CI acB,eyS]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
  ·rw[sN.CI acE,eyT]
   rcases jS with h|h
   ·linarith only[h,hn0,hv,ng,tag,row,bJP,atop,sc,sv,ab2]
   ·linarith only[h,hn0,ng,tag,bJP,ta,atop,hi,sc,sv,ab]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (ec:(tM f:ℤ)+3*(count f.k 3:ℤ)<=299639)
  (pass:MC q (ubQ.ub2.a9u f).card ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 have abl:ubQ.ub2.a9u f=(sN.OL f).filter (a8i.bNu f):=by
  ext i
  simp only[ubQ.ub2.a9u,sN.OL,uc1.exceptions,Finset.mem_filter,a8i.bNu]
 rw[abl] at pass
 refine ass.iun adI rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 30397197131 290335999 5939999900000000000 ⟨true,893,10807882548,180,145,427701,9181545728,(if q=1 then 19987331124 else 35384995938),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((7820:ℤ)*1476421+3900*(count f.k 3:ℤ)+983*(tM f:ℤ))-1+1410*((f.WF:ℤ)-1048574)<=(30397197131:ℤ)
   omega
 . change (2*(983:ℤ)+1410)*86000<=(290335999:ℤ)+1
   decide
end
end ProximityPrize.SubmissionBinaryLower.exL
namespace ProximityPrize.SubmissionBinaryLower.exK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem fv0:oN 1048575 1056 14165 1057 = ![559153,393643712,0,412764758488544,327012879912548984,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fvl:oN 1048575 1056 14165 14165 = ![14407755,105788432510,0,110927098113750050,1049316748161246779060,0,0,0]:=by
 apply Iq 1048575 1056 14165 1057 6554 0 1056 0 1057 0 0 (by decide) _ _ fv0
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fvZ:oN 1048575 1056 14165 14166 = ![14408811,105803390750,0,110942782949701010,1049538923862492127460,0,0,0]:=by
 rw[show (14166:ℕ)=14165+1 by decide,Xp,fvl]
 decide+kernel
theorem Vi:oN 1048575 1056 14165 15222 = ![14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040]:=by
 apply Iq 1048575 1056 14165 14166 528 1 1056 2 1054 2 (-2) (by decide) _ _ fvZ
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnY:oN 1048575 1055 14161 1056 = ![558096,392527520,0,411594348020240,325776926458019960,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fnW:oN 1048575 1055 14161 14162 = ![14391479,105643825352,0,110775466678556815,1047657831715159149440,0,0,0]:=by
 apply Iq 1048575 1055 14161 1056 6553 0 1055 0 1056 0 0 (by decide) _ _ fnY
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnX:oN 1048575 1055 14161 15216 = ![14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520]:=by
 apply Iq 1048575 1055 14161 14162 527 1 1054 2 1054 2 (-2) (by decide) _ _ fnW
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 1055 14161 15217 = ![14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520]:=by
 rw[show (15217:ℕ)=15216+1 by decide,Xp,fnX]
 decide+kernel
end
section
private def tT:sN.qZ :=
 ⟨4809,1056,496,1742,579,14165,18389,19436438825,437797961,428965262,429009614,5936200000000000000,true,40093390952,2,
  ⟨true,1345,10631879514,117,96,427750,13835251686,24465034048,0,0⟩,⟨true,1345,10631879514,117,96,427750,13835251686,42013527900,0,0⟩,
  14966379,113897884014,196542544,119430465831471762,1172795077640830327596,3028125758055498056,2887848664800,103823529040,
  14947991,113720576760,195984976,119244545894786975,1170607073046833111480,3018610550638666280,2878774246656,103431001520,
  21950587981,78387001725144,21931977955,78312657445240,21922383196,78263847038608,27865704670,110224123618772,27820169481,109997121933070,26974275125,105210757040760,26929890316,104992247062648,41887430452,198071712255256,41811059086,197612421173588⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem Xj:tT.agN 15960360075 1056 15955117200 1055 16280591961 (-992) 2492 166=true:=by decide+kernel
private theorem acz:tT.DN 1 5 0 (-2132103563073208681852) 6412055095319918 16461272137032300 8229733218079920 (-5612589529252742) 871057172552578 (-239169209267120)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-2132108460594105012868) 6412054542244251 16461291275863718 8229753066923504 (-5612114526801190) 870056221585128 (-239176460711232)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-2132130285192893582324) 6412047290800139 16461311740839590 8229773531899376 (-5612165936801062) 870052797002472 (-239161937192992)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-4264207121176568144492) 12824110175691845 32922544235689786 16459466416974544 (-11225179045421410) 1742114343074024 (-478338417976672)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-4264216916218360806524) 12824109069540511 32922582513352622 16459506114661712 (-11224229040518306) 1740112441139124 (-478352920864896)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-4264260565415937945436) 12824094566652287 32922623443304366 16459547044613456 (-11224331860518050) 1740105591973812 (-478323873828416)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (row:332517884818<=1000000*t+1283490*(n₀+n₁)-875310*n₃-37302*tau+135650*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply sN.agm Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acz];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acC];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acA];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acD];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acB];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acE];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:Xo f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.exK
namespace ProximityPrize.SubmissionBinaryLower.eoV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem fv0:oN 1048575 1844 13647 1845 = ![1702935,2093474760,0,2195164249729620,3036460948438496865,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fvl:oN 1048575 1844 13647 13647 = ![23471724,170703632910,0,178995540766483134,1637393689310776258455,0,0,0]:=by
 apply Iq 1048575 1844 13647 1845 5901 0 1844 0 1845 0 0 (by decide) _ _ fv0
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fvZ:oN 1048575 1844 13647 13648 = ![23473568,170728797978,0,179021928225961988,1637753798970284178993,0,0,0]:=by
 rw[show (13648:ℕ)=13647+1 by decide,Xp,fvl]
 decide+kernel
theorem Vi:oN 1048575 1844 13647 15492 = ![25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670]:=by
 apply Iq 1048575 1844 13647 13648 922 1 1844 2 1842 2 (-2) (by decide) _ _ fvZ
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnY:oN 1048575 1843 13643 1844 = ![1701090,2090072580,0,2191596810537210,3029882590567692825,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fnW:oN 1048575 1843 13643 13644 = ![23454390,170536754080,0,178820555824170610,1635427893937566455125,0,0,0]:=by
 apply Iq 1048575 1843 13643 1844 5900 0 1843 0 1844 0 0 (by decide) _ _ fnY
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnX:oN 1048575 1843 13643 15486 = ![25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090]:=by
 apply Iq 1048575 1843 13643 13644 921 1 1842 2 1842 2 (-2) (by decide) _ _ fnW
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 1843 13643 15487 = ![25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090]:=by
 rw[show (15487:ℕ)=15486+1 by decide,Xp,fnX]
 decide+kernel
end
section
private def tT:sN.qZ :=
 ⟨4557,1844,868,1339,446,13647,21023,22259484243,425861987,440930659,441008107,5936200000000000000,true,87249928234,2,
  ⟨true,1309,10874837727,131,100,427746,13458616120,24331356695,0,0⟩,⟨true,1309,10874837727,131,100,427746,13458616120,41934496362,0,0⟩,
  25173736,194976877048,1045886374,204447855646713736,2000719384032409109728,15977953551125825779,15237779841648,964568495670,
  25152714,194751174618,1044186206,204211189753129872,1997779365717352144578,15947053086994477987,15208310831548,962478423090,
  31604920827,116854551475243,31590853883,116790411873667,31575751470,116713861816017,38711562654,154474917984327,38660563985,154205881093747,46111417265,196820443542395,46053683898,196496004618135,55146298934,252525663724305,55060596343,252003647488835⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem Xj:tT.agN 16243475325 1844 16238232450 1843 17096756865 (-1736) 942 (-844)=true:=by decide+kernel
private theorem acz:tT.DN 1 5 0 (-3348244350358804718398) 11090407907873052 26632927504316034 13314846892090304 (-11716328970737338) 531147994822792 (-749631950271810)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-3348409382540203554636) 11090406977222634 26633034651549768 13314955156902600 (-11715466302626240) 530265877637644 (-749670585161432)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-3348544115467312929394) 11090368342333012 26633143856740744 13315064362093576 (-11715525560281712) 530318970483948 (-749593252475972)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-6696488693124558456890) 22180815790593390 53265854948229790 26629693753983156 (-23432657914902576) 1062295988440492 (-1499263898843452)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-6696818757487356129366) 22180813929292554 53266069242697258 26629910283607748 (-23430932578680380) 1060531754070196 (-1499341168622696)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-6697088223341574878882) 22180736659513310 53266287653079210 26630128693989700 (-23431051093991324) 1060637939762804 (-1499186503251776)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (row:301932633084<=1000000*t+1200595*(n₀+n₁)-1056418*n₃-67597*tau+47809*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply sN.agm Xj;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acz];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acC];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acA];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acD];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acB];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acE];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:Xo f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.eoV
namespace ProximityPrize.SubmissionBinaryLower.eoW
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem fv0:oN 1048575 1444 13349 1445 = ![1044735,1005731560,0,1054584467661220,1142378624594016565,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fvl:oN 1048575 1444 13349 13349 = ![18240063,128190978088,0,134417841935029348,1200482800762717982773,0,0,0]:=by
 apply Iq 1048575 1444 13349 1445 5952 0 1444 0 1445 0 0 (by decide) _ _ fv0
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fvZ:oN 1048575 1444 13349 13350 = ![18241507,128210254044,0,134438054219550202,1200752614548786862819,0,0,0]:=by
 rw[show (13350:ℕ)=13349+1 by decide,Xp,fvl]
 decide+kernel
theorem Vi:oN 1048575 1444 13349 14794 = ![19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270]:=by
 apply Iq 1048575 1444 13349 13350 722 1 1444 2 1442 2 (-2) (by decide) _ _ fvZ
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnY:oN 1048575 1443 13345 1444 = ![1043290,1003644980,0,1052396533081010,1139219247060193325,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem fnW:oN 1048575 1443 13345 13346 = ![18223827,128045128802,0,134264908040270861,1198843598253791729573,0,0,0]:=by
 apply Iq 1048575 1443 13345 1444 5951 0 1443 0 1444 0 0 (by decide) _ _ fnY
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem fnX:oN 1048575 1443 13345 14788 = ![19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290]:=by
 apply Iq 1048575 1443 13345 13346 721 1 1442 2 1442 2 (-2) (by decide) _ _ fnW
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem VA:oN 1048575 1443 13345 14789 = ![19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290]:=by
 rw[show (14789:ℕ)=14788+1 by decide,Xp,fnX]
 decide+kernel
end
section
private def tT:sN.qZ :=
 ⟨4514,1444,658,1521,481,13349,19125,20317261733,412436717,455291281,455351929,5936200000000000000,true,55641166623,2,
  ⟨true,1267,11113686743,117,101,427745,13034851778,24146441369,0,0⟩,⟨true,1267,11113686743,117,101,427745,13034851778,41776544177,0,0⟩,
  19284075,142629838050,502343774,149558068514995950,1410001647007385734050,7411961628693581179,7068604699396,362817660270,
  19264951,142440229788,501301206,149359250055104523,1407671805797085978350,7394213355339029387,7051678609360,361814015290,
  25232347025,88760569312195,25217442685,88698743250515,25205452613,88639929162735,31338115330,120200349435635,31292576693,119972752010735,33753171652,133416238978313,33705066869,133169103705891,46824744410,211856612889715,46746854908,211394278099017⟩
abbrev MC(q:ℕ)(G:ℤ):=tT.cBY (2*G*a8i.aeP tT (tT.aux1*q)) q
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem Xj:tT.agN 15511569975 1444 15506327100 1443 16088980819 (-1316) 1726 (-354)=true:=by decide+kernel
private theorem acz:tT.DN 1 5 0 (-2727283505724623949534) 8771021701902639 21833046417591910 10915213661363582 (-9033176904479290) 627879444147144 (-474657701708170)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-2727328966673243813780) 8771020989099452 21833095532330970 10915263663367970 (-9032552618949878) 627026335157726 (-474676249852792)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-2727390158818319369602) 8771002440954830 21833146297052026 10915314428089026 (-9032619199427494) 627039990713390 (-474639114988532)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-5454567005459500570088) 17542043384540327 43666092787229306 21830427298752794 (-18066353789117978) 1255758886914780 (-949315402373772)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-5454657927356740298580) 17542041958933953 43666191016707426 21830527302761570 (-18065105218059154) 1254052668935944 (-949352498663016)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-5454780311646891410224) 17542004862644709 43666292546149538 21830628832203682 (-18065238379014386) 1254079980047272 (-949278228934496)=true:=by decide+kernel
private theorem eyS(G:ℤ):2*G*a8i.aeP tT (tT.aux1*1)=210235302376320*G:=by
 change 2*G*(481*(481-1)*(455291281+1))=_;ring
private theorem eyT(G:ℤ):2*G*a8i.aeP tT (tT.aux1*2)=420470604290880*G:=by
 change 2*G*(481*(481-1)*(910582562+1))=_;ring
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau G:ℤ)(ng:0<=G)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=537680)(ec:E+3*n₃<=299639)
  (tight42:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(upper:t<=434716)(ht:tau<=t)
  (row:310955352844<=1000000*t+1244463*(n₀+n₁)-1029985*n₃-54119*tau+71490*E+23969*G):
  MC q G t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 ·apply sN.agm Xj;linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acz,eyS];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acC,eyT];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acA,eyS];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acD,eyT];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   ·rw [sN.CI acB,eyS];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   ·rw [sN.CI acE,eyT];linarith only[ng,row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem Tr{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (pass:MC q (ubQ.ub2.a9u f).card ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 have abl:ubQ.ub2.a9u f=(sN.OL f).filter (a8i.bNu f):=by
  ext i
  simp only[ubQ.ub2.a9u,sN.OL,uc1.exceptions,Finset.mem_filter,a8i.bNu]
 rw[abl] at pass
 exact a8i.iUQ adI rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end ProximityPrize.SubmissionBinaryLower.eoW
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucZ ucK
open udD (G_val)
section
open lY ujF
open LG BE
open udj (three regular)
open ucg (count ueQ)
open Ef (tM)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
private theorem nRD(t a b v e τ:ℤ)
  (an:0<=a)(bn:0<=b)(vn:0<=v)(d:τ<=t)
  (cash:1000000*t+1241726*(a+b)+71386*(e+v)<=310848071840+1098115*v+54409*τ)
  (up:2097163+11*v<=7*t+8*(a+b))
  (tg:¬ (962698*t+1283490*(a+b)+135650*(e+v)<=332517884818+1010960*v /\
    932403*t+1200595*(a+b)+47809*(e+v)<=301932633084+1104227*v /\
    945591*t+1241726*(a+b)+71386*(e+v)<=310848071840+1098115*v)):
  332517884818<=1000000*t+1283490*(a+b)-875310*v-37302*τ+135650*e \/
  301932633084<=1000000*t+1200595*(a+b)-1056418*v-67597*τ+47809*e:=by
 by_contra! jR
 apply tg
 refine⟨?_,?_,?_⟩<;>linarith only[an,bn,vn,d,cash,jR.1,jR.2]
theorem jd6(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (many:¬(945881*(f.WF-5242874)+1244463*(count f.k 0+count f.k 1)+71490*(tM f+count f.k 3)+23969*(ubQ.ub2.a9u f).card<=310955352844+1101475*count f.k 3)):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain⟨den,_,red,_⟩:=dsG f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:310955352844<=1000000*((f.WF:ℤ)-5242874)+1244463*((count f.k 0:ℤ)+count f.k 1)-
   1029985*count f.k 3-54119*den.natDegree+71490*tM f+
   23969*(ubQ.ub2.a9u f).card:=by omega
 have pass:=eoW.abt q hq _ _ _ _ (tM f) _ (ubQ.ub2.a9u f).card
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   eoW.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
theorem lbA(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (up:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ ((962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(tM f+count f.k 3)<=332517884818+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(tM f+count f.k 3)<=301932633084+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3))):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have h:=window.height
 obtain⟨den,_,red,_⟩:=dsG f window.weightCap (by omega)
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 by_cases cash:1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3+54409*den.natDegree
 case neg=>exact leM hq window plane tight42 native gap cap up den red cash
 have row:=nRD ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (by exact_mod_cast cash) (by omega) (by omega)
 rcases row with row|row
 ·have pass:=exK.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   exK.Tr hq f window cap upper (by omega) den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT acI acH
  omega
 ·have pass:=eoV.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   eoV.Tr hq f window cap upper (by omega) den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT acI acH
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailBridge47
section UnitTailFinish65
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucZ ucK
open udD (G_val)
section
open lY ubQ sY ujF
open LG BE
open udj (three regular)
open ucg (count ueQ)
open Ef (tM)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
open ubQ.ub2 Hv lY.pX NQ
theorem mKY{u₀ u₁:I->K}{q:ℕ}{f:ucZ.Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:Hz f z P Az)
  (cap: ∀ i,d.D.k i<=3):
  (ac7 d.D).card<=tM f+count f.k 3:=by
 have sub:ac7 d.D⊆uc1.exceptions f∪uc1.forced f:=by
  intro i hi
  obtain⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact(d.slopeFibre i).mp ((co8 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:tM f=B.card-(regular f).card:=rfl
 change (ac7 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
def flT{D:kA}(s:pX D):Prop:=
 ∃f:DF s,¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=320796000+1197*D.n3/\D.gj 1≠0 /\
 1000*cost D+1278*(2*D.n0+D.n1)<=319555000+1210*D.n3
theorem maW(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:pX d.D)(ab:flT s):
  PC u₀ u₁ q S P Az (uhT q)\/ui1 s:=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=mKY d low.orderCap
 have wu:=up
 rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:fmU d.D
 ·by_cases flat:t.C0.derivative=0
  ·exact Or.inr ⟨t,flat,ng,up,sh,mid,sm⟩
  left
  have pay78:=t.iAH (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at pay78
  norm_num[wY] at pay78
  have pay80:=t.iAI (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2] at pay80 short41b
  norm_num[wY] at pay80 short41b
  have nze:=t.nuz (algebraMap K (AlgebraicClosure K)) flat
  rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at nze
  norm_num[wY] at nze
  have pg:=hXO d low.orderCap
  obtain⟨ta,top,high,sc,sv,ab1,ab2,jS⟩:=nze
  have pass:=exL.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (tM f) den.natDegree (a9u f).card (d.D.gj 2).natDegree t.C0.natDegree t.E.natDegree
    (ac7 d.D).card (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by exact_mod_cast tight) (by clear* -pay78 wl;omega) (by clear* -pay80 wl;omega)
    (by exact_mod_cast ta) (by clear* -top wl;omega) (by exact_mod_cast high)
    (by clear* -sc wl;omega) (by clear* -sv wl;omega) (by exact_mod_cast ab1)
    (by exact_mod_cast ab2) (by clear* -jS pg wl;omega)
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
    exL.Tr hq f window cap upper (by clear* -ev threeCount;omega) den red S P Az native gap (by clear* -ev threeCount;omega) pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
  unfold uhT acI acH
  clear* -hq;omega
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at sm
 rcases ecn hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have ca:(f.WF:ℤ)-5242874+2*((count f.k 0:ℤ)+count f.k 1)<=537680:=by clear*-plane wl;omega
 have cb:(tM f:ℤ)+3*(count f.k 3:ℤ)<=299639:=by clear*-ev threeCount;omega
 have cc:1000*((f.WF:ℤ)-5242874)+1317*((count f.k 0:ℤ)+count f.k 1)<=324779000+1145*(count f.k 3:ℤ):=by clear*-tight42 wl;omega
 have cd:(f.WF:ℤ)-5242874<=434716:=by clear*-upper;omega
 have ce:(den.natDegree:ℤ)<=(f.WF:ℤ)-5242874:=by clear*-w;omega
 have cf:(three f).card<=99880:=by clear*-cb threeCount;omega
 have cg:5939999900000000000*q+2097152*(42*q)<=uhT q:=by
  unfold uhT acI acH
  clear*-hq;omega
 by_cases small0:1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(tM f:ℤ)<297493000000
 case neg=>
  have row:297493000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)-1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(tM f:ℤ):=le_of_not_gt small0
  have pass:=u51.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   u51.Tr hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
 by_cases small1:1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(tM f:ℤ)<303681920112
 case neg=>
  have row:303681920112<=1000000*((f.WF:ℤ)-5242874)+2475327*(count f.k 0:ℤ)+1237537*(count f.k 1:ℤ)-1099190*(count f.k 3:ℤ)-63112*(den.natDegree:ℤ)+48622*(tM f:ℤ):=le_of_not_gt small1
  have pass:=flL.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   flL.Tr hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
 by_cases hotRow75:1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(tM f:ℤ)<303721233675
 case neg=>
  have row:303721233675<=1000000*((f.WF:ℤ)-5242874)+2457319*(count f.k 0:ℤ)+1228544*(count f.k 1:ℤ)-1085106*(count f.k 3:ℤ)-63156*(den.natDegree:ℤ)+50796*(tM f:ℤ):=le_of_not_gt hotRow75
  have pass:=eoT.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   eoT.Tr hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
 by_cases cold80:(0<(-1432385774)+2183*((f.WF:ℤ)-5242874)+4940*(count f.k 3:ℤ)+1292*(tM f:ℤ)\/0<(-387133588)+1292*(tM f:ℤ)\/0<=3076085838469-10000000*((f.WF:ℤ)-5242874)-24870083*(count f.k 0:ℤ)-12433986*(count f.k 1:ℤ)+10724534*(count f.k 3:ℤ)-609762*(tM f:ℤ)+575879*(den.natDegree:ℤ))
 case neg=>
  have pass:=fFR.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce cold80
  have few80:(three f).card<=99879:=by clear*-cb threeCount;omega
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   fFR.Tr hq f window cap upper few80 den red S P Az native gap cold80 pass
  have cg80:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg80⟩
 rcases cold80 with first80|second80|cold80
 ·have w1:2097163+11*(count f.k 3:ℤ)<=7*((f.WF:ℤ)-5242874)+8*((count f.k 0:ℤ)+count f.k 1):=by clear*-wu wl;omega
  exfalso;linarith only[first80,cb,cd,cc,w1,Int.natCast_nonneg (tM f)]
 ·exfalso;linarith only[second80,cb,Int.natCast_nonneg (count f.k 3)]
 by_cases direct76:1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(tM f:ℤ)<296802022469
 case neg=>
  have row:296802022469<=1000000*((f.WF:ℤ)-5242874)+2389827*(count f.k 0:ℤ)+1194786*(count f.k 1:ℤ)-1092226*(count f.k 3:ℤ)-75685*(den.natDegree:ℤ)+33948*(tM f:ℤ):=le_of_not_gt direct76
  have pass:=fRI.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   fRI.Tr hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
 by_cases tagRow76:1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(tM f:ℤ)<450325118832
 case neg=>
  have row:450325118832<=1000000*((f.WF:ℤ)-5242874)+2703115*(count f.k 0:ℤ)+1351504*(count f.k 1:ℤ)+190079*(count f.k 3:ℤ)-13118*(den.natDegree:ℤ)+514859*(tM f:ℤ):=le_of_not_gt tagRow76
  have pass:=eJJ.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    ca cb cc cd ce saved row
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   eJJ.Tr hq f window cap upper cf den red S P Az native gap pass
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
 by_cases uzP:1000000*((f.WF:ℤ)-5242874)+2297518*(count f.k 0:ℤ)+1155158*(count f.k 1:ℤ)-
   1107443*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<288991*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=319555000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2] at sh
   norm_num[wY] at sh
   clear*-sh wl;omega
  have pass:=drE.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uzP)
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   drE.Tr hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg72⟩
 by_cases uz75:1000000*((f.WF:ℤ)-5242874)+2254000*(count f.k 0:ℤ)+1127000*(count f.k 1:ℤ)-
   1068800*(count f.k 3:ℤ)-95867*(den.natDegree:ℤ)<289366*1000000
 case neg=>
  have csh:1000*((f.WF:ℤ)-5242874)+1278*(2*(count f.k 0:ℤ)+(count f.k 1:ℤ))<=319555000+1210*(count f.k 3:ℤ):=by
   have sh:=short41b
   rw[cost,d.weight,afE.1,afE.2.1,afE.2.2.2] at sh
   norm_num[wY] at sh
   clear*-sh wl;omega
  have pass:=dFr.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce csh small0 (le_of_not_gt uz75)
  obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
   dFr.Tr hq f window cap upper cf den red S P Az native gap pass
  have cg72:5939900000000000000*q+2097152*(42*q)<=uhT q:=by clear*-cg;omega
  refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg72⟩
 have jck:¬(1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(tM f:ℤ)<300476489651):=by
  intro fin
  apply sm
  have hit:(↑(ac7 d.D).card:ℤ)<=(↑(tM f):ℤ)+count f.k 3:=by exact_mod_cast tight
  exact⟨by linarith only[hit,small0],by linarith only[hit,small1],by linarith only[hit,fin],uzP,uz75,by linarith only[hit,hotRow75],by linarith only[hit,tagRow76],by linarith only[hit,direct76],by linarith only[hit,cold80]⟩
 have row:300476489651<=1000000*((f.WF:ℤ)-5242874)+2449384*(count f.k 0:ℤ)+1224559*(count f.k 1:ℤ)-1102810*(count f.k 3:ℤ)-68473*(den.natDegree:ℤ)+40456*(tM f:ℤ):=le_of_not_gt jck
 have pass:=hCJ.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   ca cb cc cd ce saved row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  hCJ.Tr hq f window cap upper cf den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans cg⟩
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitTailFinish65

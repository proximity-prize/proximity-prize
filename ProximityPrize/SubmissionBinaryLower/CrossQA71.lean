import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.dIg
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma nV4:oN 1048575 2760 11905 2761 = ![3812941,7015811440,0,7356600972792280,15230003163923217670,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2760 11905 11905 = ![29054953,192102866716,0,201434225131156780,1622727016903783659310,0,0,0]:=by
 apply Iq 1048575 2760 11905 2761 4572 0 2760 0 2761 0 0 (by decide) _ _ nV4
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2760 11905 11906 = ![29057713,192135724516,0,201468678994984360,1623137190152650999210,0,0,0]:=by
 rw[show (11906:ℕ)=11905+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2760 11905 14666 = ![32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740]:=by
 apply Iq 1048575 2760 11905 11906 1380 1 2760 2 2758 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS2:oN 1048575 2759 11901 2760 = ![3810180,7008191080,0,7348610457615460,15207949342035194470,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2759 11901 11902 = ![29037529,191937275210,0,201260590054407959,1620914800553598081320,0,0,0]:=by
 apply Iq 1048575 2759 11901 2760 4571 0 2759 0 2760 0 0 (by decide) _ _ nS2
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2759 11901 14660 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 apply Iq 1048575 2759 11901 11902 1379 1 2758 2 2758 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2759 11901 14661 = ![32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660]:=by
 rw[show (14661:ℕ)=14660+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,742,11258590472,140,165,427681,7622675699,(if q=1 then 18879169019 else 33948095739),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4010 22945 24628238539 237952528 q (778663703*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.dIg
namespace ProximityPrize.SubmissionBinaryLower.dIg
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def tT:sN.qZ:=
 ⟨4010,2760,1233,57,1,11905,22945,24628366789,237959277,778547783,778663703,5936200000000000000,true,134745683358,3,
  ⟨true,740,10870363214,145,166,427680,7603734846,18472000908,0,0⟩,⟨true,740,10870363214,145,166,427680,7603734846,33143229943,0,0⟩,
  32866513,240985488456,3505999940,252691313210177400,2281783258943856599380,48840608459332458970,46578085226440,4839155940740,
  32843569,240735148390,3502191140,252428812923550219,2278638845197506447150,48771024278246329570,46511724506800,4832147749660,
  32625459395,121098248890560,32616635465,121051750070180,32598311695,120963022322050,32643793946,121187053072050,32598311695,120963022322050,59425314866,267674237083218,59358231959,267271322934370,33679340318,126231096305762,33614314760,125909067685430⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 15377352375 2760 15372109500 2759 17012473251 (-2466) (-2352) (-2464)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-7261050492264722630280) 25570046964234861 57054810147690802 28523126730373402 (-28419582420025198) 1783377179408 (-2965283949935260)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-7261792919536477949208) 25570045749022808 57055155205611700 28523473144253280 (-28419172656198088) 2129225014268 (-2965413531007440)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-7262295174941456785748) 25569916167950628 57055502728141300 28523820666782880 (-28418841199186888) 2476465692668 (-2965154227937480)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-14522100975203327084492) 51140093895626153 114109620222097562 57046253424110302 (-56839164803546798) 3566754356572 (-5930567896061720)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-14523585829746837722348) 51140091465202047 114110310337939358 57046946251870058 (-56838345275892578) 4258450026292 (-5930827058206080)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-14524590340556795395428) 51139832303057687 114111005382998558 57047641296929258 (-56837682361870178) 4952931383092 (-5930308452066160)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:284139*1000000<=1000000*t+2231880*n₀+1115773*n₁-1113741*n₃-115585*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

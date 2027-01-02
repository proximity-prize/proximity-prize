import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.flL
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
private lemma cpy:oN 1048575 1864 14759 1865 = ![1740045,2162295920,0,2267328363166040,3170291883796915430,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 1864 14759 14759 = ![25780908,201977931968,0,211788986532121928,2093865388849387646738,0,0,0]:=by
 apply Iq 1048575 1864 14759 1865 6447 0 1864 0 1865 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpx:oN 1048575 1864 14759 14760 = ![25782772,202005442744,0,211817833642329812,2094291143348945806694,0,0,0]:=by
 rw[show (14760:ℕ)=14759+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 1864 14759 16624 = ![27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740]:=by
 apply Iq 1048575 1864 14759 14760 932 1 1864 2 1862 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpl:oN 1048575 1863 14755 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 1863 14755 14756 = ![25762422,201788261682,0,211590103041216396,2091467491893371684148,0,0,0]:=by
 apply Iq 1048575 1863 14755 1864 6446 0 1863 0 1864 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpk:oN 1048575 1863 14755 16618 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 apply Iq 1048575 1863 14755 14756 931 1 1862 2 1862 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma VA:oN 1048575 1863 14755 16619 = ![27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180]:=by
 rw[show (16619:ℕ)=16618+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1351,11183741531,136,98,427748,13897109870,(if q=1 then 25078754249 else 43210047468),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5032 22215 23765674927 438792160 q (427361218*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 5037 1864=39638506107/\tH 5037 1864=159361127170938:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 5037 1863=39620782353/\tH 5037 1863=159274843054762:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 5036 1863=39603745770/\tH 5036 1863=159180300999082:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 5510 1864=48118717825/\tH 5510 1864=208446235468460:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 5508 1863=48059291358/\tH 5508 1863=208107399238290:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 5826 1864=54249009279/\tH 5826 1864=246312975717720:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 5824 1863=54184233880/\tH 5824 1863=245927133037110:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 6119 1864=60265804420/\tH 6119 1864=285295062436730:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 6116 1863=60174829230/\tH 6116 1863=284722793514802:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨5032,1864,799,1114,470,14759,22215,23768847427,441964659,425149003,425227291,5939999900000000000,true,88901597920,2,
  ⟨true,1359,10865763943,140,98,427748,13966859919,24830526710,0,0⟩,⟨true,1359,10865763943,140,98,427748,13966859919,42678717372,0,0⟩,
  27520020,228725764380,1080278404,239836092742978020,2525586937050600865080,17774307635188156514,16950918289376,1007089324740,
  27497806,228472393758,1078541156,239570414677461168,2522057624806866080970,17740634720702785962,16918805261960,1004930505180,
  39553319432,158888538730198,39535636708,158802508085262,39518618760,158708153646762,47968353357,207541833427908,47909059714,207204138817626,54349000084,246946381422650,54284138445,246559764636730,60836362399,289081557036440,60744804468,288503555514490⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 17430462225 1864 17425219350 1863 18209949839 (-1598) 630 (-658)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-3549173247380219971854) 11690436223202436 28937124982696530 14466986577105426 (-12836491480122506) 567637089539540 (-738562536579356)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-3549271158488702870836) 11690435205783614 28937225351124152 14467088204861200 (-12835693780973708) 566582505286248 (-738602442602128)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-3549404985222839556208) 11690395299760842 28937328067649400 14467190921386448 (-12835734276224588) 566624800326056 (-738522566278408)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-7098346486413079264038) 23380872418907066 57874249897328722 28933973120182410 (-25672982930051728) 1135274177743340 (-1477125071421464)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-7098542308630045062002) 23380870384069422 57874450634183966 28934176375693958 (-25671387531754132) 1133165009236756 (-1477204883467008)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-7098809962098318432746) 23380790572023878 57874656067234462 28934381808744454 (-25671468522255892) 1133249599316372 (-1477045130819568)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:303681920112<=1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end
end ProximityPrize.SubmissionBinaryLower.flL
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.eoT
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
private lemma cpy:oN 1048575 1864 14763 1865 = ![1740045,2162295920,0,2267328363166040,3170291883796915430,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 1864 14763 14763 = ![25788366,202088015778,0,211904417656243686,2095569209982239685558,0,0,0]:=by
 apply Iq 1048575 1864 14763 1865 6449 0 1864 0 1865 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpx:oN 1048575 1864 14763 14764 = ![25790230,202115534010,0,211933272584626770,2095995195289959154650,0,0,0]:=by
 rw[show (14764:ℕ)=14763+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 1864 14763 16628 = ![27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740]:=by
 apply Iq 1048575 1864 14763 14764 932 1 1864 2 1862 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpl:oN 1048575 1863 14759 1864 = ![1738180,2158819560,0,2263683140717220,3163497189152314950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 1863 14759 14760 = ![25769876,201898264088,0,211705448807146308,2093169707059326801750,0,0,0]:=by
 apply Iq 1048575 1863 14759 1864 6448 0 1863 0 1864 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpk:oN 1048575 1863 14759 16622 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 apply Iq 1048575 1863 14759 14760 931 1 1862 2 1862 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma VA:oN 1048575 1863 14759 16623 = ![27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180]:=by
 rw[show (16623:ℕ)=16622+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1372,10980931021,138,97,427749,14103270351,(if q=1 then 25082104220 else 43113667002),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5000 22219 23677701791 445309968 q (421113805*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 5000 1864=39010332280/\tH 5000 1864=155886149937590:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 5000 1863=38992910964/\tH 5000 1863=155801729614126:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 4999 1863=38976012280/\tH 4999 1863=155708571512810:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 5473 1864=47425282769/\tH 5473 1864=204285362718322:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 5471 1863=47366469540/\tH 5471 1863=203951786689722:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 5826 1864=54249009279/\tH 5826 1864=246312975717720:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 5824 1863=54184233880/\tH 5824 1863=245927133037110:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 6082 1864=59488343807/\tH 6082 1864=280160165429848:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 6079 1863=59398164820/\tH 6079 1863=279595696852730:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨5000,1864,825,1098,481,14763,22219,23680948541,448556717,418907285,418985573,5939999900000000000,true,92377312225,2,
  ⟨true,1379,10748722039,141,97,427749,14174912996,24921537883,0,0⟩,⟨true,1379,10748722039,141,97,427749,14174912996,42756713011,0,0⟩,
  27527478,228842804638,1080278404,239958818224561378,2527515164219211826268,17778838646898053714,16955239402992,1007089324740,
  27505260,228589337700,1078541156,239693039164502280,2523983711589416989260,17745158445873396762,16923119426584,1004930505180,
  39010332280,155886149937590,38992910964,155801729614126,38976012280,155708571512810,47574782109,205180263058050,47515836520,204845553964330,54229022305,246186424957490,54164264148,245800736983290,59823916519,282373018892072,59733393564,281805185048666⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,u0W,u0V,u0U,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 17434656525 1864 17429413650 1863 18224510799 (-1650) 546 (-688)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-3499159927828728617708) 11521925090460360 28312449819551270 14154672601917494 (-12493872306715194) 586492665816206 (-727719117518300)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-3499277278198152898832) 11521924072765740 28312553554918286 14154777587787126 (-12493068509675058) 585406988521598 (-727759023541072)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-3499411771282285596364) 11521884166742968 28312659613908686 14154883646777526 (-12493103605559154) 585451211906686 (-727679147217352)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-6998319847305100963370) 23043850153415460 56624899571515258 28309345170045074 (-24987744583605120) 1172985330231740 (-1455438233299352)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-6998554548043949525618) 23043848118026220 56625107042249290 28309555141784338 (-24986136989524848) 1170813975642524 (-1455518045344896)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-6998823534212214920682) 23043768305980676 56625319160230090 28309767259765138 (-24986207181293040) 1170902422412700 (-1455358292697456)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:303721233675<=1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end
end ProximityPrize.SubmissionBinaryLower.eoT
namespace ProximityPrize.SubmissionBinaryLower.eJJ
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
private lemma cpy:oN 1048575 700 26701 701 = ![246051,114823800,0,120401308673100,63240787380545775,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 700 26701 26701 = ![18459051,249642036800,0,261768392310148100,4660608534715621145775,0,0,0]:=by
 apply Iq 1048575 700 26701 701 13000 0 700 0 701 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpx:oN 1048575 700 26701 26702 = ![18459751,249660727500,0,261787990910655950,4661131836947781248625,0,0,0]:=by
 rw[show (26702:ℕ)=26701+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 700 26701 27402 = ![18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050]:=by
 apply Iq 1048575 700 26701 26702 350 1 700 2 698 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpl:oN 1048575 699 26697 700 = ![245350,114333100,0,119886773165950,62880612525540775,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 699 26697 26698 = ![18430951,249229794898,0,261336125776679401,4652386814380387189723,0,0,0]:=by
 apply Iq 1048575 699 26697 700 12999 0 699 0 700 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpk:oN 1048575 699 26697 27396 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 apply Iq 1048575 699 26697 26698 349 1 698 2 698 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma VA:oN 1048575 699 26697 27397 = ![18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950]:=by
 rw[show (27397:ℕ)=27396+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,2481,10907390691,183,67,427779,25555658698,(if q=1 then 36460952237 else 60145183188),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 9197 29501 31188471069 807377808 q (232360899*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 9196 700=57046144156/\tH 9196 700=363185407144355:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 9196 699=56967761094/\tH 9196 699=362666895283695:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 9195 699=56955140540/\tH 9195 699=362548599488265:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 10471 700=74299551256/\tH 10471 700=536156427623705:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 10469 699=74168176835/\tH 10469 699=535084270466845:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 9517 700=61175426203/\tH 9517 700=402559764104357:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 9515 699=61065122780/\tH 9515 699=401731671901705:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 13296 700=120641229806/\tH 13296 700=1097703717070255:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 13293 699=120418430279/\tH 13293 699=1095394846706237:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9197,700,304,4004,1261,26701,29501,31197435149,815889557,230412627,230442027,5939999900000000000,true,66534974440,2,
  ⟨true,2502,10734531838,186,67,427779,25768427457,36500862143,0,0⟩,⟨true,2502,10734531838,186,67,427779,25768427457,60118618637,0,0⟩,
  18704751,256259761550,57289050,268707572925301250,4847516615312964880950,1625018992139477025,1549740383100,20065459050,
  18675251,255808916048,57044050,268234827622696851,4838179257898873284398,1617800335358232025,1542856128800,19951125950,
  57058783803,363303897822117,56980383047,362785216809533,56967761094,362666895283695,74112141761,534161995772293,73981066704,533093446973355,60966186851,400532880756325,60856221300,399708533348425,118901162401,1074342392997125,118681212399,1072077435720577⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 28732003575 700 28726760700 699 28432356289 (-608) 7400 1914=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-1937635181637882091676) 4302757759177325 11631914967285986 5815637014112224 834217961441442 2220877238340862 (-56444494825950)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-1937648823022669782084) 4302757068193038 11631918708751812 5815641689602572 835189243705516 2215371242811676 (-56446605455800)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-1937650537795786126134) 4302754957563188 11631924220271812 5815647201122572 835122162705516 2215353892401676 (-56442375131100)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-3875270354871070524124) 8605515499679399 23263829884086958 11631274002983340 1668435919260362 4441754467037596 (-112888989406900)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-3875297637640645904940) 8605514117710825 23263837367018610 11631283353964036 1670378483788510 4430742475979224 (-112893210666600)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-3875301067186878593040) 8605509896451125 23263848390058610 11631294377004036 1670244321788510 4430707775159224 (-112884750017200)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:450325118832<=1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end
end ProximityPrize.SubmissionBinaryLower.eJJ
namespace ProximityPrize.SubmissionBinaryLower.fRI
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
private lemma cpy:oN 1048575 2018 13337 2019 = ![2039190,2743390280,0,2876649091155860,4354527561737183075,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpw:oN 1048575 2018 13337 13337 = ![24884573,178138821092,0,186791889909567244,1672078734079895699204,0,0,0]:=by
 apply Iq 1048575 2018 13337 2019 5659 0 2018 0 2019 0 0 (by decide) _ _ cpy
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpx:oN 1048575 2018 13337 13338 = ![24886591,178165735158,0,186820111324288041,1672455123088026968793,0,0,0]:=by
 rw[show (13338:ℕ)=13337+1 by decide,Xp,cpw]
 decide+kernel
lemma Vi:oN 1048575 2018 13337 15356 = ![26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690]:=by
 apply Iq 1048575 2018 13337 13338 1009 1 2018 2 2016 2 (-2) (by decide) _ _ cpx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpl:oN 1048575 2017 13333 2018 = ![2037171,2739315938,0,2872376840030381,4345906158965966453,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cpj:oN 1048575 2017 13333 13334 = ![24867201,177971214032,0,186616141365567269,1670123959485628888229,0,0,0]:=by
 apply Iq 1048575 2017 13333 2018 5658 0 2017 0 2018 0 0 (by decide) _ _ cpl
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
private lemma cpk:oN 1048575 2017 13333 15350 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 apply Iq 1048575 2017 13333 13334 1008 1 2016 2 2016 2 (-2) (by decide) _ _ cpj
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>lia
 ·decide+kernel
lemma VA:oN 1048575 2017 13333 15351 = ![26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752]:=by
 rw[show (15351:ℕ)=15350+1 by decide,Xp,cpk]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1240,10901559510,134,105,427741,12760469146,(if q=1 then 23659931504 else 40940720546),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4488 21409 22825190107 402856336 q (465435056*q)
   (5939999900000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma u0W:rankKerD 4488 2018=32892811213/\tH 4488 2018=122344942051160:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0V:rankKerD 4488 2017=32879686212/\tH 4488 2017=122283300079704:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0U:rankKerD 4487 2017=32863612285/\tH 4487 2017=122202042602591:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Y:rankKerD 4876 2018=39436850835/\tH 4876 2018=156701666513672:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0X:rankKerD 4874 2017=39385600219/\tH 4874 2017=156431210568032:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0a:rankKerD 5388 2018=49002409363/\tH 5388 2018=211185842449160:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0Z:rankKerD 5386 2017=48942804443/\tH 5386 2017=210845992636768:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0c:rankKerD 5658 2018=54472932958/\tH 5658 2018=244441555385960:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma u0b:rankKerD 5655 2017=54387924501/\tH 5655 2017=243932105852175:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨4488,2018,903,1172,387,13337,21409,22827827107,405468585,463369334,463454090,5939999900000000000,true,92204637098,2,
  ⟨true,1247,10586788019,138,105,427741,12815021838,23399712705,0,0⟩,⟨true,1247,10586788019,138,105,427741,12815021838,40393006608,0,0⟩,
  26922753,206692703802,1370676050,216732774730853394,2092019555658994842699,20619240717605760945,19664061027540,1383354548690,
  26901345,206461095872,1368639888,216489916480699637,2089013155543403788253,20582152447715037480,19628690859456,1380615232752,
  32892811213,122344942051160,32879686212,122283300079704,32863612285,122202042602591,39419203594,156605702968001,39367968782,156335373239809,49061576140,211537633273557,49001920724,211197348263677,54514553419,244700123505096,54429502150,244190271934001⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,u0W,u0V,u0U,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 16100869125 2018 16095626250 2017 17039811407 (-1806) 538 (-1032)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-3699172309389756578948) 12465051747652978 29788614747180076 14892447693216482 (-13615749545082186) 423737617428258 (-943466504923626)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-3699380234931184252986) 12465050752303213 29788748611913270 14892582747420274 (-13614877266879244) 423006061637004 (-943517144599482)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-3699557211544118694621) 12465000112627357 29788884672330434 14892718807837438 (-13614917798720016) 423083810446812 (-943415789909776)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-7398344610796819180612) 24930103468404611 59577229430072514 29784895354293180 (-27231499060779826) 847475233941648 (-1886933007811090)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-7398760461879674528688) 24930101477705081 59577497159538902 29785165462700764 (-27229754504373942) 846012122359140 (-1887034287162802)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-7399114415105543411958) 24930000198353369 59577769280373230 29785437583535092 (-27229835568055486) 846167619978756 (-1886831577783390)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:296802022469<=1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

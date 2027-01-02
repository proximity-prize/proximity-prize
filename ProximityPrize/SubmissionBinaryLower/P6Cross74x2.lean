import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.drF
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
private lemma uwF:oN 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,10418633544671328420,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2510 13719 13719 = ![31291500,233600625060,0,244947737477836380,2262004442123222481600,0,0,0]:=by
 apply Iq 1048575 2510 13719 2511 5604 0 2510 0 2511 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2510 13719 13720 = ![31294010,233635059750,0,244983844829754335,2262499798884184906245,0,0,0]:=by
 rw[show (13720:ℕ)=13719+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240]:=by
 apply Iq 1048575 2510 13719 13720 1255 1 2510 2 2508 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,10402045566786421470,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2509 13715 13716 = ![31272762,233406405544,0,244744083786419542,2259622223758989599419,0,0,0]:=by
 apply Iq 1048575 2509 13715 2510 5603 0 2509 0 2510 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 apply Iq 1048575 2509 13715 13716 1254 1 2508 2 2508 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410]:=by
 rw[show (16225:ℕ)=16224+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1262,11123179296,146,105,427741,12974348129,(if q=1 then 24095430273 else 41704783456),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4593 23759 25374990121 409616656 q (457461449*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uqL:rankKerD 4593 2510=41133755091/\tH 4593 2510=163832390029918:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqK:rankKerD 4593 2509=41121034484/\tH 4593 2509=163765151234692:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqM:rankKerD 4924 2510=47999897945/\tH 4924 2510=201480698365725:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma flo:rankKerD 4592 2509=41101131012/\tH 4592 2509=163659292075833:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqJ:rankKerD 4922 2509=47941733187/\tH 4922 2509=201155176263573:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqQ:rankKerD 5712 2510=66559570143/\tH 5712 2510=313583537770277:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqP:rankKerD 5710 2509=66487091365/\tH 5710 2509=313129246744205:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqO:rankKerD 5447 2510=59970113268/\tH 5447 2510=272153336694772:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqN:rankKerD 5444 2509=59878407150/\tH 5444 2509=271596447913185:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.drF
namespace ProximityPrize.SubmissionBinaryLower.drF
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
 ⟨4593,2510,1121,854,327,13719,23759,25377197371,411823905,455904580,456010000,5936200000000000000,true,137837349517,2,
  ⟨true,1265,10973886298,148,105,427741,13015648462,23987437608,0,0⟩,⟨true,1265,10973886298,148,105,427741,13015648462,41468147963,0,0⟩,
  34444060,279487712140,2637116440,293063784538514500,2963515497667451274100,41407005918785664220,39488840457600,3310240017240,
  34420302,279208883034,2633966390,292771411355711052,2959662137796996558264,41345116425173899195,39429817973260,3304968934410,
  41133755091,163832390029918,41121034484,163765151234692,41101131012,163659292075833,47913639675,200994129069365,47855544409,200669195961917,66610642500,313911298574385,66538125812,313456647641593,59970113268,272153336694772,59878407150,271596447913185⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,uqL,uqK,flo,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),uqO,uqN⟩
private lemma Xj:tT.agN 17017323675 2510 17012080800 2509 18264218089 (-2242) (-534) (-1588)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-4555591312497153449822) 15692093980218918 36291369463352396 18143413255494370 (-17227734887727508) 310510651274254 (-1436076372726660)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-4556082003047660427124) 15692092706667744 36291628072884440 18143673337883342 (-17226689098367556) 309908276464930 (-1436173829483090)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-4556431773588172511089) 15691995249911314 36291889382132140 18143934647131042 (-17226626859679656) 310093360802730 (-1435978799418380)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-9111182615002507790062) 31384187926017534 72582738847100942 36286826471191834 (-34455469737666508) 621021301867040 (-2872152742303270)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-9112163996103521744666) 31384185378915186 72583256066165030 36287346635969778 (-34453378158946604) 619816552248392 (-2872347655816130)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-9112863537184545912596) 31383990465402326 72583778684660430 36287869254465178 (-34453253681570804) 620186720923992 (-2871957595686710)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (width:0<=1241436140-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)
  (f:1<=-290366629674787+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.drF
namespace ProximityPrize.SubmissionBinaryLower.cOY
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
private lemma uwF:oN 1048575 3158 9589 3159 = ![4991220,10508181840,0,11018611518787080,26100336035126895750,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 3158 9589 9589 = ![25300375,139948582840,0,146746547934282820,964534634223743492905,0,0,0]:=by
 apply Iq 1048575 3158 9589 3159 3215 0 3158 0 3159 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 3158 9589 9590 = ![25303533,139978864902,0,146778300942459567,964839113819150319888,0,0,0]:=by
 rw[show (9590:ℕ)=9589+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 3158 9589 12748 = ![30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220]:=by
 apply Iq 1048575 3158 9589 9590 1579 1 3158 2 3156 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 3157 9585 3158 = ![4988061,10498205718,0,11008150811648991,26067301121984810688,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 3157 9585 9586 = ![25284471,139816783640,0,146608346623400255,963324591447667817940,0,0,0]:=by
 apply Iq 1048575 3157 9585 3158 3214 0 3157 0 3158 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 3157 9585 12742 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 apply Iq 1048575 3157 9585 9586 1578 1 3156 2 3156 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3157 9585 12743 = ![30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502]:=by
 rw[show (12743:ℕ)=12742+1 by decide,Xp,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.cOY
namespace ProximityPrize.SubmissionBinaryLower.cOY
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
 ⟨3127,3158,1219,89,28,9589,22221,23869748035,288367783,650155556,650288192,5939999900000000000,true,125606970467,2,
  ⟨true,887,10834392929,141,141,427705,9119299537,19951595314,0,0⟩,⟨true,887,10834392929,141,141,427705,9119299537,35344634962,0,0⟩,
  30290015,193045836900,5251596100,202422990607055120,1559916147100367681415,61500104087410603810,58651137520120,8293582517220,
  30267795,192828553798,5246609618,202195153028589193,1557541082925995434795,61416952084591646125,58571837500032,8283084311502,
  20545528228,68540422583002,20540637600,68514785911026,20525875033,68453050334903,20961523430,70285626846665,20926673302,70133786492939,43241567580,177008994041067,43186501424,176710560136627,21884935395,74196223112647,21833807282,73973020344454⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 13366185525 3158 13360942650 3157 14346393509 (-2438) (-2260) (-2382)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-5396381507890908746236) 19678582137494042 38382837223209840 19187030900718118 (-19168438690433322) 3405055639844 (-3241935915208476)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-5397654810364962932278) 19678581017585627 38383285087687198 19187479857625434 (-19167887176814562) 3802288076962 (-3242130039764342)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-5398242863874342018291) 19678386893029761 38383734898282490 19187929668220726 (-19167470207189722) 4241766681550 (-3241741606152776)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-10792763007481904036532) 39357164244720289 76765674387382972 38374061771924662 (-38336877351383542) 6810111274492 (-6483871825430470)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-10795309612430012408616) 39357162004903459 76766570116337688 38374959685739294 (-38335774324146022) 7604576148728 (-6484260074542202)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-10796485719448770580642) 39356773755791727 76767469737528272 38375859306929878 (-38334940384896342) 8483533357904 (-6483483207319070)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (width:0<=977008065+-1*t+-2436*n₀+-2436*n₁+-2258*n₃+-2380*E+-3157*tau)
  (f:0<=-274323443949975+1000000000*t+1950552863*n₀+975076301*n₁+-974036704*n₃+215508*E+-164736147*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.cOY
namespace ProximityPrize.SubmissionBinaryLower.cOq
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
private lemma uwF:oN 1048575 2984 15625 2985 = ![4456605,8865672880,0,9296318507309560,20807484898985622670,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2984 15625 15625 = ![42180685,359869378400,0,377349972748045640,3972023615473989420590,0,0,0]:=by
 apply Iq 1048575 2984 15625 2985 6320 0 2984 0 2985 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2984 15625 15626 = ![42183669,359916003400,0,377398862552970004,3972787518675932608090,0,0,0]:=by
 rw[show (15626:ℕ)=15625+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2984 15625 18610 = ![46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260]:=by
 apply Iq 1048575 2984 15625 15626 1492 1 2984 2 2982 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2983 15621 2984 = ![4453620,8856765640,0,9286978602580180,20779614623273152750,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2983 15621 15622 = ![42159093,359611931382,0,377080020292209639,3968408950314393688084,0,0,0]:=by
 apply Iq 1048575 2983 15621 2984 6319 0 2983 0 2984 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2983 15621 18604 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 apply Iq 1048575 2983 15621 15622 1491 1 2982 2 2982 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2983 15621 18605 = ![46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620]:=by
 rw[show (18605:ℕ)=18604+1 by decide,Xp,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.cOq
namespace ProximityPrize.SubmissionBinaryLower.cOq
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
 ⟨5312,2984,1060,953,293,15625,27561,29688850993,432212453,434663571,434788899,5939999900000000000,true,176700207010,2,
  ⟨true,1328,10983160815,173,104,427742,13659233503,24640297166,0,0⟩,⟨true,1328,10983160815,173,104,427742,13659233503,42452082783,0,0⟩,
  46635797,433911112284,4430608884,454988274994243172,5264645837715482790364,79523749644656932274,75839839362760,6611575550260,
  46608237,433538166562,4426156756,454597213498213771,5258727979835423936418,79422954450039702362,75743713470096,6602718784620,
  65001270212,301557200284918,64984447928,301452833484382,64957201860,301284487838802,73243697455,353680387222370,73166567678,353183761379770,97246748462,518093083504698,97153566909,517431755958516,93687447925,492593573956890,93563655603,491722900999632⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 19512932175 2984 19507689300 2983 20131458943 (-2120) (-214) (-1534)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-5867285858180738382264) 20258469007834817 47365675691694274 23680266175776322 (-22792702521754106) 289665154918780 (-1935103864372332)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-5867874661830966639624) 20258467283330048 47366021156236588 23680613656527668 (-22791185012490028) 289018639636188 (-1935267632172304)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-5868320083192552747220) 20258303515530076 47366370381156908 23680962881447988 (-22791149760540524) 289271333517212 (-1934939931843624)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-11734571702864007590556) 40516937969061397 94731351274416210 47360532297072442 (-45585404991069834) 579330309170692 (-3870207724292536)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-11735749310164464105276) 40516934520051859 94732042203500838 47361227258575134 (-45582369972541678) 578037278605508 (-3870535259892480)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-11736640152887636320468) 40516606984451915 94732740653341478 47361925708415774 (-45582299468642670) 578542666367556 (-3869879859235120)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (width:0<=616021679+-1*t+-2118*n₀+-2118*n₁+-212*n₃+-1532*E+-2983*tau)
  (f:0<=-289674825700991+1000000000*t+2338121353*n₀+1168950990*n₁+-1125027497*n₃+14279069*E+-95513410*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.cOq
namespace ProximityPrize.SubmissionBinaryLower.dud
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
private lemma uwF:oN 1048575 3386 18913 3387 = ![5737578,12951626072,0,13580744832634364,34491696688683125969,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 3386 18913 18913 = ![58316377,599178949404,0,628283971392722316,7995636438694826629134,0,0,0]:=by
 apply Iq 1048575 3386 18913 3387 7763 0 3386 0 3387 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 3386 18913 18914 = ![58319763,599242988822,0,628351121519720861,7996906449046750110719,0,0,0]:=by
 rw[show (18914:ℕ)=18913+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 3386 18913 22300 = ![64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430]:=by
 apply Iq 1048575 3386 18913 18914 1693 1 3386 2 3384 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 3385 18909 3386 = ![5734191,12940157690,0,13568719379712905,34450978505091065795,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 3385 18909 18910 = ![58290693,598813767616,0,627901050969125905,7989476910739757206235,0,0,0]:=by
 apply Iq 1048575 3385 18909 3386 7762 0 3385 0 3386 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 3385 18909 22294 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 apply Iq 1048575 3385 18909 18910 1692 1 3384 2 3384 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3385 18909 22295 = ![64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740]:=by
 rw[show (22295:ℕ)=22294+1 by decide,Xp,ulT]
 decide+kernel
end ProximityPrize.SubmissionBinaryLower.dud
namespace ProximityPrize.SubmissionBinaryLower.dud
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
 ⟨6519,3386,1297,1396,471,18913,32457,35205685111,573455937,327636193,327778405,5939999900000000000,true,293768572658,2,
  ⟨true,1762,10884847013,207,88,427758,18117166512,28999916373,0,0⟩,⟨true,1762,10884847013,207,88,427758,18117166512,48942365215,0,0⟩,
  64052261,714134668590,6472945094,748823651692292078,10415265605144038922171,139862192943449384331,133383124126252,10960313563430,
  64019805,713612759020,6467212596,748276390451879125,10405362018651642615425,139707813632504772210,133235896383504,10947373405740,
  113028277336,630975695589439,113002115985,630784515641505,112963706641,630496804419518,131876484040,776579388425870,131762364086,775683726716158,168558908217,1083505362187606,168424168825,1082353473886910,173265588690,1124989361198995,173080438268,1123380213536302⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.cbi tT 375059582:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 23382173925 3386 23376931050 3385 24689589285 (-2594) 198 (-1652)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-6144092312506249308146) 20974491317964125 50331646793047966 25163640035191908 (-24158370937459046) 331602979123224 (-1878058935152844)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-6144873288106596359390) 20974488949231340 50332191684843548 25164187769278946 (-24155658339576686) 329762966844172 (-1878298222018896)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-6145652526035428566145) 20974249662365288 50332741878536592 25164737962971990 (-24155700335857034) 330113360051924 (-1877819436184366)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-12288184606262046484720) 41948982571908445 100663293432472098 50327279993578670 (-48316741801180936) 663205957232856 (-3756117864573190)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-12289746557462740587208) 41948977834442875 100664383216063262 50328375461752746 (-48311316605416216) 659525932674752 (-3756596438305294)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-12291305033320405000718) 41948499260710771 100665483603449350 50329475849138834 (-48311400597976912) 660226719090256 (-3755638866636234)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (width:0<=1305294097+-1*t+-2592*n₀+-2592*n₁+200*n₃+-1650*E+-3385*tau)
  (f:0<=-293018401297997+1000000000*t+2399704450*n₀+1199765389*n₁+-1151716762*n₃+15768989*E+-89533873*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 ·apply sN.agm Xj;linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acz];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acC];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acA];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acD];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
 · rcases m with rfl | rfl
   ·rw[sN.CI acB];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
   ·rw[sN.CI acE];linarith only[f,d,e,k,h,l,g,j,c,a,b,width]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,942*(tM f:ℤ)+3386*G_val f.WF f.k (Az z)<=375059582)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939999900000000000*q+2097152*(42*q)):=ass.fPk adI rfl rfl n f b g m n3 d l S P Az a j h

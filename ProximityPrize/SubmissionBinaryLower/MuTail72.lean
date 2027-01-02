import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.drE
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
private lemma elD:oN 1048575 3194 16661 3195 = ![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma icj:oN 1048575 3194 16661 16661 = ![48122747,437924176494,0,459196269243808082,5154423470028350302344,0,0,0]:=by
 apply Iq 1048575 3194 16661 3195 6733 0 3194 0 3195 0 0 (by decide) _ _ elD
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ick:oN 1048575 3194 16661 16662 = ![48125941,437977391728,0,459252069402700411,5155353156475655395813,0,0,0]:=by
 rw[show (16662:ℕ)=16661+1 by decide,Xp,icj]
 decide+kernel
lemma Vi:oN 1048575 3194 16661 19856 = ![53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270]:=by
 apply Iq 1048575 3194 16661 16662 1597 1 3194 2 3192 2 (-2) (by decide) _ _ ick
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cofactorPrefix3194:oN 1048575 3193 16657 3194 = ![5102415,10861340730,0,11388924925289385,27276475196068077075,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ibm:oN 1048575 3193 16657 16658 = ![48099699,437630886438,0,458888732681639217,5150030519593848199803,0,0,0]:=by
 apply Iq 1048575 3193 16657 3194 6732 0 3193 0 3194 0 0 (by decide) _ _ cofactorPrefix3194
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ibo:oN 1048575 3193 16657 19850 = ![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 apply Iq 1048575 3193 16657 16658 1596 1 3192 2 3192 2 (-2) (by decide) _ _ ibm
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3193 16657 19851 = ![53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540]:=by
 rw[show (19851:ℕ)=19850+1 by decide,Xp,ibo]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,856,10924144120,185,151,427695,8796636902,(if q=1 then 19718683870 else 35040158094),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5610 29437 31577654923 274684000 q (675139767*q)
   (5939900000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma nq2:rankKerD 7048 3194=128175928409/\tH 7048 3194=749975493745062:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma nq1:rankKerD 7046 3193=128063832825/\tH 7046 3193=749102272962702:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXt:rankKerD 6716 3194=115271129079/\tH 6716 3194=649492666630150:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXs:rankKerD 6713 3193=115129000938/\tH 6713 3193=648421391426235:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.drE
namespace ProximityPrize.SubmissionBinaryLower.drE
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
 ⟨5610,3194,1400,1150,0,16661,29437,31580242423,274684000,675005619,675139767,5939900000000000000,true,261073446900,3,
  ⟨true,845,10750715077,188,153,427693,8687583502,19436201427,0,0⟩,⟨true,845,10750715077,188,153,427693,8687583502,34529719913,0,0⟩,
  53226759,528395341200,5433220774,554062059908960484,6839002191401534731845,104019783101080259779,99201102558884,8678211243270,
  53197323,527970129362,5428119956,553616193479530229,6831802348265906592849,103896514161587806162,99083544009632,8667349902540,
  77361666810,380372999254990,77343008219,380249850115246,77312276370,380048868544395,77361666810,380372999254990,77281550908,379847958622910,126663184110,737980179047790,126551986808,737117536266910,116940922985,662255783834790,116797499308,661169154348767⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 20819456625 3194 20814213750 3193 22437469219 (-2800) (-500) (-2800)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-10375143759491338414850) 35907963757839283 82967320936669858 41479381631147290 (-39766010835392014) 64704052000 (-3442990398647688)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-10376134380450089565710) 35907961789538332 82967845208346644 41479908176980902 (-39763879103868514) 593523569800 (-3443191239086060)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-10376861040134774917157) 35907760949099960 82968373653091444 41480436621725702 (-39763784738735514) 1121968314600 (-3442789369479050)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-20750287503613006004536) 71815927462481243 165934641750425094 82958763200843656 (-79532021611871278) 129408104000 (-6885980792194558)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-20752268745530508306256) 71815923525879341 165935690293778666 82959816292510880 (-79527758148824278) 1187047139600 (-6886382473071302)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-20753722064899879009150) 71815521845002597 165936747183268266 82960873182000480 (-79527569418558278) 2243936629200 (-6885578733857282)=true:=by decide+kernel
lemma abt(q:ℕ)(o:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (f:0<=n₀)(g:0<=n₁)(m:0<=n₃)(k:0<=E)(n:0<=tau)
  (d:t+2*(n₀+n₁)<=537680)(j:E+3*n₃<=299639)
  (b:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(e:t<=434716)(l:tau<=t)
  (a:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)
  (c:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<297493000000)
  (h:288991*1000000<=1000000*t+2297518*n₀+1155158*n₁-1107443*n₃-95867*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 ·apply sN.agm Xj;linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acz];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acC];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acA];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acD];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acB];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acE];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=aCF.fUy adI rfl rfl n f b g m n3 d l S P Az a j h
end ProximityPrize.SubmissionBinaryLower.drE
namespace ProximityPrize.SubmissionBinaryLower.dFr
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
private lemma elD:oN 1048575 3194 16665 3195 = ![5105610,10871545560,0,11399625449804220,27310652671368460065,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma icl:oN 1048575 3194 16665 16665 = ![48135525,438137089920,0,459419524919072760,5158143467751668241450,0,0,0]:=by
 apply Iq 1048575 3194 16665 3195 6735 0 3194 0 3195 0 0 (by decide) _ _ elD
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma icm:oN 1048575 3194 16665 16666 = ![48138719,438190317930,0,459475338474559289,5159073600653851247235,0,0,0]:=by
 rw[show (16666:ℕ)=16665+1 by decide,Xp,icl]
 decide+kernel
lemma Vi:oN 1048575 3194 16665 19860 = ![53239537,528628670674,5433220774,554306723341756762,6843481201124669782759,104042571658972647979,99222835441980,8678211243270]:=by
 apply Iq 1048575 3194 16665 16666 1597 1 3194 2 3192 2 (-2) (by decide) _ _ icm
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma cofactorPrefix3194:oN 1048575 3193 16661 3194 = ![5102415,10861340730,0,11388924925289385,27276475196068077075,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ibn:oN 1048575 3193 16661 16662 = ![48112473,437843694892,0,459111878285901769,5153748013822272038179,0,0,0]:=by
 apply Iq 1048575 3193 16661 3194 6734 0 3193 0 3194 0 0 (by decide) _ _ cofactorPrefix3194
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ibp:oN 1048575 3193 16661 19854 = ![53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540]:=by
 apply Iq 1048575 3193 16661 16662 1596 1 3192 2 3192 2 (-2) (by decide) _ _ ibn
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 3193 16661 19855 = ![53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540]:=by
 rw[show (19855:ℕ)=19854+1 by decide,Xp,ibp]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,856,10810512490,185,151,427695,8796635649,(if q=1 then 19605050987 else 34812892328),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5494 29441 31249345827 274684000 q (675140326*q)
   (5939900000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma fBC:rankKerD 5494 3194=73838455940/\tH 5494 3194=357526648647550:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma idy:rankKerD 5494 3193=73820715025/\tH 5494 3193=357410651469710:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma idw:rankKerD 5493 3193=73790724068/\tH 5493 3193=357217896022735:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma idv:rankKerD 5492 3193=73760739498/\tH 5492 3193=357025210743342:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma nq2:rankKerD 7048 3194=128175928409/\tH 7048 3194=749975493745062:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma nq1:rankKerD 7046 3193=128063832825/\tH 7046 3193=749102272962702:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXt:rankKerD 6716 3194=115271129079/\tH 6716 3194=649492666630150:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma hXs:rankKerD 6713 3193=115129000938/\tH 6713 3193=648421391426235:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.dFr
namespace ProximityPrize.SubmissionBinaryLower.dFr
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
 ⟨5494,3194,1468,1222,0,16665,29441,31252095327,274684000,675006178,675140326,5939900000000000000,true,279204864666,3,
  ⟨true,845,10638985957,188,153,427693,8687582250,19324471055,0,0⟩,⟨true,845,10638985957,188,153,427693,8687582250,34306259169,0,0⟩,
  53239537,528628670674,5433220774,554306723341756762,6843481201124669782759,104042571658972647979,99222835441980,8678211243270,
  53210097,528203328312,5428119956,553860720048135981,6836277747747975501273,103919281325119256962,99105256489456,8667349902540,
  73838455940,357526648647550,73820715025,357410651469710,73790724068,357217896022735,73838455940,357526648647550,73760739498,357025210743342,124765536102,723012994957358,124655469344,722163603284446,115271129079,649492666630150,115129000938,648421391426235⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,fBC,idy,idw,fBC,idv,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),hXt,hXs⟩
private lemma Xj:tT.agN 20823650925 3194 20818408050 3193 22380152219 (-2936) (-492) (-2936)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-10391089135880162355120) 35916615790810566 80967000568609012 40479223801165926 (-38388570957430824) 69422254352 (-3442993229601678)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-10392262834213558766994) 35916613822036977 80967550644582338 40479776096470070 (-38386266011963544) 623936416676 (-3443194070040050)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-10392977884854233112641) 35916412981598605 80968104756643314 40480330208531046 (-38386173156672672) 1178048477652 (-3442792200433040)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-20782178256367015060892) 71833231528411035 161934001017266970 80958447542362712 (-76777141857989610) 138844508704 (-6885986454102538)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-20784525653033807884640) 71833227590863857 161935101169213622 80959552132971000 (-76772531967055050) 1247872833352 (-6886388134979282)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-20785955754315156575934) 71832825909987113 161936209393335574 80960660357092952 (-76772346256473306) 2356096955304 (-6885584395765262)=true:=by decide+kernel
lemma abt(q:ℕ)(o:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (f:0<=n₀)(g:0<=n₁)(m:0<=n₃)(k:0<=E)(n:0<=tau)
  (d:t+2*(n₀+n₁)<=537680)(j:E+3*n₃<=299639)
  (b:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(e:t<=434716)(l:tau<=t)
  (a:1000*t+1278*(2*n₀+n₁)<=319555000+1210*n₃)
  (c:1000000*t+2416768*n₀+1208279*n₁-1107703*n₃-74453*tau+33295*E<297493000000)
  (h:289366*1000000<=1000000*t+2254000*n₀+1127000*n₁-1068800*n₃-95867*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 ·apply sN.agm Xj;linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acz];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acC];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acA];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acD];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
 · rcases o with rfl | rfl
   ·rw[sN.CI acB];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
   ·rw[sN.CI acE];linarith only[h,f,g,m,k,n,j,l,e,b,d,a,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=aCF.fUy adI rfl rfl n f b g m n3 d l S P Az a j h

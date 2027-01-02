import ProximityPrize.SubmissionBinaryLower.FourTight69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.b9W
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
private lemma uwF:oN 1048575 2770 13965 2771 = ![3840606,7092319080,0,7436824933151460,15451863004855446015,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2770 13965 13965 = ![34853583,266593406926,0,279543135176049610,2631873781968746009170,0,0,0]:=by
 apply Iq 1048575 2770 13965 2771 5597 0 2770 0 2771 0 0 (by decide) _ _ uwF
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2770 13965 13966 = ![34856353,266632089976,0,279583697251368295,2632440231350571445195,0,0,0]:=by
 rw[show (13966:ℕ)=13965+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130]:=by
 apply Iq 1048575 2770 13965 13966 1385 1 2770 2 2768 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uvX:oN 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,15429568627079656465,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2769 13961 13962 = ![34834079,266383725390,0,279323268401945389,2629230829057082255785,0,0,0]:=by
 apply Iq 1048575 2769 13961 2770 5596 0 2769 0 2770 0 0 (by decide) _ _ uvX
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 apply Iq 1048575 2769 13961 13962 1384 1 2768 2 2768 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720]:=by
 rw[show (16731:ℕ)=16730+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,742,10978752040,156,167,427679,7631269989,(if q=1 then 18607924877 else 33401314378),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 4667 25045 26760701809 238220000 q (777779316*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma uqL:rankKerD 4676 2770=46186476111/\tH 4676 2770=191307663202020:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqK:rankKerD 4676 2769=46173723914/\tH 4676 2769=191235951347460:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqM:rankKerD 4677 2770=46208553533/\tH 4677 2770=191428846781587:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqJ:rankKerD 4675 2769=46151658615/\tH 4675 2769=191114863310695:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqQ:rankKerD 5951 2770=78835450836/\tH 5951 2770=391731396932745:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqP:rankKerD 5949 2769=78754430180/\tH 5949 2769=391195144667105:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqO:rankKerD 5393 2770=63438284811/\tH 5393 2770=292178418698223:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uqN:rankKerD 5390 2769=63342204845/\tH 5390 2769=291587257995500:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.b9W
namespace ProximityPrize.SubmissionBinaryLower.b9W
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
def aEM:sN.qZ:=
 ⟨4667,2770,1299,797,0,13965,25045,26762495059,238220000,777662976,777779316,5936200000000000000,true,173974038161,3,
  ⟨true,741,10507889457,163,168,427678,7612092350,18117884655,0,0⟩,⟨true,741,10507889457,163,168,427678,7612092350,32430822756,0,0⟩,
  38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,
  38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,
  45988028658,190219341530517,45975335627,190148022513423,45953320179,190027400184700,45988028658,190219341530517,45931310270,189906829545925,79273165596,394682347905780,79191841550,394143050570820,65301626845,303772132532660,65203792824,303163981405545⟩
abbrev OO:=aEM.OO
abbrev KX:=aEM.KX
abbrev MC:=aEM.MC
private lemma adI:sN.Cert aEM:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
lemma bJV:aEM.agN 17547902625 2770 17542659750 2769 19229314509 (-2598) (-1004) (-2598)=true:=by decide+kernel
lemma cwa:aEM.DN 1 5 0 (-8654262385558959134056) 30070160938384398 68473341462825932 34232385264300466 (-32903536780513118) 43912798920 (-2983408007847470)=true:=by decide+kernel
lemma cwb:aEM.DN 1 42 0 (-8655004316243073316698) 30070159507677315 68473707280822640 34232752711440326 (-32902313321258686) 412988672046 (-2983539002776230)=true:=by decide+kernel
lemma cwc:aEM.DN 1 42 37 (-8655517781011866047353) 30070028512748555 68474076063415340 34233121494033026 (-32902170804814086) 781771264746 (-2983276870970060)=true:=by decide+kernel
lemma ugzRm20:aEM.DN 2 10 0 (-17308524759989776298892) 60140321838101037 136946682837601150 68464770484581114 (-65807073518715106) 87825597840 (-5966816011858490)=true:=by decide+kernel
lemma cwf:aEM.DN 2 84 0 (-17310008621358004664176) 60140318976686871 136947414473594566 68465505378860834 (-65804626600206242) 825977344092 (-5967078001716010)=true:=by decide+kernel
lemma cwg:aEM.DN 2 84 74 (-17311035550895590125486) 60140056986829351 136948152038779966 68466242944046234 (-65804341567317042) 1563542529492 (-5966553738103670)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:287910207163<=1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl bJV;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 ·apply sN.agm bJV;linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI cwa];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI ugzRm20];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI cwb];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI cwf];linarith only[f,d,e,k,h,l,g,j,c,a,b]
 · rcases m with rfl | rfl
   ·rw[sN.CI cwc];linarith only[f,d,e,k,h,l,g,j,c,a,b]
   ·rw[sN.CI cwg];linarith only[f,d,e,k,h,l,g,j,c,a,b]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
namespace F78
def aEM:sN.qZ:=
 ⟨4676,2770,1291,1012,1,13965,25045,26832018611,238819277,775737862,775854202,5936200000000000000,true,172662437634,3,
  ⟨true,742,10937889943,157,167,427679,7631184249,18566977040,0,0⟩,⟨true,742,10937889943,157,167,427679,7631184249,33319461709,0,0⟩,
  38692803,323752354156,3544239930,339478571179267000,3525919828241699744485,57047682488022883965,54404968505580,4909657883130,
  38667759,323446135350,3540403480,339157477848779109,3521545452869068004445,56969225724740183740,54330146224000,4902573239720,
  46186476111,191307663202020,46173723914,191235951347460,46151658615,191114863310695,46208553533,191428846781587,46151658615,191114863310695,79302390908,394879606478617,79221046620,394340105771025,71363414381,342368796500788,71259980360,341705214867465⟩
abbrev MC:=aEM.MC
private lemma adI:sN.Cert aEM:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
lemma bJV:aEM.agN 17547902625 2770 17542659750 2769 19222335655 (-2582) (-558) (-2580)=true:=by decide+kernel
lemma cwa:aEM.DN 1 5 0 (-8633446889959690537382) 29995721094184872 68458516827836364 34224983439130810 (-32910007510789730) 2897670725442 (-2976022404242170)=true:=by decide+kernel
lemma cwb:aEM.DN 1 42 0 (-8634176803236588757306) 29995719663477789 68458880364992862 34225348609119434 (-32908604605474244) 3262270344488 (-2976153399170930)=true:=by decide+kernel
lemma cwc:aEM.DN 1 42 37 (-8634689277366477640861) 29995588668549029 68459246876407162 34225715120533734 (-32908525398127544) 3628497861488 (-2975891267364760)=true:=by decide+kernel
lemma ugzRm20:aEM.DN 2 10 0 (-17266893768790457193104) 59991442149701985 136917033567422610 68449966834142100 (-65820014979154986) 5795341447204 (-5952044804647890)=true:=by decide+kernel
lemma cwf:aEM.DN 2 84 0 (-17268353595344253632952) 59991439288287819 136917760641735606 68450697174119348 (-65817209168524014) 6524540685296 (-5952306794505410)=true:=by decide+kernel
lemma cwg:aEM.DN 2 84 74 (-17269378543604031400062) 59991177298430299 136918493664564206 68451430196947948 (-65817050753830614) 7256995719296 (-5951782530893070)=true:=by decide+kernel
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

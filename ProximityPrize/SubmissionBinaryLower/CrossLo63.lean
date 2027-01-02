import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ecF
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
private lemma nV6:oN 1048575 2856 18769 2857 = ![4082653,7773371312,0,8150958936794744,17461391782348540334,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulX:oN 1048575 2856 18769 18769 = ![49535281,499229915540,0,523479939905678228,6595059575669020662566,0,0,0]:=by
 apply Iq 1048575 2856 18769 2857 7956 0 2856 0 2857 0 0 (by decide) _ _ nV6
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulY:oN 1048575 2856 18769 18770 = ![49538137,499283519804,0,523536147992725088,6596114545254803177906,0,0,0]:=by
 rw[show (18770:ℕ)=18769+1 by decide,Xp,ulX]
 decide+kernel
lemma Vi:oN 1048575 2856 18769 21626 = ![53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940]:=by
 apply Iq 1048575 2856 18769 18770 1428 1 2856 2 2854 2 (-2) (by decide) _ _ ulY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma nS4:oN 1048575 2855 18765 2856 = ![4079796,7765211720,0,8142402996693140,17436956017418359310,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ulS:oN 1048575 2855 18765 18766 = ![49510801,498897095250,0,523130952927759015,6589593205282361154360,0,0,0]:=by
 apply Iq 1048575 2855 18765 2856 7955 0 2855 0 2856 0 0 (by decide) _ _ nS4
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma ulT:oN 1048575 2855 18765 21620 = ![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=by
 apply Iq 1048575 2855 18765 18766 1427 1 2854 2 2854 2 (-2) (by decide) _ _ ulS
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2855 18765 21621 = ![53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220]:=by
 rw[show (21621:ℕ)=21620+1 by decide,Xp,ulT]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,765,10864208555,192,167,427679,7867726833,(if q=1 then 18729838236 else 33526923797),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6445 30193 32592830209 245616000 q (754383126*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end ProximityPrize.SubmissionBinaryLower.ecF
namespace ProximityPrize.SubmissionBinaryLower.ecF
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
 ⟨6445,2856,1075,1728,0,18769,30193,32596718209,245616000,754263174,754383126,5936200000000000000,true,216883191450,3,
  ⟨true,763,11037987835,189,167,427679,7847936519,18883827202,0,0⟩,⟨true,763,11037987835,189,167,427679,7847936519,33844796893,0,0⟩,
  53616505,579715053840,3884645044,607874636029310640,8261333918544156038900,82270291330678635506,78459146604776,5548243773940,
  53586313,579254644606,3880566676,607391862486668875,8252914780675815860390,82165607520511183130,78359312237360,5540478562220,
  96260099195,512610494238610,96232884705,512428122259650,96200154250,512190931329330,96260099195,512610494238610,96167429506,511953814002378,134760238420,812635809261110,134643346831,811702648207528,161370063515,1042454305671442,161194742505,1040942403046700⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 22675434375 2856 22670191500 2855 23539943489 (-2150) 1306 (-2150)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-12013219573260267572450) 40417603057347604 98739990200391116 49365711094567056 (-45978754764223784) 47035464000 (-3076082364964364)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-12013575871214843290436) 40417601074654023 98740310095557290 49366033411786900 (-45976389857518874) 371774314900 (-3076225945931376)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-12014007515447211357840) 40417457493687011 98740634529731690 49366357845961300 (-45976586932417370) 696208489300 (-3075938633097736)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-24026439130594344353408) 80835206061108895 197479980269871834 98731422123684624 (-91957509467488478) 94070928000 (-6152164725850360)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-24027151726503495789380) 80835202095721733 197480620060204182 98732066758124312 (-91952779654078658) 743548629800 (-6152451887784384)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-24028015014968231924188) 80834914933787709 197481268928552982 98732715626473112 (-91953173803875650) 1392416978600 (-6151877262117104)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:297683*1000000<=1000000*t+2446384*n₀+1223102*n₁-1143624*n₃-74742*tau+147*E):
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
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

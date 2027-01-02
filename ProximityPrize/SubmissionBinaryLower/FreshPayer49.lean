import ProximityPrize.SubmissionBinaryLower.ThinTotal69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.eca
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
private lemma u8s:oN 1048575 2800 18735 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma mF3:oN 1048575 2800 18735 18735 = ![48547368,487805129856,0,511500197914887600,6430989556672205652300,0,0,0]:=by
 apply Iq 1048575 2800 18735 2801 7967 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma mF4:oN 1048575 2800 18735 18736 = ![48550168,487857587856,0,511555204058319000,6432020096769392931300,0,0,0]:=by
 rw[show (18736:ℕ)=18735+1 by decide,Xp,mF3]
 decide+kernel
lemma Vi:oN 1048575 2800 18735 21536 = ![52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200]:=by
 apply Iq 1048575 2800 18735 18736 1400 1 2800 2 2798 2 (-2) (by decide) _ _ mF4
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u6V:oN 1048575 2799 18731 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lqg:oN 1048575 2799 18731 18732 = ![48523034,487476227210,0,511155318879221184,6425608524766471526010,0,0,0]:=by
 apply Iq 1048575 2799 18731 2800 7966 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqm:oN 1048575 2799 18731 21530 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 apply Iq 1048575 2799 18731 18732 1399 1 2798 2 2798 2 (-2) (by decide) _ _ lqg
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2799 18731 21531 = ![52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800]:=by
 rw[show (21531:ℕ)=21530+1 by decide,Xp,lqm]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1646,10951149263,188,90,427756,16930719537,(if q=1 then 27879771648 else 47295293460),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6400 29935 32169128127 534693888 q (350534723*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
lemma k3w:rankKerD 6400 2800=93288109400/\tH 6400 2800=492007170018100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3u:rankKerD 6399 2799=93229229400/\tH 6399 2799=491599431563100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma k3v:rankKerD 6400 2799=93261144400/\tH 6400 2799=491828734688100:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨6400,2800,1195,1568,496,18735,29935,32172656127,538041887,349001453,349119053,5936200000000000000,true,235474589870,2,
  ⟨true,1652,10837110224,190,90,427756,16999371816,27834384888,0,0⟩,⟨true,1652,10837110224,190,90,427756,16999371816,47170193808,0,0⟩,
  52470168,564959414056,3660626200,592402244148650200,8023977356175185716400,77287963313437753100,73707623203200,5125791346200,
  52440234,564506006610,3656706200,591926812504080984,8015727316477206242910,77187944623485803100,73612237846000,5118474013800,
  93288109400,492007170018100,93261144400,491828734688100,93229229400,491599431563100,109813266256,614846532897380,109711716135,614091861269670,135441015010,820540693016660,135323464779,819599160098812,150236277096,947069442059988,150069106005,945662475890580⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,k3w,k3v,k3u,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 22581062625 2800 22575819750 2799 23910382079 (-2390) 746 (-1398)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-5443043915417521646910) 18301153145892456 44548750249606102 22272446366186102 (-20552397761148400) 569756171312608 (-1368008597853800)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-5443478328452239245304) 18301151205603798 44549092505581528 22272790983871528 (-20550174549100256) 567980377646956 (-1368143895983200)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-5443954949650482061504) 18301015907474398 44549439151181528 22273137629471528 (-20550282748940256) 568183143566956 (-1367873154684400)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-10886087815240921444182) 36602306239344678 89097500371563402 44544892668553402 (-41104795463406444) 1139512340991392 (-2736017191787600)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-10886956641310356640970) 36602302358767362 89098184883514254 44545581903924254 (-41100349039310156) 1135960753660088 (-2736287788046400)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-10887909883706842273370) 36602031762508562 89098878174714254 44546275195124254 (-41100565438990156) 1136366285500088 (-2735746305448800)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:297478*1000000<=1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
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
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=ass.Tr adI rfl rfl n f b g m n3 d l S P Az a j h

import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.FreshPayer49
set_option Elab.async false
set_option linter.all false
section UnitFreshSplit64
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
lemma ecn(r:q=1\/q=2)(a:Xo f)
  (o:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (l:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (c: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (m: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (b:K[X][X])(j:IsReduced ((f.F.coeff 1).coeff 4) b):
  PC u₀ u₁ q S P Az (uhT q) \/
  1000000*((f.WF:ℤ)-5242874)+2434298*(count f.k 0:ℤ)+1217079*(count f.k 1:ℤ)-
   1122903*(count f.k 3:ℤ)-74742*(b.natDegree:ℤ)+31034*(tM f:ℤ)<297478*1000000:=by
 apply or_iff_not_imp_left.mpr
 intro d
 by_contra! p
 apply d
 have s:=uqZ a
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic b j).2.1
 rw[f.fw] at w
 change b.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have g:=a.weightCap
 have e:(three f).card=count f.k 3:=rfl
 have h:=eca.abt q r _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by omega) (by omega) (by omega) (by omega) (by omega) p
 obtain⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=
  eca.Tr r f a cap g (by omega) b j S P Az c m h
 refine⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
end UnitFreshSplit64
section UnitTwinPayment64
namespace ProximityPrize.SubmissionBinaryLower.fmb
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
set_option maxRecDepth 10484
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private lemma fv0:oN 1048575 1670 15347 1671 = ![1396956,1555277680,0,1630824515667160,2043015412002034690,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fvl:oN 1048575 1670 15347 15347 = ![24242714,195938413042,0,205456101607378110,2109662640404005524460,0,0,0]:=by
 apply Iq 1048575 1670 15347 1671 6838 0 1670 0 1671 0 0 (by decide) _ _ fv0
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fvZ:oN 1048575 1670 15347 15348 = ![24244384,195964042532,0,205482976048461245,2110075082451308397305,0,0,0]:=by
 rw[show (15348:ℕ)=15347+1 by decide,Xp,fvl]
 decide+kernel
lemma Vi:oN 1048575 1670 15347 17018 = ![25638834,218141607462,776940780,228737814642448050,2480150455605062835030,13183365251838941390,12572649762640,648939611980]:=by
 apply Iq 1048575 1670 15347 15348 835 1 1670 2 1668 2 (-2) (by decide) _ _ fvZ
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fnY:oN 1048575 1669 15343 1670 = ![1395285,1552487110,0,1627898395124695,2038128790696118140,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fnW:oN 1048575 1669 15343 15344 = ![24224028,195745192858,0,205253495779953238,2107164332880939567493,0,0,0]:=by
 apply Iq 1048575 1669 15343 1670 6837 0 1669 0 1670 0 0 (by decide) _ _ fnY
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma fnX:oN 1048575 1669 15343 17012 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 apply Iq 1048575 1669 15343 15344 834 1 1668 2 1668 2 (-2) (by decide) _ _ fnW
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 1669 15343 17013 = ![25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870]:=by
 rw[show (17013:ℕ)=17012+1 by decide,Xp,fnX]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,1445,10833097001,138,93,427753,14868719855,(if q=1 then 25699719704 else 43966172609),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 5182 22027 23358961903 469510400 q (399177743*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
private def tT:sN.qZ:=
 ⟨5182,1670,767,1655,550,15347,22027,23362685653,473222899,396847593,396917733,5936200000000000000,true,86082955673,2,
  ⟨true,1454,11158225875,134,92,427754,14953354046,26109482769,0,0⟩,⟨true,1454,11158225875,134,92,427754,14953354046,44743381651,0,0⟩,
  25638834,218141607462,776940780,228737814642448050,2480150455605062835030,13183365251838941390,12572649762640,648939611980,
  25616808,217890162728,775546330,228474156011688608,2476594967138010951568,13156044321555602165,12546594466060,647387124870,
  38412676858,155300851726847,38393078877,155207299634043,38377169794,155117652962090,47673699233,210068064073947,47613528775,209722389169955,51605629865,234801903404700,51541837677,234424497727788,69334903733,356252871372932,69233881135,355570984267715⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 17843600775 1670 17838357900 1669 18518658411 (-1534) 1776 (-434)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-3159321151006276999494) 10165750602513184 25250931339950910 12624148169793042 (-10442340920567340) 725652698732380 (-553361949888370)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-3159396034365385390862) 10165749654691288 25251008298885606 12624226305999880 (-10441408890523976) 724364325216374 (-553390645102580)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-3159491069007949360667) 10165720959477078 25251087445078706 12624305452192980 (-10441500522622376) 724386717294474 (-553333203079510)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-6318642294052289679642) 20331501179409560 50501862616272166 25248296307774596 (-20884681814821160) 1451305395635460 (-1106723898382290)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-6318792060770506462378) 20331499283765768 50502016534141558 25248452580188272 (-20882817754734432) 1448728648603448 (-1106781288810710)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-6318982130055634401988) 20331441893337348 50502174826527758 25248610872574472 (-20883001018931232) 1448773432759648 (-1106666404764570)=true:=by decide+kernel
lemma abt(q:ℕ)(m:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (d:0<=n₀)(e:0<=n₁)(k:0<=n₃)(h:0<=E)(l:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(g:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(c:t<=434716)(j:tau<=t)
  (f:310848071840<=1000000*t+1241726*n₀+1241726*n₁-1026729*n₃-54409*tau+71386*E):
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
end
end ProximityPrize.SubmissionBinaryLower.fmb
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
private lemma nWE(t a b v e τ:ℤ)
  (c:0<=a)(f:0<=b)(k:0<=v)(d:τ<=t)
  (g:0<=e)(h:310848071840+1098115*v+54409*τ<1000000*t+1241726*(a+b)+71386*(e+v))(j:0<=t):
  310848071840<=1000000*t+1241726*a+1241726*b-1026729*v-54409*τ+71386*e:=by
 linarith
lemma leM(r:q=1\/q=2)(a:Xo f)
  (o:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (l:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (c: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (m: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (cap: ∀ i,f.k i<=3)
  (u:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (b:K[X][X])(j:IsReduced ((f.F.coeff 1).coeff 4) b)
  (s: ¬ (1000000*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(tM f+count f.k 3)<=310848071840+1098115*count f.k 3+54409*b.natDegree)):
  PC u₀ u₁ q S P Az (uhT q):=by
 have t:=uqZ a
 have h:=a.height
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic b j).2.1
 rw[f.fw] at w
 change b.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have e:=a.weightCap
 have d:(three f).card=count f.k 3:=rfl
 have v:=a.lower
 have p:=nWE ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (tM f) b.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have g:=fmb.abt q r _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) p
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  fmb.Tr r f a cap e (by omega) b j S P Az c m g
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega

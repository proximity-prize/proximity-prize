import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftQ80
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
private lemma cp5:oN 1048575 5440 27743 5441 = ![14804961,53692658560,0,56300752603222720,229721145809299503280,0,0,0]:=awh (by decide+kernel)
private lemma cp6:oN 1048575 5440 27743 27743 = ![136138992,2066806239472,0,2167200995709789520,40526095747865795686960,0,0,0]:=avX cp5 (by decide+kernel)
private lemma cp7:oN 1048575 5440 27743 27744 = ![136144432,2066957161392,0,2167359248647259440,40530486159110023677520,0,0,0]:=avY cp6 (by decide+kernel)
private lemma Vi:oN 1048575 5440 27743 33184 = ![150941232,2504303711952,26838928160,2625949854237649200,54110481164354167565280,857315834349960776080,817600976419840,73008592476960]:=avZ cp7 (by decide+kernel)
private lemma ufa0:oN 1048575 5439 27739 5440 = ![14799520,53663059520,0,56269715804654240,229552305625086972080,0,0,0]:=awh (by decide+kernel)
private lemma cp3:oN 1048575 5439 27739 27740 = ![136100370,2065983516170,0,2166338308789088840,40505520836924697588230,0,0,0]:=avX ufa0 (by decide+kernel)
private lemma cp4:oN 1048575 5439 27739 33178 = ![150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440]:=avZ cp3 (by decide+kernel)
private lemma VA:oN 1048575 5439 27739 33179 = ![150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9344,5440,0,1747,0,27743,49503,53122179913,467840000,400517636,400746116,5939900000000000000,false,0,2,⟨true,1438,10931893686,311,115,427731,14784346841,25714143375,0,0⟩,⟨true,1438,10931893686,311,115,427731,14784346841,44037263227,0,0⟩,150941232,2504303711952,26838928160,2625949854237649200,54110481164354167565280,857315834349960776080,817600976419840,73008592476960,150891730,2503105182570,26824131360,2624693106500997480,54076541178858821810870,856716608203490457680,817029509212480,72954929417440,363607533920,2995623074084080,363556251520,2995052321336880,363469392224,2994102559050832,363607533920,2995623074084080,363382543807,2993153000049778,363607533920,2995623074084080,363382543807,2993153000049778,531987827806,4984983151331000,531592785304,4980033091170592⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-17420817766642543064800) 60432295282800790 139142205099217028 69566745521574980 (-66942710040961596) 0 (-5925942024611040)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-17420311372910805880946) 60432289699806780 139142192244846266 69566739094792122 (-66935650617761434) 0 (-5926934517471360)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-17418449279047804676306) 60431297206946460 139142192244846266 69566739094792122 (-66937563518471834) 0 (-5924948984269120)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-34841635489793882989114) 120864590414709850 278284409851018630 139133490869453126 (-133885419914778402) 0 (-11851884034425280)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-34840622702330408621406) 120864579248721830 278284384142277106 139133478015887410 (-133871301068378078) 0 (-11853869020145920)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-34836898514604406212126) 120862594263001190 278284384142277106 139133478015887410 (-133875126869798878) 0 (-11849897953741440)=true:=by decide+kernel
lemma abt(q:ℕ)(g:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (b:0<=n₀)(c:0<=n₁)(e:0<=n₃)(d:0<=E)(f:0<=tau)
  (a:cv8 t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 obtain⟨upper,a⟩:=a
 refine⟨?_,?_,?_⟩
 . rcases g with rfl | rfl
   . rw[sN.CI acz];linarith only[a,b,c,e,d,f,upper]
   . rw[sN.CI acC];linarith only[a,b,c,e,d,f,upper]
 . rcases g with rfl | rfl
   . rw[sN.CI acA];linarith only[a,b,c,e,d,f,upper]
   . rw[sN.CI acD];linarith only[a,b,c,e,d,f,upper]
 . rcases g with rfl | rfl
   . rw[sN.CI acB];linarith only[a,b,c,e,d,f,upper]
   . rw[sN.CI acE];linarith only[a,b,c,e,d,f,upper]
lemma pay{c e:I->K}{q:ℕ}(l:q=1\/q=2)
  (f:Model c e q)(b:Xo f)
  (g: ∀ i,f.k i<=3)(o:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(m:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (n:cv8 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have h:=abt q l _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) n
 refine ass.cdU adI rfl rfl rfl l f b g o n3 d m S P Az a j 53122179913 467840000 5939900000000000000 (tT.pw q) ?_ ?_ ?_ h
 . rcases l with rfl|rfl<;>decide+kernel
 . change 2*((9344:ℤ)*1476421+1747*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5440*((f.WF:ℤ)-1048574)<=(53122179913:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5440*86000<=(467840000:ℤ)+1
   omega

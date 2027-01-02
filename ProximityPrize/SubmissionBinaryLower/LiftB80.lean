import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftB80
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
private lemma cp5:oN 1048575 5104 26817 5105 = ![13033065,44347175840,0,46501317732840080,178018669610745036260,0,0,0]:=awh (by decide+kernel)
private lemma cp6:oN 1048575 5104 26817 26817 = ![123861969,1813231903560,0,1901309338294180584,34346999302892881868340,0,0,0]:=avX cp5 (by decide+kernel)
private lemma cp7:oN 1048575 5104 26817 26818 = ![123867073,1813368777528,0,1901452860902153328,34350848148670886944188,0,0,0]:=avY cp6 (by decide+kernel)
private lemma Vi:oN 1048575 5104 26817 31922 = ![136892481,2184838216528,22167072664,2290966383580455856,45479086295377406225048,682654009042480387484,651030297208368,56575909577880]:=avZ cp7 (by decide+kernel)
private lemma ufa0:oN 1048575 5103 26813 5104 = ![13027960,44321119920,0,46473996159554040,177879220300693088100,0,0,0]:=awh (by decide+kernel)
private lemma cp3:oN 1048575 5103 26813 26814 = ![123824945,1812474810470,0,1900515469557209595,34328761684871518604910,0,0,0]:=avX ufa0 (by decide+kernel)
private lemma cp4:oN 1048575 5103 26813 31916 = ![136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960]:=avZ cp3 (by decide+kernel)
private lemma VA:oN 1048575 5103 26813 31917 = ![136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ:=
 ⟨9048,5104,0,1777,0,26817,47233,50698782045,438944000,426893829,427108197,5939900000000000000,false,0,2,⟨true,1349,10999029066,295,118,427728,13872260284,24869192198,0,0⟩,⟨true,1349,10999029066,295,118,427728,13872260284,42803399530,0,0⟩,136892481,2184838216528,22167072664,2290966383580455856,45479086295377406225048,682654009042480387484,651030297208368,56575909577880,136845249,2183742268878,22154047256,2289817200462303987,45449257340271263368818,682148344641448831212,650548057533088,56531588457960,322216312164,2549075302589292,322167594948,2548559291331500,322088264868,2547723761296652,322216312164,2549075302589292,322008944995,2546888415947262,322216312164,2549075302589292,322008944995,2546888415947262,479336649485,4345045128980380,478969312843,4340590040037902⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private lemma acz:tT.DN 1 5 0 (-16893675336532105695324) 58416208036418547 135450028793711974 67720657276269670 (-64918980989651894) 0 (-5560094838993640)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-16893120355952775335944) 58416202973144334 135450017053615452 67720651406599068 (-64912601180319644) 0 (-5560914538742112)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-16891584499868487617872) 58415383273395862 135450017053615452 67720651406599068 (-64914313995420828) 0 (-5559274657305072)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-33787350633494602490292) 116832415935991845 270900057270124042 135441314393899594 (-129837961827227370) 0 (-11120189664961872)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-33786240672335941771532) 116832405809443419 270900033789930998 135441302654558390 (-129825202208562870) 0 (-11121829064458816)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-33783168960167366335388) 116830766409946475 270900033789930998 135441302654558390 (-129828627838765238) 0 (-11118549301584736)=true:=by decide+kernel
lemma abt(q:ℕ)(g:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (b:0<=n₀)(c:0<=n₁)(e:0<=n₃)(d:0<=E)(f:0<=tau)
  (a:btj t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 unfold btj at a
 refine⟨?_,?_,?_⟩
 . rcases g with rfl | rfl
   . rw[sN.CI acz];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acC];linarith only[a,b,c,e,d,f]
 . rcases g with rfl | rfl
   . rw[sN.CI acA];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acD];linarith only[a,b,c,e,d,f]
 . rcases g with rfl | rfl
   . rw[sN.CI acB];linarith only[a,b,c,e,d,f]
   . rw[sN.CI acE];linarith only[a,b,c,e,d,f]
lemma pay{c e:I->K}{q:ℕ}(l:q=1\/q=2)
  (f:Model c e q)(b:Xo f)
  (g: ∀ i,f.k i<=3)(o:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(m:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (n:btj ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC c e q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have h:=abt q l _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) n
 refine ass.cdU adI rfl rfl rfl l f b g o n3 d m S P Az a j 50698782045 438944000 5939900000000000000 (tT.pw q) ?_ ?_ ?_ h
 . rcases l with rfl|rfl<;>decide+kernel
 . change 2*((9048:ℤ)*1476421+1777*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5104*((f.WF:ℤ)-1048574)<=(50698782045:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5104*86000<=(438944000:ℤ)+1
   omega

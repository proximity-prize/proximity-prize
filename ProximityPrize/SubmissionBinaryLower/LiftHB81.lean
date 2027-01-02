import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftHB81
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
private theorem cp5:oN 1048575 5280 27961 5281 = ![13947121, 49093865920, 0, 51478575910131040, 203868030248096451160, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp6:oN 1048575 5280 27961 27961 = ![133708861, 2039593871260, 0, 2138666802868465540, 40276956133494528392560, 0, 0, 0]:=avX cp5 (by decide+kernel)
private theorem cp7:oN 1048575 5280 27961 27962 = ![133714141, 2039741505340, 0, 2138821608259964980, 40281284647046244234400, 0, 0, 0]:=avY cp6 (by decide+kernel)
private theorem Vi:oN 1048575 5280 27961 33242 = ![147653341, 2454035437260, 24539960720, 2573239818856994100, 53215483172479912859080, 787430938930137400360, 750953471239840, 64791629547920]:=avZ cp7 (by decide+kernel)
private theorem ufa0:oN 1048575 5279 27957 5280 = ![13941840, 49065982240, 0, 51449337794316880, 203713652996597686360, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp3:oN 1048575 5279 27957 27958 = ![133670341, 2038774081778, 0, 2137807192273926131, 40256384755708931244638, 0, 0, 0]:=avX ufa0 (by decide+kernel)
private theorem cp4:oN 1048575 5279 27957 33236 = ![147604261, 2452850704738, 24526021520, 2571997538156099011, 53181912189415828173558, 786867933878989722760, 750416547200320, 64742563565680]:=avZ cp3 (by decide+kernel)
private theorem VA:oN 1048575 5279 27957 33237 = ![147604261, 2452850704738, 24526021520, 2571997538156099011, 53181912189415828173558, 786867933878989722760, 750416547200320, 64742563565680]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ :=
 ⟨9424,5280,0,2080,0,27961,49081,52684284127,454080000,413424532,413646292,5939900000000000000,false,0,2,⟨true,1397,5619640348,600,154,427692,14355530275,19968827836,0,0⟩,⟨true,1397,5619640348,600,154,427692,14355530275,32763162414,0,0⟩,147653341,2454035437260,24539960720,2573239818856994100,53215483172479912859080,787430938930137400360,750953471239840,64791629547920,147604261,2452850704738,24526021520,2571997538156099011,53181912189415828173558,786867933878989722760,750416547200320,64742563565680,362165437560,2978888487024200,362112438520,2978305943432520,362026867064,2977368265461192,362165437560,2978888487024200,361941306167,2976430786484778,362165437560,2978888487024200,361941306167,2976430786484778,563038826120,5392107298994920,562630706309,5386876597473840⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private theorem acz:tT.DN 1 5 0 (-17658289350402632709604) 61020769084009070 141496874215213284 70744071957010404 (-67718926297516012) 0 (-5762392956461680)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-17657674908106662201732) 61020763622651413 141496861551419162 70744065625504026 (-67711058065273400) 0 (-5763300419257920)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-17655953520474518531252) 61019856159855173 141496861551419162 70744065625504026 (-67713203586937400) 0 (-5761484977915040)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-35316578658097535053140) 122041538020413879 282993748088161862 141488143742899014 (-135437852431227988) 0 (-11524785898984160)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-35315349773505594037396) 122041527097698565 282993722760573618 141488131079886258 (-135422115966742764) 0 (-11526600824576640)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-35311906998241306696436) 122039712172106085 282993722760573618 141488131079886258 (-135426407010070764) 0 (-11522969941890880)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uHB81 t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 unfold uHB81 at row
 obtain⟨hz0,row⟩:=row
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [sN.CI acz];linarith only[row,hn0,hn1,hv,he,hz,hz0]
   . rw [sN.CI acC];linarith only[row,hn0,hn1,hv,he,hz,hz0]
 . rcases hq with rfl | rfl
   . rw [sN.CI acA];linarith only[row,hn0,hn1,hv,he,hz,hz0]
   . rw [sN.CI acD];linarith only[row,hn0,hn1,hv,he,hz,hz0]
 . rcases hq with rfl | rfl
   . rw [sN.CI acB];linarith only[row,hn0,hn1,hv,he,hz,hz0]
   . rw [sN.CI acE];linarith only[row,hn0,hn1,hv,he,hz,hz0]
theorem pay{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (row:uHB81 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=abt q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine ass.cdU adI rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 52684284127 454080000 5939900000000000000 ⟨true,1397,5619640348,600,154,427692,14355530275,(if q=1 then 19968827836 else 32763162414),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((9424:ℤ)*1476421+2080*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5280*((f.WF:ℤ)-1048574)<=(52684284127:ℤ)
   change count f.k 3<=99879 at n3
   clear * - hi n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5280*86000<=(454080000:ℤ)+1
   rw[mul_zero,zero_mul,zero_add]; decide
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftHB81

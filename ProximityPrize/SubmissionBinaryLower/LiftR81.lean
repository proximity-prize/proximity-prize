import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ut2.LiftR81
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
private theorem cp5:oN 1048575 5858 24329 5859 = ![17166870, 67042349640, 0, 70298898252588180, 308875784197309315875, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp6:oN 1048575 5858 24329 24329 = ![125373365, 1700257086540, 0, 1782846724087731140, 29382778305197703989820, 0, 0, 0]:=avX cp5 (by decide+kernel)
private theorem cp7:oN 1048575 5858 24329 24330 = ![125379223, 1700399605822, 0, 1782996166226699137, 29386414082996656388833, 0, 0, 0]:=avY cp6 (by decide+kernel)
private theorem Vi:oN 1048575 5858 24329 30188 = ![142537305, 2151351175650, 33512592850, 2255852641551063690, 41848406757582684985155, 957867486419563386385, 913494631908020, 98166760460370]:=avZ cp7 (by decide+kernel)
private theorem ufa0:oN 1048575 5857 24325 5858 = ![17161011, 67008027618, 0, 70262909055530541, 308664959480945666613, 0, 0, 0]:=awh (by decide+kernel)
private theorem cp3:oN 1048575 5857 24325 24326 = ![125337321, 1699550814600, 0, 1782106145147899125, 29366910955551850402005, 0, 0, 0]:=avX ufa0 (by decide+kernel)
private theorem cp4:oN 1048575 5857 24325 30182 = ![142489545, 2150274098168, 33495434768, 2254723245241497413, 41820540932928803936205, 957219017600175178600, 912876203164352, 98099752432752]:=avZ cp3 (by decide+kernel)
private theorem VA:oN 1048575 5857 24325 30183 = ![142489545, 2150274098168, 33495434768, 2254723245241497413, 41820540932928803936205, 957219017600175178600, 912876203164352, 98099752432752]:=avY cp4 (by decide+kernel)
end
section
private def tT:sN.qZ :=
 ⟨8202,5858,0,1733,0,24329,47761,51682166425,503788000,372754873,373000909,5939900000000000000,false,0,2,⟨true,1549,10336442778,320,111,427735,15918981129,26253326755,0,0⟩,⟨true,1549,10336442778,320,111,427735,15918981129,44548310098,0,0⟩,142537305,2151351175650,33512592850,2255852641551063690,41848406757582684985155,957867486419563386385,913494631908020,98166760460370,142489545,2150274098168,33495434768,2254723245241497413,41820540932928803936205,957219017600175178600,912876203164352,98099752432752,286915175238,2204226303969832,286878786395,2203824921377056,286799855118,2203036899409473,286915175238,2204226303969832,286720935556,2202249069591320,286915175238,2204226303969832,286720935556,2202249069591320,441326275884,3879220469380821,440970940830,3875065209295896⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.bGu
private theorem adI:sN.Cert tT :=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inl rfl),by decide+kernel,(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel)),(lK.aa4 (by decide+kernel))⟩
private theorem acz:tT.DN 1 5 0 (-15035380515208743112284) 53111521406246437 117676185922398710 58833726330058450 (-58392209975820092) 0 (-6395307742421840)=true:=by decide+kernel
private theorem acA:tT.DN 1 42 0 (-15035642506347479185638) 53111516134133272 117676174241436624 58833720490010862 (-58385351331980478) 0 (-6396547073508256)=true:=by decide+kernel
private theorem acB:tT.DN 1 42 37 (-15033522357647217069617) 53110276803046856 117676174241436624 58833720490010862 (-58387551718732322) 0 (-6394067776486390)=true:=by decide+kernel
private theorem acC:tT.DN 2 10 0 (-30070760990084963361588) 106223042670003329 235352371529095742 117667452502277776 (-116784419794985600) 0 (-12790615467685598)=true:=by decide+kernel
private theorem acD:tT.DN 2 84 0 (-30071284972362435508296) 106223032125776999 235352348167171570 117667440822182600 (-116770702507306372) 0 (-12793094129858430)=true:=by decide+kernel
private theorem acE:tT.DN 2 84 74 (-30067044674961911276254) 106220553463604167 235352348167171570 117667440822182600 (-116775103280810060) 0 (-12788135535814698)=true:=by decide+kernel
theorem abt(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (row:uR81 t n₀ n₁ n₃ E tau):
  MC q t n₀ n₁ n₃ E tau:=by
 obtain⟨n0,n1,n2,n3,n4,n5⟩:=row
 refine⟨?_,?_,?_⟩
 . rcases hq with rfl | rfl
   . rw [sN.CI acz];linarith only[n0]
   . rw [sN.CI acC];linarith only[n3]
 . rcases hq with rfl | rfl
   . rw [sN.CI acA];linarith only[n1]
   . rw [sN.CI acD];linarith only[n4]
 . rcases hq with rfl | rfl
   . rw [sN.CI acB];linarith only[n2]
   . rw [sN.CI acE];linarith only[n5]
theorem pay{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99879)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (row:uR81 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC u₀ u₁ q S P Az (5939900000000000000*q+2097152*(42*q)):=by
 have pass:=abt q hq _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
 refine ass.cdU adI rfl rfl rfl hq f window kcap hi n3 d red S P Az native gap 51682166425 503788000 5939900000000000000 ⟨true,1549,10336442778,320,111,427735,15918981129,(if q=1 then 26253326755 else 44548310098),0,0⟩ ?_ ?_ ?_ pass
 . rcases hq with rfl|rfl<;>decide+kernel
 . change 2*((8202:ℤ)*1476421+1733*(count f.k 3:ℤ)+0*(tM f:ℤ))-1+5858*((f.WF:ℤ)-1048574)<=(51682166425:ℤ)
   change count f.k 3<=99879 at n3
   omega
 . right;change 2*(0:ℤ)*(tM f:ℤ)+5858*86000<=(503788000:ℤ)+1
   omega
end
end ProximityPrize.SubmissionBinaryLower.ut2.LiftR81

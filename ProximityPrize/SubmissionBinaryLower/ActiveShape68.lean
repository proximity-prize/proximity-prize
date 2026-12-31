import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.FlexActive60
set_option Elab.async false
set_option linter.all false
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
open ub2
open ucD.uc3
open ueX.uiv (ugR)
open ucu (nativeExceptional)
def ukD (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β
def uADa (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ueX.uiv.Exc73.ugR (D.W_F-5242874) D.n0 D.n1 D.n3 0 (ucL D t) t.natDegree gain o d i β (nativeExceptional D)
def Dual68 (D:ubN) (t:K[X]) (gain o d i β:ℕ):Prop:=
 ukD D t gain o d i β ∨ o≤1 ∧ (uADa D t gain o d i β ∨ ukD D t 0 0 0 i β)
def Weak68 (D:ubN) (t:K[X]) (db ix:ℕ):Prop:=
 797967*D.n0+878625*D.n3+224293908681 ≤712170*(D.W_F-5242874)+720783*D.n1+2554875*db+901350*t.natDegree+524160*ix+1748205*ucL D t+3868830*D.n0
def uAn1 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬ukD D t (5580*loss+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*gap)) 1 (ub7.ufN.ue2 lite db) ix 0 ∧
 (¬uADa D t (5580*loss+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*gap)) 1 (ub7.ufN.ue2 lite db) ix 0 ∧ ¬ukD D t 0 0 0 ix 0 ∨
  Weak68 D t db ix ∧ ¬ukD D t (5580*loss+((5*ub7.ufN.ufI lite+2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*db-(4*ub7.ufN.ufI lite+2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*gap)) 4 (ub7.ufN.ue2 lite db) ix 0)
theorem ukD.uAnG {D:ubN} {t:K[X]} {B o d i β:ℕ}
  (h:ukD D t B o d i β) (tn:t≠0):
  31857719908655+121346493*D.n3 ≤
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+478575429*t.natDegree+
   226996932*i+91946*B:=by
 have jt:=ulf D tn
 unfold ukD ugR at h
 split_ifs at h<;>omega
structure Bound68 (D:ubN) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 degreeMax:db≤10988
 hot76:5519614≤D.W_F
 marked:∀ B o d β:ℕ,ukD D t B o d ix β →
  B≤5580*D.n0+10210*db+5520000 →
  382*(D.n0+D.n1+D.n3+nativeExceptional D)≤382*293000+B+8800*t.natDegree
 toll:8800*t.natDegree≤69000000 ∨
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree≤2200*(235440+2*D.n3)+248000000
 pass:31857719908655+121346493*D.n3+175000000000+555000000*db+1+91946*(8800*t.natDegree) ≤
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*69000000 ∨
   31857719908655+121346493*D.n3+175000000000+555000000*db+1+91946*(8800*t.natDegree)+91946*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) ≤
   100000000*(D.W_F-5242874)+130003752*D.n0+125922976*D.n1+190561562*t.natDegree+91946*(2200*(235440+2*D.n3)+248000000)
 counts73:D.n0+D.n1+D.n3≤115347 ∧ nativeExceptional D≤300000
 eff:7200*1476580+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+5520000+2200*(D.W_F-1048574)≤21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1476580+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+5520000+2200*(D.W_F-1048574)+4000*(D.n0+D.n1+D.n3)≤
  21980000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 blend:7200*1476580+382*2097152+1400*D.n3+12322*ucL D t+8800*t.natDegree+
  5580*D.n0+10210*db+5520000+2200*(D.W_F-1048574)+13028*(D.n0+D.n1+D.n3)≤
  22225000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
theorem tollMax77 (d n db:ℕ) (lite:Bool) (dd:d≤db) (cap:db≤10988):
   ueX.uiv.toll76 (ub7.ufN.ue2 lite d) n≤175000000000+555000000*db ∧
   ub7.ufN.ue2 lite d≤db:=by
 have e:ub7.ufN.ue2 lite d=d:=by unfold ub7.ufN.ue2;split_ifs<;>omega
 rw[e]
 refine ⟨?_,dd⟩
 unfold ueX.uiv.toll76
 by_cases h0:d+n≤3282
 ·rw [if_pos h0]<;>omega
 rw [if_neg h0]
 by_cases h1:d+n≤3594
 ·rw [if_pos h1]<;>omega
 rw [if_neg h1]
 by_cases h2:d+n≤3888
 ·rw [if_pos h2]<;>omega
 rw [if_neg h2]
 by_cases h3:d+n≤4172
 ·rw [if_pos h3]<;>omega
 rw [if_neg h3]
 by_cases h4:d+n≤4477
 ·rw [if_pos h4]<;>omega
 rw [if_neg h4]
 by_cases h5:d+n≤4847
 ·rw [if_pos h5]<;>omega
 rw [if_neg h5]
 by_cases h6:d+n≤5226
 ·rw [if_pos h6]<;>omega
 rw [if_neg h6]
 by_cases h7:d+n≤5408
 ·rw [if_pos h7]<;>omega
 rw [if_neg h7]
 by_cases h8:d+n≤5498
 ·rw [if_pos h8]<;>omega
 rw [if_neg h8]
 by_cases h9:d+n≤5580
 ·rw [if_pos h9]<;>omega
 rw [if_neg h9]
 by_cases h10:d+n≤5686
 ·rw [if_pos h10]<;>omega
 rw [if_neg h10]
 by_cases h11:d+n≤5816
 ·rw [if_pos h11]<;>omega
 rw [if_neg h11]
 by_cases h12:d+n≤5993
 ·rw [if_pos h12]<;>omega
 rw [if_neg h12]
 by_cases h13:d+n≤6246
 ·rw [if_pos h13]<;>omega
 rw [if_neg h13]
 by_cases h14:d+n≤6615
 ·rw [if_pos h14]<;>omega
 rw [if_neg h14]
 by_cases h15:d+n≤7186
 ·rw [if_pos h15]<;>omega
 rw [if_neg h15]
 by_cases h16:d+n≤8176
 ·rw [if_pos h16]<;>omega
 rw [if_neg h16]
 by_cases h17:d+n≤10192
 ·rw [if_pos h17]<;>omega
 rw [if_neg h17]
 omega
theorem Bound68.reduce {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound68 D t db i lite) (ps:ukD D t B o (ub7.ufN.ue2 lite d) i β)
  (op:o≤4) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧ukD D t C o (ub7.ufN.ue2 lite d) i β ∧
   (8800*t.natDegree+C≤69000000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C≤2200*(235440+2*D.n3)+248000000):=by
 -- Use the better of the pointwise and the aggregate line-order bounds.
 let allowance68:=max 69000000 ((2200*(235440+2*D.n3)+248000000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have cap:=h.degreeMax
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B≤allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 obtain ⟨fee77,dd77⟩:=tollMax77 d (2*D.n0+t.natDegree) db lite dd cap
 unfold ukD ugR
 split_ifs<;>omega
theorem Bound68.refused {D:ubN} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound68 D t db i lite) (ps:¬ukD D t B o (ub7.ufN.ue2 lite d) i β)
  (op:o≤4) (dd:d≤ db):
   (8800*t.natDegree+B≤69000000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B≤2200*(235440+2*D.n3)+248000000):=by
 have hp:=h.pass
 have cap:=h.degreeMax
 obtain ⟨fee77,dd77⟩:=tollMax77 d (2*D.n0+t.natDegree) db lite dd cap
 unfold ukD ugR at ps
 split_ifs at hp ps <;> omega
def uAYG (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ→ℕ→Prop) (loss gap:ℕ):Prop:=
 (36<db ∧ Weak68 D t db ix) ∧ gap<db ∧ ukD D t (5580*loss+((5*ub7.ufN.ufI lite+2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*db-(4*ub7.ufN.ufI lite+2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*gap)) 4 (ub7.ufN.ue2 lite db) ix 0 ∧
 ∀l c:ℕ,l≤D.n0 → c≤db→ ¬udI.Ledger.uij D cut t U ix (2481+l+ucL D t) c (udI.Ledger.gramBand78 D) →
 ¬ukD D t (5580*l+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c)) 4 (ub7.ufN.ue2 lite db) ix 0 →
 ∀c₀ l₀:ℕ,c₀≤c→ ¬ukD D t (5580*l₀+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c₀)) 4 (ub7.ufN.ue2 lite db) ix 0 →
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8) ∧ (ukD D t (5580*l+(5*ub7.ufN.ufI lite*db-4*ub7.ufN.ufI lite*c)) 1 (ub7.ufN.ue2 lite db) ix 0 → ueX.uiv.toll76 db (2*D.n0+t.natDegree)+91946*(2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*c<5571797544+542502890*db+91946*(2*ub7.Graph.k76 (db+(2*D.n0+t.natDegree)))*db)
def Spare77 (D:ubN) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop):Prop:=
 ∃l₁ c₁:ℕ,l₁≤D.n0∧eligible l₁ c₁∧
  ¬udI.Ledger.uij D cut t U ix (2481+l₁+ucL D t) c₁ (udI.Ledger.gramBand78 D) ∧
  ¬ukD D t (5580*l₁+(5900*db-4720*c₁)) 1 ((db*672-1921)/1000) ix 0
structure Ledger68 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤33066
 small:100*db+150*t.natDegree≤1098759∧t.natDegree≤6377
 few:D.n0+t.natDegree≤13330
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬udI.Ledger.uij D cut t U ix (2481+loss+ucL D t) gap (udI.Ledger.gramBand78 D)→Bound68 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  (36<db→gap<db→Spare77 D t db ix cut U eligible)→
  ((¬ukD D t (5580*loss) 0 0 ix 0∧¬uADa D t (5580*loss) 0 0 ix 0)∧db≤36 ∨
   (¬ukD D t (5580*loss) 0 0 ix 1∧¬uADa D t (5580*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧uAn1 D t db ix lite loss gap∧(lite=false → Guard77 D t db loss gap))) →
  udI.Ledger.uij D cut t U ix (2481+loss+ucL D t) gap (udI.Ledger.gramBand78 D) ∨
  uAYG D t db ix cut U lite packet loss gap

structure JoinedLedger68 (D:ubN) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤33066
 small:100*db+150*t.natDegree≤1098759∧t.natDegree≤6377
 few:D.n0+t.natDegree≤13330
 branch : Ledger52 D t db du ix cut U eligible (decide (db+D.n0≤32)) packet ∨ Ledger68 D t db du ix cut U eligible lite packet

end ProximityPrize.SubmissionBinaryLower.ucl
end UnitLedgerShape68

section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem uCSi (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)≤318431000+1210*v) (ct:n+m+v≤115347)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 319566000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (cone78:1000000*t+2325379*n+1162566*m-1100485*v-89951*τ<289862000000)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291457000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<296314000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<296332000000):
  n+m+v≤115347∧3*(b+z+i)+2*(n+z)≤33066∧100*b+150*z≤1098759∧n+z≤13330:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem toll68 (t n m v e b u z i a J:ℤ) (hot:276740≤t)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (upz:1000*t+1278*(2*n+m)≤318431000+1210*v)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 319566000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (cone78:1000000*t+2325379*n+1162566*m-1100485*v-89951*τ<289862000000)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<291457000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<296314000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<302386503977)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<299250575978)
  (tag76:1000000*t+2703115*n+1351504*m+190079*v-13118*τ+514859*(c-v)<445690818419)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<296332000000):
  e≤300000 ∧ z≤6377 ∧ (∀B:ℤ,0≤ B → B≤5580*n+10210*b+5520000 →
   31857719908655+121346493*v≤100000000*t+130003752*n+125922976*m+478575429*z+
    226996932*i+91946*B → 382*(n+m+v+e)≤382*293000+B+8800*z) ∧
  (8800*z≤69000000 ∨
   2200*(t+4*n+2*m)+8800*z≤2200*(235440+2*v)+248000000) ∧
  (31857719908655+121346493*v+175000000000+555000000*b+1+91946*(8800*z) ≤
   100000000*t+130003752*n+125922976*m+190561562*z+91946*69000000 ∨
  31857719908655+121346493*v+175000000000+555000000*b+1+91946*(8800*z)+91946*(2200*(t+4*n+2*m)) ≤
   100000000*t+130003752*n+125922976*m+190561562*z+91946*(2200*(235440+2*v)+248000000)) ∧
  7200*1476580+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+5520000+
   2200*(4194300+t)≤21805000000 ∧
  7200*1476580+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+5520000+
   2200*(4194300+t)+4000*(n+m+v)≤21980000000+4000*13000 ∧
  (820250000*n+5000000000000+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2481+n+J) →
  7200*1476580+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10210*b+5520000+
   2200*(4194300+t)+13028*(n+m+v)≤22225000000+13028*13000):=by
 refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.uhr
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2000000
variable {s:ubh D} {t:K[X]}
section
open ucD.uc3 ubr.LinearJet.Pencil.Reduced.uez
open ucl
open ucu (nativeExceptional)
theorem uBS7 (hot:276740≤cost D) (unpaid:ui1 s) (tp:uh7 D t)
  (r U:K[X]) (i:ℕ) (jG:ucL D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:uj3 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤115347 ∧
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤33066 ∧
  (100*r.natDegree+150*t.natDegree≤1098759∧t.natDegree≤6377)∧D.n0+t.natDegree≤13330 ∧
  (∀loss gap:ℕ,loss≤D.n0→
   ¬udI.Ledger.uij D r t U i (2481+loss+ucL D t) gap (udI.Ledger.gramBand78 D)→
   Bound68 D t r.natDegree i false):=by
 have mp:=unpaid.mu63
 have ct:=unpaid.all60.2.1
 obtain ⟨fr,_,bad,high,short,_,wd,tail,ra,rb,_,_,_,tag76,_⟩:=unpaid
 unfold cost wY at wd mp
 have cone78:1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+
   1162566*(D.n1:ℤ)-1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)<289862000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 8 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  clear * - paid ex
  omega
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<296314000000:=by
  by_contra! paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have en:=err_le D
 rw[err_eq] at en
 have lo:=D.hWF_lo
 have jn:=unK D t
 have jt:=ulf D tp.tn
 unfold cost at high short cap hot
 rw[show wY=1048575 from rfl] at high short lo cap hot
 have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)≤319566000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*uhK D i+11*D.n3+
   5*(ucL D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=ubr.LinearJet.Pencil.u7o (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=uCSi ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - wd lo;omega) (by clear * - ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) cone78 (by clear * - mp lo;lia) bonus (by clear * - tail;omega)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,blend⟩:=toll68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (uhK D i) (ucL D t) (by clear * - hot lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - ht rt;unfold uhK;lia) (by exact_mod_cast en) cone78 (by clear * - mp lo;lia) bonus ra rb tag76 (by clear * - tail;omega)
 refine ⟨by clear * - ct;omega,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 -- The larger interpolation budget is only needed where the cheaper Gram bound failed.
 intro loss gap hl unpaid65
 have pass65 : 820250000*(D.n0:ℤ)+5000000000000+2580250000*ucL D t ≤
    330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2481+(D.n0:ℤ)+ucL D t):=by
  unfold udI.Ledger.uij at unpaid65
  have nb:(0:ℤ)≤udI.Ledger.boostPivot79 D r t U i:=by unfold udI.Ledger.boostPivot79;split;exact le_rfl;exact le_max_left _ _
  clear * - unpaid65 hl nb
  unfold udI.Ledger.gramBand78 at unpaid65
  split at unpaid65 <;> lia
 specialize blend pass65
 refine ⟨by clear * - sm;lia,by clear * - lo hot;lia,?_,by clear * - lo tl;lia,by clear * - lo ps;lia,by clear * - ct ne73;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.uAnG tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end uhr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitActiveShape68

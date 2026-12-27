import ProximityPrize.SubmissionBinaryLower.HotBase73
import ProximityPrize.SubmissionBinaryLower.FlexActive60
import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false

set_option linter.all false
section UnitLedgerShape68
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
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
open Fourth47
open B6407Prefix.Sphere47
open B6430StrongFourthGates.Motion68 (Pressure51)
open B6407H16Total (nativeExceptional)
def Pulse68 (D:KerD45Data) (t:K[X]) (gain o d i β:ℕ):Prop:=
 Pressure51 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Tloss47 D t) t.natDegree gain o d i β
def PulseExc68 (D:KerD45Data) (t:K[X]) (gain o d i β:ℕ):Prop:=
 B6430StrongFourthGates.Motion68.Exc73.Pressure51 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Tloss47 D t) t.natDegree gain o d i β (nativeExceptional D)
def Dual68 (D:KerD45Data) (t:K[X]) (gain o d i β:ℕ):Prop:=
 Pulse68 D t gain o d i β ∨ o=1 ∧ PulseExc68 D t gain o d i β
def Weak68 (D:KerD45Data) (t:K[X]) (db ix:ℕ):Prop:=
 27767483*D.n0+44000000*D.n3+11248380175964 ≤35706270*(D.W_F-5242874)+36332517*D.n1+98307696*db+27439096*t.natDegree+11391458*ix+67452644*Tloss47 D t+164452644*D.n0
def Denied68 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (lite:Bool) (loss gap:ℕ):Prop:=
 ¬Pulse68 D t (5580*loss+(5*Pole48.Count68.factor53 lite*db-4*Pole48.Count68.factor53 lite*gap)) 1 (Pole48.Count68.charged53 lite db) ix 0 ∧
 (¬PulseExc68 D t (5580*loss+(5*Pole48.Count68.factor53 lite*db-4*Pole48.Count68.factor53 lite*gap)) 1 (Pole48.Count68.charged53 lite db) ix 0 ∨
  Weak68 D t db ix ∧ ¬Pulse68 D t (5580*loss+((5*Pole48.Count68.factor53 lite+2200)*db-(4*Pole48.Count68.factor53 lite+2200)*gap)) 4 (Pole48.Count68.charged53 lite db) ix 0)
theorem Pulse68.upper52 {D:KerD45Data} {t:K[X]} {B o d i β:ℕ}
  (h:Pulse68 D t B o d i β) (tn:t≠0):
  31539876000000+121346492*D.n3 ≤
   100000000*(D.W_F-5242874)+129726556*D.n0+125922957*D.n1+478575429*t.natDegree+
   226998501*i+91946*B:=by
 have jt:=Tloss47_t D tn
 unfold Pulse68 Pressure51 at h
 split_ifs at h<;>omega
structure Bound68 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 marked:∀ B o d β:ℕ,Pulse68 D t B o d ix β →
  B≤5580*D.n0+10410*db →
  382*(D.n0+D.n1+D.n3+nativeExceptional D)≤382*320600+B+8800*t.natDegree
 toll:8800*t.natDegree≤54800000 ∨
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree≤2200*(236880+2*D.n3)+231900000
 pass:31539876000000+121346492*D.n3+9805747159+565235863*db+1+91946*(8800*t.natDegree) ≤
   100000000*(D.W_F-5242874)+129726556*D.n0+125922957*D.n1+190563209*t.natDegree+91946*54800000 ∨
   31539876000000+121346492*D.n3+9805747159+565235863*db+1+91946*(8800*t.natDegree)+91946*(2200*(D.W_F-5242874+4*D.n0+2*D.n1)) ≤
   100000000*(D.W_F-5242874)+129726556*D.n0+125922957*D.n1+190563209*t.natDegree+91946*(2200*(236880+2*D.n3)+231900000)
 counts73:D.n0+D.n1+D.n3≤95486 ∧ nativeExceptional D≤395000
 eff:7200*1477060+382*2097152+1400*D.n3+12322*Tloss47 D t+8800*t.natDegree+
  5580*D.n0+10410*db+2200*(D.W_F-1048574)≤21805000000+1+382*(D.n0+D.n1+D.n3)
 mid:7200*1477060+382*2097152+1400*D.n3+12322*Tloss47 D t+8800*t.natDegree+
  5580*D.n0+10410*db+2200*(D.W_F-1048574)+4000*(D.n0+D.n1+D.n3)≤
  21980000000+1+382*(D.n0+D.n1+D.n3)+4000*13000
 blend:7200*1477060+382*2097152+1400*D.n3+12322*Tloss47 D t+8800*t.natDegree+
  5580*D.n0+10410*db+2200*(D.W_F-1048574)+13028*(D.n0+D.n1+D.n3)≤
  22225000000+1+382*(D.n0+D.n1+D.n3)+13028*13000
theorem Bound68.reduce {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound68 D t db i lite) (ps:Pulse68 D t B o (Pole48.Count68.charged53 lite d) i β)
  (op:o≤4) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧Pulse68 D t C o (Pole48.Count68.charged53 lite d) i β ∧
   (8800*t.natDegree+C≤54800000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C≤2200*(236880+2*D.n3)+231900000):=by
 -- Use the better of the pointwise and the aggregate line-order bounds.
 let allowance68:=max 54800000 ((2200*(236880+2*D.n3)+231900000)-(2200*(D.W_F-5242874+4*D.n0+2*D.n1)))
 have hp:=h.pass
 have ht:=h.toll
 by_cases ok:8800*t.natDegree+B≤allowance68
 ·exact ⟨B,le_rfl,ps,by unfold allowance68 at *;omega⟩
 refine ⟨allowance68-8800*t.natDegree,by omega,?_,by unfold allowance68 at *;omega⟩
 unfold allowance68 at *
 unfold Pulse68 Pressure51 Pole48.Count68.charged53
 split_ifs<;>omega
theorem Bound68.refused {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound68 D t db i lite) (ps:¬Pulse68 D t B o (Pole48.Count68.charged53 lite d) i β)
  (op:o≤4) (dd:d≤ db):
   (8800*t.natDegree+B≤54800000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+B≤2200*(236880+2*D.n3)+231900000):=by
 have hp:=h.pass
 unfold Pulse68 Pressure51 Pole48.Count68.charged53 at ps
 split_ifs at hp ps <;> omega
def AlternativeHot71 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (cut U:K[X]) (lite:Bool) (packet:ℕ→ℕ→Prop) (loss gap:ℕ):Prop:=
 (36<db ∧ Weak68 D t db ix) ∧ gap<db ∧ Pulse68 D t (5580*loss+((5*Pole48.Count68.factor53 lite+2200)*db-(4*Pole48.Count68.factor53 lite+2200)*gap)) 4 (Pole48.Count68.charged53 lite db) ix 0 ∧
 ∀l c:ℕ,l≤D.n0 → c≤db→ ¬Graph47.Ledger.shade49 D cut t U ix (2001+l+Tloss47 D t) c 507 →
 ¬Pulse68 D t (5580*l+(5*Pole48.Count68.factor53 lite*db-4*Pole48.Count68.factor53 lite*c)) 4 (Pole48.Count68.charged53 lite db) ix 0 →
 ∀c₀ l₀:ℕ,c₀≤c→ ¬Pulse68 D t (5580*l₀+(5*Pole48.Count68.factor53 lite*db-4*Pole48.Count68.factor53 lite*c₀)) 4 (Pole48.Count68.charged53 lite db) ix 0 →
 packet c₀ ((5*(D.n0-l)+8*(c-c₀))/8) ∧ (Pulse68 D t (5580*l+(5*Pole48.Count68.factor53 lite*db-4*Pole48.Count68.factor53 lite*c)) 1 (Pole48.Count68.charged53 lite db) ix 0 → 4352500000+22736000*db+202281200*c<202281200*db)
structure Ledger68 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤27330
 small:100*db+150*t.natDegree≤903000∧t.natDegree≤5320
 few:D.n0+t.natDegree≤10950
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬Graph47.Ledger.shade49 D cut t U ix (2001+loss+Tloss47 D t) gap 507→Bound68 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  ((¬Pulse68 D t (5580*loss) 0 0 ix 0)∧db≤36 ∨
   (¬Pulse68 D t (5580*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧Denied68 D t db ix lite loss gap)) →
  Graph47.Ledger.shade49 D cut t U ix (2001+loss+Tloss47 D t) gap 507 ∨
  AlternativeHot71 D t db ix cut U lite packet loss gap

structure JoinedLedger68 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool) (packet:ℕ→ℕ→Prop):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤27330
 small:100*db+150*t.natDegree≤903000∧t.natDegree≤5320
 few:D.n0+t.natDegree≤10950
 branch : Ledger52 D t db du ix cut U eligible (decide (db+D.n0≤3300)) packet ∨ Ledger68 D t db du ix cut U eligible lite packet

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitLedgerShape68

section UnitActiveShape68
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
theorem limitsHot69 (t n m v e b u z i a J τ c:ℤ)
  (width:1000*t+1278*(2*n+m)≤315050000+1210*v) (ct:n+m+v≤95486)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 315865000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<288293000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<292888000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<292812000000):
  n+m+v≤95486∧3*(b+z+i)+2*(n+z)≤27330∧100*b+150*z≤903000∧n+z≤10950:=by
 refine ⟨?_,?_,?_,?_⟩<;>linarith
theorem toll68 (t n m v e b u z i a J:ℤ) (hot:292800≤t)
  (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
  (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a)
  (jp:0≤ J) (jn:J≤ m) (jt:J≤ z)
  (width65:1000*t+1278*(2*n+m)≤315050000+1210*v)
  (big:2097163+11*v≤ 7*t+8*(n+m))
  (small:1000*t+1300*(2*n+m)≤ 315865000+1197*v)
  (cap:12*b+7*u+18*z+18*i+2*a+11*v+5*J≤7*t-2097166+8*(n+m))
  (τ c:ℤ) (de:τ+4*z+4*i+a≤t) (ec:e≤c)
  (mp:1000000*t+2350477*n+1175133*m-1103560*v-85519*τ<288293000000)
  (bonus:1000000*t+2434298*n+1217079*m-1122903*v-74742*τ<292888000000)
  (ra:1000000*t+2475327*n+1237537*m-1099190*v-63112*τ+48622*(c-v)<298549000000)
  (rb:1000000*t+2449384*n+1224559*m-1102810*v-68473*τ+40456*(c-v)<295596000000)
  (tail:1000000*t+2416768*n+1208279*m-1107703*v-74453*τ+33295*(c-v)<292812000000):
  e≤395000 ∧ z≤5320 ∧ (∀B:ℤ,0≤ B → B≤5580*n+10410*b →
   31539876000000+121346492*v≤100000000*t+129726556*n+125922957*m+478575429*z+
    226998501*i+91946*B → 382*(n+m+v+e)≤382*320600+B+8800*z) ∧
  (8800*z≤54800000 ∨
   2200*(t+4*n+2*m)+8800*z≤2200*(236880+2*v)+231900000) ∧
  (31539876000000+121346492*v+9805747159+565235863*b+1+91946*(8800*z) ≤
   100000000*t+129726556*n+125922957*m+190563209*z+91946*54800000 ∨
  31539876000000+121346492*v+9805747159+565235863*b+1+91946*(8800*z)+91946*(2200*(t+4*n+2*m)) ≤
   100000000*t+129726556*n+125922957*m+190563209*z+91946*(2200*(236880+2*v)+231900000)) ∧
  7200*1477060+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10410*b+
   2200*(4194300+t)≤21805000000 ∧
  7200*1477060+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10410*b+
   2200*(4194300+t)+4000*(n+m+v)≤21980000000+4000*13000 ∧
  (820250000*n+5070000000000+2580250000*J≤
    330408028000000-1100000000*t-3050000000*n-1420000000*m+1329750000*v+
    7000000*(n+m+v)+8000000000*b+9500000000*z+8400000000*i+1100000000*u+8100000000*(2001+n+J) →
  7200*1477060+382*(2097152-n-m-v)+1400*v+12322*J-1+8800*z+5580*n+10410*b+
   2200*(4194300+t)+13028*(n+m+v)≤22225000000+13028*13000):=by
 refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_,?_⟩
 ·intro B bp capB hp
  linarith
 ·exact .inl (by linarith)
 ·apply or_iff_not_imp_left.mpr
  intro neg
  linarith
 all_goals first | linarith | intro h;linarith
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.AbForce48
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2000000
variable {s:KerD45Syzygy D} {t:K[X]}
section
open B6407Prefix.Sphere47 Family47.LinearJet.Pencil.Reduced.Roof47
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
theorem active68 (hot:292800≤cost D) (unpaid:AbInput47 s) (tp:TInput47 D t)
  (r U:K[X]) (i:ℕ) (jG:Tloss47 D t≤(EuclideanDomain.gcd t (D.gj 0)).natDegree)
  (H:JetRoof48 D i)
  (cap:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)+5*((EuclideanDomain.gcd t (D.gj 0)).natDegree:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1)):
  D.n0+D.n1+D.n3≤95486 ∧
  3*(r.natDegree+t.natDegree+i)+2*(D.n0+t.natDegree)≤27330 ∧
  (100*r.natDegree+150*t.natDegree≤903000∧t.natDegree≤5320)∧D.n0+t.natDegree≤10950 ∧
  (∀loss gap:ℕ,loss≤D.n0→
   ¬Graph47.Ledger.shade49 D r t U i (2001+loss+Tloss47 D t) gap 507→
   Bound68 D t r.natDegree i false):=by
 have mp:=unpaid.mu63
 have ct:=unpaid.all60.2.1
 obtain ⟨fr,_,bad,high,short,_,wd,tail,ra,rb,_⟩:=unpaid
 unfold cost wY at wd mp
 have bonus:1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<292888000000:=by
  by_contra! paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  omega
 have en:=err_le D
 rw[err_eq] at en
 have lo:=D.hWF_lo
 have jn:=Tloss47_n D t
 have jt:=Tloss47_t D tp.tn
 unfold cost at high short cap hot
 rw[show wY=1048575 from rfl] at high short lo cap hot
 have hi:2097163+11*(D.n3:ℤ)≤7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1):=by clear * - high lo;lia
 have sh:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+D.n1)≤315865000+1197*(D.n3:ℤ):=by clear * - short lo;lia
 have cp:12*(r.natDegree:ℤ)+7*U.natDegree+18*t.natDegree+18*i+2*HeightSlack47 D i+11*D.n3+
   5*(Tloss47 D t:ℤ)≤7*((D.W_F:ℤ)-5242874)-2097166+8*((D.n0:ℤ)+D.n1):=by clear * - cap lo jG;lia
 obtain ⟨_,_,a0,_,e0,_⟩:=tp.charges
 have ht:=Family47.LinearJet.Pencil.move_core47 (D:=D) (T₀:=t) ⟨a0,e0⟩
 have rt:=H.1
 obtain ⟨_,rm,sm,few⟩:=limitsHot69 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - wd lo;omega) (by clear * - ct;omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  hi sh cp
  (by clear * - ht rt;unfold HeightSlack47;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) bonus (by clear * - tail;omega)
 obtain ⟨ne73,zt,ma,tl,ps,eff,mid,blend⟩:=toll68 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (nativeExceptional D) r.natDegree U.natDegree t.natDegree i (HeightSlack47 D i) (Tloss47 D t) (by clear * - hot lo;lia)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by exact_mod_cast jn) (by exact_mod_cast jt)
  (by clear * - wd lo;lia) hi sh cp (denominator (D.gj 2)).natDegree (tags47 D).card
  (by clear * - ht rt;unfold HeightSlack47;lia) (by exact_mod_cast en) (by clear * - mp lo;lia) bonus ra rb (by clear * - tail;omega)
 refine ⟨by clear * - ct;omega,by clear * - rm;lia,by clear * - sm zt;lia,by clear * - few;lia,?_⟩
 -- The larger interpolation budget is only needed where the cheaper Gram bound failed.
 intro loss gap hl unpaid65
 have pass65 : 820250000*(D.n0:ℤ)+5070000000000+2580250000*Tloss47 D t ≤
    330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*D.n0-1420000000*D.n1+1329750000*D.n3+
    7000000*((D.n0:ℤ)+D.n1+D.n3)+8000000000*r.natDegree+9500000000*t.natDegree+
    8400000000*i+1100000000*U.natDegree+8100000000*(2001+(D.n0:ℤ)+Tloss47 D t):=by
  unfold Graph47.Ledger.shade49 at unpaid65
  clear * - unpaid65 hl
  lia
 specialize blend pass65
 refine ⟨?_,by clear * - lo tl;lia,by clear * - lo ps;lia,by clear * - ct ne73;omega,by clear * - lo eff;lia,
  by clear * - lo mid;lia,by clear * - lo blend;lia⟩
 intro B o d β pass capB
 have h:=pass.upper52 tp.tn
 specialize ma B (Int.natCast_nonneg _) (by exact_mod_cast capB) (by clear * - lo h;lia)
 exact_mod_cast ma
end
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitActiveShape68

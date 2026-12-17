import ProximityPrize.SubmissionBinaryLower.BlockG48MBlend
import ProximityPrize.SubmissionBinaryLower.BlockG48MBlend
import ProximityPrize.SubmissionBinaryLower.BlockG48MBlend
import ProximityPrize.SubmissionBinaryLower.FourthRoofNative48
import ProximityPrize.SubmissionBinaryLower.FourthColorBill48
import ProximityPrize.SubmissionBinaryLower.FourthMotionPay48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.G48MRoom
import ProximityPrize.SubmissionBinaryLower.G48MSmall
import ProximityPrize.SubmissionBinaryLower.G48MToll
import ProximityPrize.SubmissionBinaryLower.G48MEff
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open Fourth47
open B6407Prefix.Sphere47
open B6430StrongFourthGates.Motion48 (Pressure)
open B6407H16Total (nativeExceptional)

def Pulse48 (D:KerD45Data) (t:K[X]) (gain o d:ℕ):Prop:=
  Pressure (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Tloss47 D t) t.natDegree gain o d

structure Bound50 (D:KerD45Data) (t:K[X]) (db:ℕ):Prop where
  marked:∀ B o d:ℕ,Pulse48 D t B o d→B≤7624*D.n0+6640*db →
    312*(D.n0+D.n1+D.n3+nativeExceptional D)≤312*92000+B
  toll:2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree≤2072*(242163+2*D.n3)+150000000
  pass:2072*(242163+2*D.n3)+150000000≤2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree+7624*D.n0+6640*db →
    30234100000000+120220000*D.n3+5050000000+415600000*db+1 ≤
      100000000*(D.W_F-5242874)+92870000*D.n0+130230000*D.n1+139000000*t.natDegree+
      84298*((2072*(242163+2*D.n3)+150000000)-(2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree))
  eff:9176*1478821+312*(2097152-D.n0-D.n1-D.n3-nativeExceptional D)+2556*D.n3+
    10346*Tloss47 D t-1+8288*t.natDegree+7624*D.n0+6640*db+2072*(D.W_F-1048574)≤23580000000
  blend:9176*1478821+312*(2097152-D.n0-D.n1-D.n3-nativeExceptional D)+2556*D.n3+
    10346*Tloss47 D t-1+8288*t.natDegree+7624*D.n0+6640*db+2072*(D.W_F-1048574)+15392*(D.n0+D.n1+D.n3)≤23601000000+15392*11400

theorem Bound50.reduce {D:KerD45Data} {t:K[X]} {db B o d:ℕ}
    (h:Bound50 D t db) (ps:Pulse48 D t B o d) (cost:B≤7624*D.n0+6640*d)
    (op:o≤1) (dd:d≤ db):
    ∃C:ℕ,C≤ B∧Pulse48 D t C o d ∧
      2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree+C≤2072*(242163+2*D.n3)+150000000:=by
  by_cases ok:2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree+B≤2072*(242163+2*D.n3)+150000000
  · exact ⟨B,le_rfl,ps,ok⟩
  have hp:=h.pass (by omega)
  have ht:=h.toll
  refine ⟨(2072*(242163+2*D.n3)+150000000)-(2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree),by omega,?_,by omega⟩
  unfold Pulse48 Pressure
  omega

structure Ledger48 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]):Prop where
  room:db+t.natDegree+ix≤2490
  small:db+t.natDegree≤2000
  few:D.n0+t.natDegree≤4000
  active:∀ (loss gap:ℕ),loss≤ D.n0 →
    ¬Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516 →
    ∀ B o d:ℕ,o≤1→d≤ db→B≤7624*D.n0+6640*d→Pulse48 D t B o d→Bound50 D t db
  offer:∀ (loss gap:ℕ),loss≤ D.n0 →
    ((¬Pulse48 D t (7624*loss) 0 0)∧(db≤36∨gap=db) ∨
     (36≤ db ∧ ¬Pulse48 D t (7624*loss+(6640*db-5312*gap)) 1 db)) →
    Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516

variable {cut t U:K[X]} {ix db du:ℕ} {x:ℕ→ℚ} {z:ℚ}

def Route48 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (x:ℕ→ℚ) (z:ℚ):=
  Move48 x z (nativeExceptional D) db t.natDegree du ix (HeightSlack47 D ix) (rebate49 D cut (t^2*U))

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

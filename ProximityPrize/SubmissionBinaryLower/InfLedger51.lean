import ProximityPrize.SubmissionBinaryLower.G48Ledger
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
set_option Elab.async false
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

open Fourth47
open B6407Prefix.Sphere47
open B6430StrongFourthGates.Motion48 (Pressure51)
open B6407H16Total (nativeExceptional)

def Pulse51 (D:KerD45Data) (t:K[X]) (gain o d i β:ℕ):Prop:=
  Pressure51 (D.W_F-5242874) D.n0 D.n1 D.n3 0 (Tloss47 D t) t.natDegree gain o d i β

structure Bound51 (D:KerD45Data) (t:K[X]) (db ix:ℕ):Prop where
  marked:∀ B o d β:ℕ,Pulse51 D t B o d ix β→B≤7624*D.n0+6640*db →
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

theorem Bound51.reduce {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ}
    (h:Bound51 D t db i) (ps:Pulse51 D t B o d i β) (cost:B≤7624*D.n0+6640*d)
    (op:o≤1) (dd:d≤ db):
    ∃C:ℕ,C≤ B∧Pulse51 D t C o d i β ∧
      2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree+C≤2072*(242163+2*D.n3)+150000000:=by
  by_cases ok:2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree+B≤2072*(242163+2*D.n3)+150000000
  · exact ⟨B,le_rfl,ps,ok⟩
  have hp:=h.pass (by omega)
  have ht:=h.toll
  refine ⟨(2072*(242163+2*D.n3)+150000000)-(2072*(D.W_F-5242874+4*D.n0+2*D.n1)+0*D.n0+8288*t.natDegree),by omega,?_,by omega⟩
  unfold Pulse51 Pressure51
  omega

structure Ledger51 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]):Prop where
  room:db+t.natDegree+ix≤2490
  small:db+t.natDegree≤2000
  few:D.n0+t.natDegree≤4000
  active:∀ (loss gap:ℕ),loss≤ D.n0 →
    ¬Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516→
    ∀ B o d β:ℕ,Pulse51 D t B o d ix β→B≤7624*D.n0+6640*db→Bound51 D t db ix
  offer:∀ (loss gap:ℕ),loss≤ D.n0 →
    ((¬Pulse51 D t (5224*loss) 0 0 ix 0)∧db≤36 ∨
     (¬Pulse51 D t (5224*loss) 0 0 ix 1)∧gap=db ∨
     (36≤ db ∧ gap=db ∧ ¬Pulse51 D t (5224*loss+(6640*db-5312*gap)) 1 db ix 0)) →
    Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516

structure GLedger51 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]):Prop where
  led:Ledger51 D t db du ix cut U
  height:∀ loss gap:ℕ,loss≤D.n0→
    ¬Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516→D.W_F≤5554181
  fold:∀ loss gap:ℕ,loss≤D.n0→36≤db→
    ¬Pulse51 D t (5224*loss+(6640*db-5312*gap)) 1 db ix 0→
    Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

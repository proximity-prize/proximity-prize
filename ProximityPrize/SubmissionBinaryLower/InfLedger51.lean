import ProximityPrize.SubmissionBinaryLower.G48Move
import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
import ProximityPrize.SubmissionBinaryLower.BlockInfGain51





set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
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
theorem Pulse51.upper52 {D:KerD45Data} {t:K[X]} {B o d i β:ℕ}
  (h:Pulse51 D t B o d i β) (tn:t≠0):
  30789000000000+120076100*D.n3 ≤
   100000000*(D.W_F-5242874)+136862000*D.n0+130236400*D.n1+392924000*t.natDegree+
   165600000*i+84298*B:=by
 have jt:=Tloss47_t D tn
 unfold Pulse51 Pressure51 at h
 split_ifs at h<;>omega
structure Bound51 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (lite:Bool):Prop where
 marked:∀ B o d β:ℕ,Pulse51 D t B o d ix β →
  352*(D.n0+D.n1+D.n3+nativeExceptional D)≤352*300000+B+8288*t.natDegree
 toll:8288*t.natDegree≤21304800 ∨
  2072*(D.W_F-5242874+4*D.n0+2*D.n1)+8288*t.natDegree≤2072*(240003+2*D.n3)+185000000
 pass:30789000000000+120076100*D.n3+3466500000+(if lite then 234342000*db+415500000 else 415500000*db)+1+84298*(8288*t.natDegree) ≤
   100000000*(D.W_F-5242874)+136862000*D.n0+130236400*D.n1+139074000*t.natDegree+84298*21304800
 eff:9176*1478101+352*2097152+2300*D.n3+10346*Tloss47 D t+8288*t.natDegree+
  6224*D.n0+6640*db+2072*(D.W_F-1048574)≤23750000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)
 mid:9176*1478101+352*2097152+2300*D.n3+10346*Tloss47 D t+8288*t.natDegree+
  6224*D.n0+6640*db+2072*(D.W_F-1048574)+5000*(D.n0+D.n1+D.n3)≤
  23998000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)+5000*13000
 blend:9176*1478101+352*2097152+2300*D.n3+10346*Tloss47 D t+8288*t.natDegree+
  6224*D.n0+6640*db+2072*(D.W_F-1048574)+15392*(D.n0+D.n1+D.n3)≤
  24095000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)+15392*13000
theorem Bound51.reduce {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ} {lite:Bool}
  (h:Bound51 D t db i lite) (ps:Pulse51 D t B o (Pole48.Count.charged53 lite d) i β)
  (op:o≤1) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧Pulse51 D t C o (Pole48.Count.charged53 lite d) i β ∧
   (8288*t.natDegree+C≤21304800 ∨
    2072*(D.W_F-5242874+4*D.n0+2*D.n1)+8288*t.natDegree+C≤2072*(240003+2*D.n3)+185000000):=by
 by_cases ok:8288*t.natDegree+B≤21304800
 ·exact ⟨B,le_rfl,ps,.inl ok⟩
 have hp:=h.pass
 have ht:=h.toll
 refine ⟨21304800-8288*t.natDegree,by omega,?_,by omega⟩
 unfold Pulse51 Pressure51 Pole48.Count.charged53
 cases lite<;>simp only[Bool.false_eq_true, ↓reduceIte] at hp ⊢<;>omega
structure Ledger52 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Bool):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤22120
 small:100*db+150*t.natDegree≤502000
 few:D.n0+t.natDegree≤5830
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬Graph47.Ledger.shade49 D cut t U ix (1040+loss+Tloss47 D t) gap 510→Bound51 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  ((¬Pulse51 D t (6224*loss) 0 0 ix 0)∧db≤36 ∨
   (¬Pulse51 D t (6224*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧¬Pulse51 D t (6224*loss+(5*Pole48.Count.factor53 lite*db-4*Pole48.Count.factor53 lite*gap)) 1 (Pole48.Count.charged53 lite db) ix 0)) →
  Graph47.Ledger.shade49 D cut t U ix (1040+loss+Tloss47 D t) gap 510

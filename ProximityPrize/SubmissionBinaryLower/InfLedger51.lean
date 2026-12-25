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
set_option maxHeartbeats 2000000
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
  31074078000000+121333500*D.n3 ≤
   100000000*(D.W_F-5242874)+140534000*D.n0+129877100*D.n1+410347000*t.natDegree+
   176830000*i+81673*B:=by
 have jt:=Tloss47_t D tn
 unfold Pulse51 Pressure51 at h
 split_ifs at h<;>omega
noncomputable def choose65 (D:KerD45Data) (t:K[X]) (db du i:ℕ):Pole48.Count.Mode65:=
 if D.W_F≤5512874 then .long else
 if 2143293380*((D.W_F:ℤ)-5242874)+4146046000*D.n0+2804995900*D.n1+
    320899538*db+36000000*du+3572960200*t.natDegree+4570659140*i+
    5656066000*Tloss47 D t+660000000*(EuclideanDomain.gcd t (D.gj 0)).natDegree ≤
    665953018743951+2546671500*D.n3 then .middle else .short
structure Bound51 (D:KerD45Data) (t:K[X]) (db ix:ℕ) (lite:Pole48.Count.Mode65):Prop where
 marked:∀ B o d β:ℕ,Pulse51 D t B o d ix β →
  352*(D.n0+D.n1+D.n3+nativeExceptional D)≤352*290000+B+8800*t.natDegree
 toll:8800*t.natDegree≤36500000 ∨
  2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree≤2200*(238800+2*D.n3)+196000000
 pass:31074078000000+121333500*D.n3+3042058411+453633968*db+1+81673*(8800*t.natDegree) ≤
   100000000*(D.W_F-5242874)+140534000*D.n0+129877100*D.n1+148449000*t.natDegree+81673*36500000
 eff:9176*1477700+352*2097152+2300*D.n3+10346*Tloss47 D t+8800*t.natDegree+
  6224*D.n0+7500*db+2200*(D.W_F-1048574)≤24380000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)
 mid:9176*1477700+352*2097152+2300*D.n3+10346*Tloss47 D t+8800*t.natDegree+
  6224*D.n0+7500*db+2200*(D.W_F-1048574)+5000*(D.n0+D.n1+D.n3)≤
  24580000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)+5000*13000
 blend:9176*1477700+352*2097152+2300*D.n3+10346*Tloss47 D t+8800*t.natDegree+
  6224*D.n0+7500*db+2200*(D.W_F-1048574)+15776*(D.n0+D.n1+D.n3)≤
  24868000000+1+352*(D.n0+D.n1+D.n3+nativeExceptional D)+15776*13000
theorem Bound51.reduce {D:KerD45Data} {t:K[X]} {db B o d i β:ℕ} {lite:Pole48.Count.Mode65}
  (h:Bound51 D t db i lite) (ps:Pulse51 D t B o (Pole48.Count.charged53 lite d) i β)
  (op:o≤1) (dd:d≤ db):
  ∃C:ℕ,C≤ B∧Pulse51 D t C o (Pole48.Count.charged53 lite d) i β ∧
   (8800*t.natDegree+C≤36500000 ∨
    2200*(D.W_F-5242874+4*D.n0+2*D.n1)+8800*t.natDegree+C≤2200*(238800+2*D.n3)+196000000):=by
 by_cases ok:8800*t.natDegree+B≤36500000
 ·exact ⟨B,le_rfl,ps,.inl ok⟩
 have hp:=h.pass
 have ht:=h.toll
 refine ⟨36500000-8800*t.natDegree,by omega,?_,by omega⟩
 cases lite <;> simp only [Pulse51, Pressure51, Pole48.Count.charged53] <;> split_ifs<;>omega
structure Ledger52 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (eligible:ℕ→ℕ→Prop) (lite:Pole48.Count.Mode65):Prop where
 room:3*(db+t.natDegree+ix)+2*(D.n0+t.natDegree)≤22120
 small:100*db+150*t.natDegree≤640000∧t.natDegree≤3810
 few:D.n0+t.natDegree≤7634
 active:∀ (loss gap:ℕ),loss≤ D.n0 →
  ¬Graph47.Ledger.shade49 D cut t U ix (1361+loss+Tloss47 D t) gap 510→Bound51 D t db ix lite
 offer:∀ (loss gap:ℕ),loss≤ D.n0 → eligible loss gap →
  ((¬Pulse51 D t (6224*loss) 0 0 ix 0)∧db≤36 ∨
   (¬Pulse51 D t (6224*loss) 0 0 ix 1)∧gap=db ∨
   (36≤ db∧¬Pulse51 D t (6224*loss+(5*Pole48.Count.factor53 lite*db-4*Pole48.Count.factor53 lite*gap)) 1 (Pole48.Count.charged53 lite db) ix 0)) →
  Graph47.Ledger.shade49 D cut t U ix (1361+loss+Tloss47 D t) gap 510

import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.G51Height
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
open B6430StrongFourthGates.Motion48 (Pressure51)
open B6407H16Total (nativeExceptional)

variable {cut t U:K[X]} {ix db du:ℕ} {x:ℕ→ℚ} {z:ℚ}

def NativeRates51 (D:KerD45Data) (cut t U:K[X]) (db du:ℕ) (x:ℕ→ℚ) (z:ℚ):Prop:=
  Rates51 x z db (2*(t.natDegree:ℚ)+du) (rebate49 D cut (t^2*U))

theorem Move48.offer51 {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (m:Route48 D t db du ix cut U x z)
    (pr:NativeRates51 D cut t U db du x z) (cu:db=cut.natDegree) (uu:du=U.natDegree) (tn:t≠0)
    (loss gap:ℕ) (lm:loss≤ D.n0)
    (win:(¬Pulse51 D t (5224*loss) 0 0 ix 0)∧db≤36 ∨
     (¬Pulse51 D t (5224*loss) 0 0 ix 1)∧gap=db ∨
     (36≤db ∧ ¬Pulse51 D t (5224*loss+(6640*db-5312*gap)) 1 db ix 0)):
    Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516:=by
  unfold Route48 at m
  have jn:(0:ℚ)≤(Tloss47 D t:ℚ):=by positivity
  have jt:(Tloss47 D t:ℚ)≤(t.natDegree:ℚ):=by exact_mod_cast Tloss47_t D tn
  have jo:(Tloss47 D t:ℚ)≤ x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
  have lq:(loss:ℚ)≤ x 4:=by rw [l0];exact_mod_cast lm
  have reb:(rebate49 D cut (t^2*U):ℚ)≤(back49 D cut t U:ℚ)+(du:ℚ)+9*(t.natDegree:ℚ):=by
    rw [uu]
    exact_mod_cast (show rebate49 D cut (t^2*U)≤ back49 D cut t U+U.natDegree+9*t.natDegree by unfold back49;omega)
  have thin:=Nat.cast_nonneg (α:=ℚ) (Graph47.thinCount6451 D t)
  have disc:0≤(Graph47.Ledger.tCut50 D t:ℚ):=by positivity
  unfold Graph47.Ledger.shade49
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [←wt,←l0,←l1,←l3,←cu,←uu]
  have wf:5242874≤D.W_F:=by have h:=D.hWF_lo;norm_num [wY] at h;omega
  rcases win with ⟨neg,sm⟩|⟨neg,fg⟩|⟨ge,neg⟩
  · unfold Pulse51 Pressure51 at neg
    rw [if_pos rfl] at neg
    have g:=(Nat.cast_le (α:=ℚ)).mpr (le_of_not_gt neg)
    push_cast [Nat.cast_sub wf] at g
    have h:=m.Trim51 pr jn jt jo (loss:=loss) (by positivity) lq (by exact_mod_cast sm) (by
      rw [wt,l0,l1,l3]
      linarith only [g])
    linarith only [h,disc,thin,reb,Nat.cast_nonneg (α:=ℚ) gap]
  · unfold Pulse51 Pressure51 at neg
    rw [if_neg (by decide : (1:ℕ)≠0)] at neg
    have g:=(Nat.cast_le (α:=ℚ)).mpr (le_of_not_gt neg)
    push_cast [Nat.cast_sub wf] at g
    have h:=m.Full51 pr jn jt jo (loss:=loss) (by positivity) lq (by
      rw [wt,l0,l1,l3]
      linarith only [g])
    rw [fg]
    linarith only [h,disc,thin,reb]
  · unfold Pulse51 Pressure51 at neg
    rw [if_pos rfl] at neg
    have g:=(Nat.cast_le (α:=ℚ)).mpr (le_of_not_gt neg)
    push_cast [Nat.cast_sub wf] at g
    have low:6640*(db:ℚ)-5312*(gap:ℚ)≤((6640*db-5312*gap:ℕ):ℚ):=by
      have a:=Nat.cast_le (α:=ℚ) |>.mpr (show 6640*db≤6640*db-5312*gap+5312*gap by omega)
      push_cast at a
      linarith only [a]
    have h:=m.Fold51 pr jn jt jo (loss:=loss) (by positivity) lq (gap:=gap) (by positivity) (by exact_mod_cast ge) (by
      rw [wt,l0,l1,l3]
      linarith only [g,low])
    linarith only [h,disc,thin,reb]

theorem Move48.active51 {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (m:Route48 D t db du ix cut U x z)
    (pr:NativeRates51 D cut t U db du x z) (cu:db=cut.natDegree) (uu:du=U.natDegree) (tn:t≠0)
    (loss gap:ℕ) (lm:loss≤ D.n0)
    (fail:¬Graph47.Ledger.shade49 D cut t U ix (320+loss+Tloss47 D t) gap 516):
    D.W_F≤5554181 ∧ ∀ B o d β:ℕ, Pulse51 D t B o d ix β→B≤7624*D.n0+6640*db →
      312*(D.n0+D.n1+D.n3+nativeExceptional D)≤312*92000+B:=by
  have jt:(Tloss47 D t:ℚ)≤(t.natDegree:ℚ):=by exact_mod_cast Tloss47_t D tn
  have jo:(Tloss47 D t:ℚ)≤x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
  have bad:Move48.unpaid x db t.natDegree du ix (rebate49 D cut (t^2*U)) (Tloss47 D t):=by
    have reb:(rebate49 D cut (t^2*U):ℚ)≤(back49 D cut t U:ℚ)+(du:ℚ)+9*(t.natDegree:ℚ):=by
      rw [uu]
      exact_mod_cast (show rebate49 D cut (t^2*U)≤ back49 D cut t U+U.natDegree+9*t.natDegree by unfold back49;omega)
    have thin:=Nat.cast_nonneg (α:=ℚ) (Graph47.thinCount6451 D t)
    have disc:0≤(Graph47.Ledger.tCut50 D t:ℚ):=by positivity
    have lq:(loss:ℚ)≤x 4:=by rw [l0];exact_mod_cast lm
    unfold Graph47.Ledger.shade49 at fail
    have h:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge fail)
    push_cast at h
    rw [←wt,←l0,←l1,←l3,←cu,←uu] at h
    unfold Move48.unpaid
    linarith only [h,reb,thin,disc,lq,Nat.cast_nonneg (α:=ℚ) gap]
  have wf:=D.hWF_lo
  norm_num [wY] at wf
  constructor
  · have h:=Move48.Height51 m pr (by positivity) jt jo bad
    rw [wt] at h
    have w:(D.W_F:ℚ)≤5554181:=by linarith only [h]
    exact_mod_cast w
  · intro B o d β ps cost
    have need:30234100000000+120220000*D.n3 ≤
        100000000*(D.W_F-5242874)+165490000*D.n0+130230000*D.n1+391460000*t.natDegree+165600000*ix+84298*B:=by
      have jn:=Tloss47_t D tn
      unfold Pulse51 Pressure51 at ps
      split at ps <;> omega
    have e:=Move48.Wide51 (B:=(B:ℚ)) m pr (by positivity) jt jo bad (by positivity)
    rw [wt,l0,l1,l3] at e
    have n:=(Nat.cast_le (α:=ℚ)).mpr need
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)] at n
    exact_mod_cast e (by exact_mod_cast cost) (by linarith only [n])

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

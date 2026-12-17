import ProximityPrize.SubmissionBinaryLower.InfLedger51
import ProximityPrize.SubmissionBinaryLower.BlockG48MBlend
import ProximityPrize.SubmissionBinaryLower.G48MWide
import ProximityPrize.SubmissionBinaryLower.G48MRoom
import ProximityPrize.SubmissionBinaryLower.G48MSmall
import ProximityPrize.SubmissionBinaryLower.G48MToll
import ProximityPrize.SubmissionBinaryLower.G48MEff
import ProximityPrize.SubmissionBinaryLower.G48MTrim
import ProximityPrize.SubmissionBinaryLower.G48MFull
import ProximityPrize.SubmissionBinaryLower.G48MFold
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

def Route48 (D:KerD45Data) (t:K[X]) (db du ix:ℕ) (cut U:K[X]) (x:ℕ→ℚ) (z:ℚ):=
  Move48 x z (nativeExceptional D) db t.natDegree du ix (HeightSlack47 D ix) (rebate49 D cut (t^2*U))

theorem Move48.need51 {gain o d:ℕ} {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (h:¬Pulse51 D t gain o d ix 0):
    Move48.limit51 x t.natDegree (Tloss47 D t) gain o d ix:=by
  simp only [Pulse51,Pressure51,if_pos rfl] at h
  have b:=Nat.cast_le (α:=ℚ) |>.mpr (le_of_not_gt h)
  push_cast [Nat.cast_sub (show 5242874≤ D.W_F by have wf:=D.hWF_lo;norm_num [wY] at wf;omega)] at b
  unfold Move48.limit51
  rw [wt,l0,l1,l3]
  linarith only [b]

theorem Move48.needCold51 {gain o d:ℕ} {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (h:¬Pulse51 D t gain o d ix 1):
    Move48.limitCold51 x t.natDegree (Tloss47 D t) gain o d ix:=by
  simp only [Pulse51,Pressure51,if_neg (by decide:(1:ℕ) ≠ 0)] at h
  have b:=Nat.cast_le (α:=ℚ) |>.mpr (le_of_not_gt h)
  push_cast [Nat.cast_sub (show 5242874≤ D.W_F by have wf:=D.hWF_lo;norm_num [wY] at wf;omega)] at b
  unfold Move48.limitCold51
  rw [wt,l0,l1,l3]
  linarith only [b]

theorem Move48.offer {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (m:Route48 D t db du ix cut U x z) (cu:db=cut.natDegree) (uu:du=U.natDegree) (tn:t≠0)
    (loss gap:ℕ) (lm:loss≤ D.n0)
    (win:(¬Pulse51 D t (6224*loss) 0 0 ix 0)∧db≤36 ∨
     (¬Pulse51 D t (6224*loss) 0 0 ix 1)∧gap=db ∨
     (36≤ db ∧ ¬Pulse51 D t (6224*loss+(6640*db-5312*gap)) 1 db ix 0)) :
    Graph47.Ledger.shade49 D cut t U ix (400+loss+Tloss47 D t) gap 510:=by
  unfold Route48 at m
  have jn:(0:ℚ)≤(Tloss47 D t:ℚ):=by positivity
  have jt:(Tloss47 D t:ℚ)≤(t.natDegree:ℚ):=by exact_mod_cast Tloss47_t D tn
  have jo:(Tloss47 D t:ℚ)≤ x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
  have lq:(loss:ℚ)≤ x 4:=by rw [l0];exact_mod_cast lm
  have reb:(rebate49 D cut (t^2*U):ℚ)≤(back49 D cut t U:ℚ)+(du:ℚ)+9*(t.natDegree:ℚ):=by
    rw [uu]
    exact_mod_cast (show rebate49 D cut (t^2*U)≤ back49 D cut t U+U.natDegree+9*t.natDegree by unfold back49;omega)
  have disc:0≤(Graph47.Ledger.tCut50 D t:ℚ):=by positivity
  unfold Graph47.Ledger.shade49
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [←wt,←l0,←l1,←l3,←cu,←uu]
  rcases win with ⟨neg,sm⟩|⟨neg,rfl⟩|⟨ge,neg⟩
  · have g:=Move48.need51 wt l0 l1 l3 neg
    push_cast at g
    have h:=m.Trim jn jt jo (loss:=loss) (by positivity) lq (by exact_mod_cast sm) g
    linarith only [h,disc,reb,Nat.cast_nonneg (α:=ℚ) gap]
  · have g:=Move48.needCold51 wt l0 l1 l3 neg
    push_cast at g
    have h:=m.Full jn jt jo (loss:=loss) (by positivity) lq g
    linarith only [h,disc,reb]
  · have g:=Move48.need51 wt l0 l1 l3 neg
    have low:6640*(db:ℚ)-5312*(gap:ℚ)≤((6640*db-5312*gap:ℕ):ℚ):=by
      have a:=Nat.cast_le (α:=ℚ) |>.mpr (show 6640*db≤6640*db-5312*gap+5312*gap by omega)
      push_cast at a
      linarith only [a]
    have h:=m.Fold jn jt jo (loss:=loss) (by positivity) lq (gap:=gap)
      (by positivity) (by exact_mod_cast ge) (by
        unfold Move48.limit51 at g ⊢
        push_cast at g
        linarith only [g,low])
    linarith only [h,disc,reb]

theorem Move48.ledger {x:ℕ→ℚ}
    (wt:x 1=(D.W_F:ℚ)-5242874) (l0:x 4=D.n0) (l1:x 5=D.n1) (l3:x 6=D.n3)
    (m:Route48 D t db du ix cut U x z) (cu:db=cut.natDegree) (uu:du=U.natDegree) (tn:t≠0):Ledger51 D t db du ix cut U:=by
  refine ⟨?_,?_,?_,?_,fun l g lm _=>Move48.offer wt l0 l1 l3 m cu uu tn l g lm⟩
  · exact_mod_cast Move48.Room m
  · exact_mod_cast Move48.Small m
  · have h:=Move48.Few m
    rw [l0] at h
    exact_mod_cast h
  intro loss gap lm fault
  have wf:=D.hWF_lo
  norm_num [wY] at wf
  have need:Move48.needs52 x db t.natDegree du ix (rebate49 D cut (t^2*U)):=by
    have reb:(rebate49 D cut (t^2*U):ℚ)≤(back49 D cut t U:ℚ)+(du:ℚ)+9*(t.natDegree:ℚ):=by
      rw [uu]
      exact_mod_cast (show rebate49 D cut (t^2*U)≤ back49 D cut t U+U.natDegree+9*t.natDegree by unfold back49;omega)
    have disc:0≤(Graph47.Ledger.tCut50 D t:ℚ):=by positivity
    have fl:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge fault)
    push_cast at fl
    rw [←wt,←l0,←l1,←l3,←cu,←uu] at fl
    have lo:(loss:ℚ)≤ x 4:=by rw [l0];exact_mod_cast lm
    have jt:(Tloss47 D t:ℚ)≤(t.natDegree:ℚ):=by exact_mod_cast Tloss47_t D tn
    unfold Move48.needs52
    linarith only [fl,lo,jt,disc,reb,Nat.cast_nonneg (α:=ℚ) gap]
  have jo:(Tloss47 D t:ℚ)≤ x 5:=by rw [l1];exact_mod_cast Tloss47_n D t
  have jt:(Tloss47 D t:ℚ)≤(t.natDegree:ℚ):=by exact_mod_cast Tloss47_t D tn
  refine ⟨?_,.inr ?_,?_,?_,?_,?_⟩
  · intro B o d β pass
    have h:=(Nat.cast_le (α:=ℚ)).mpr (pass.upper52 tn)
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)] at h
    rw [←wt,←l0,←l1,←l3] at h
    have e:=Move48.Wide m need (B:=B) (by positivity) h
    rw [l0,l1,l3] at e
    exact_mod_cast e
  · have h:=Move48.Toll m
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)]
    rw [wt,l0,l1,l3] at h
    linarith only [h]
  · have h:=Move48.TollPass m need
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 5242874≤ D.W_F by omega)]
    rw [wt,l0,l1,l3] at h
    linarith only [h]
  · have h:=Move48.Eff m need (by positivity) jt jo
    rw [wt,l0,l1,l3] at h
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 1048574≤ D.W_F by omega)]
    linarith only [h]
  · have h:=Move48.Mid m need (by positivity) jt jo
    rw [wt,l0,l1,l3] at h
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 1048574≤ D.W_F by omega)]
    linarith only [h]
  · have h:=Move48.Blend m need (by positivity) jt jo
    rw [wt,l0,l1,l3] at h
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast [Nat.cast_sub (show 1048574≤ D.W_F by omega)]
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

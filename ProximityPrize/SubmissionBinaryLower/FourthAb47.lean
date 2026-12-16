import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.FourthJoin47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

open Fourth47

def AbProto47 {D:KerD45Data} (s:KerD45Syzygy D) : Prop :=
  ∃f : Twin s, f.C0.derivative = 0 ∧ ¬ CrossObjective6430 D ∧
  2097163+11*D.n3 ≤ 7*cost D+8*(D.n0+D.n1) ∧
  1000*cost D+1310*(2*D.n0+D.n1) ≤ 300469000+1195*D.n3 ∧ D.gj 1≠0

def abTail48 (D:KerD45Data) : Prop :=
  1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(((tags47 D).card:ℤ)-D.n3) < 278132000000

def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D) : Prop :=
  ∃f : Twin s, f.C0.derivative = 0 ∧ ¬ CrossObjective6430 D ∧
  2097163+11*D.n3 ≤ 7*cost D+8*(D.n0+D.n1) ∧
  1000*cost D+1310*(2*D.n0+D.n1) ≤ 300469000+1195*D.n3 ∧ D.gj 1≠0 ∧ abTail48 D

theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s) :
    D.gj 1≠0 := by
  obtain ⟨_,_,_,_,_,mid,_⟩:=h
  exact mid

private theorem ab_num47 (t n m v d : ℤ)
    (nn : 0≤ n) (mn : 0≤ m) (vn : 0≤ v)
    (h : 2097163+11*v ≤ 7*t+8*(n+m))
    (sh : 1000*t+1310*(2*n+m) ≤ 300469000+1195*v)
    (no : ¬ 277832*1000000 ≤ 1000000*t+2411625*n+1205709*m-1110330*v-75537*d) :
    t+n+m≤303245 ∧ n+m≤5231 ∧ v≤2323 ∧ 288106≤ d := by
  push Not at no
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s) :
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ) ≤ 303245) ∧ D.n0+D.n1 ≤ 5231 ∧
    D.n3 ≤ 2323 ∧ 288106 ≤ (denominator (D.gj 2)).natDegree := by
  obtain ⟨_,_,bad,high,sh,_⟩:=h
  have nrow : ¬FourthRow47 D := by
    intro paid
    apply bad
    unfold CrossObjective6430
    right; right; right; right; right; right; right; right
    exact paid
  have lo := D.hWF_lo
  unfold cost at high sh
  norm_num [wY] at high sh lo
  have b := ab_num47 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by omega) (by omega) nrow
  exact ⟨b.1,by omega,by omega,by omega⟩

theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s) :
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ) ≤ 306000) ∧ D.n0+D.n1 ≤ 7152 ∧
    D.n3 ≤ 5070 ∧ 282000 ≤ (denominator (D.gj 2)).natDegree := by
  have := h.narrow
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace


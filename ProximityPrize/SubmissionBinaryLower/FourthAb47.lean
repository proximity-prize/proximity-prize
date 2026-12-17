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
def abTail48 (D:KerD45Data):Prop:=
  1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(((tags47 D).card:ℤ)-D.n3) < 280020000000
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
  ∃f:Twin s,f.C0.derivative=0 ∧ ¬ CrossObjective6430 D ∧
  2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
  1000*cost D+1310*(2*D.n0+D.n1)≤302400759+1195*D.n3∧D.gj 1≠0∧abTail48 D
theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
    D.gj 1≠0:=by
  obtain ⟨_,_,_,_,_,mid,_⟩:=h
  exact mid
theorem AbInput47.high49 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
    2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
  obtain ⟨f,_⟩:=h
  have hh:=f.cap.high
  have hs:=f.cap.syz
  have hr:=f.cap.raw
  have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw [loc_deg,low_card]
  omega
theorem ab_narrow6451 (t n m v d:ℤ)
    (nn:0 ≤ n) (mn:0 ≤ m) (vn:0 ≤ v)
    (high:2097166+11*v≤7*t+8*(n+m))
    (short:1000*t+1310*(2*n+m)≤302400759+1195*v)
    (unpaid:1000000*t+2411625*n+1205709*m-1110330*v-75537*d<279757000000):
    t+n+m≤311307 ∧ n+m≤16785 ∧ v≤7453 ∧ 262600 ≤ d:=by
  refine ⟨?_,?_,?_,?_⟩ <;> omega
theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤311307)∧D.n0+D.n1≤16785 ∧
    D.n3≤7453∧262600≤(denominator (D.gj 2)).natDegree:=by
  have high:=h.high49
  obtain ⟨_,_,bad,_,sh,_⟩:=h
  have nrow:1000000*((D.W_F:ℤ)-5242874)+2411625*(D.n0:ℤ)+1205709*(D.n1:ℤ)-
      1110330*(D.n3:ℤ)-75537*((denominator (D.gj 2)).natDegree:ℤ)<279757000000:=by
    apply lt_of_not_ge
    intro paid
    apply bad
    unfold CrossObjective6430
    right;right;right;right;right;right;right;right;right;right
    exact paid
  have lo:=D.hWF_lo
  unfold cost at high sh
  norm_num [wY] at high sh lo
  have b:=ab_narrow6451 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
     (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
     (by omega) (by omega) nrow
  exact ⟨b.1,by omega,by omega,by omega⟩
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
    ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤311307)∧D.n0+D.n1≤16785 ∧
    D.n3≤7453∧262600≤(denominator (D.gj 2)).natDegree:=by
  have:=h.narrow
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

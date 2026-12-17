import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Fourth47
theorem tag_price6451 (t n m v d e z i:ℤ)
    (pn:0 ≤ n) (pm:0 ≤ m) (pv:0 ≤ v) (pz:0 ≤ z) (pi:0 ≤ i)
    (high:2097166+11*v≤7*t+8*(n+m)) (den:d+4*z+4*i ≤ t)
    (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*d+23848*(e-v)<280020000000):
    e+56*n+6*m+13*v+12*z+12*i≤114752:=by
  by_contra h
  have extra:114753 ≤ e+56*n+6*m+13*v+12*z+12*i:=by omega
  linarith only [pn,pm,pv,pz,pi,high,den,tail,extra]
theorem AbInput47.tag_cap {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
    (tags47 D).card+50*D.n0+D.n1+D.n3≤114752:=by
  have high:=h.high49
  obtain ⟨_,_,_,_,_,_,tail⟩:=h
  have den:=Twin.deggcd47 _ D.g2_ne_zero
  have a:=(degABC D).1
  have lo:=D.hWF_lo
  unfold cost at high a
  norm_num [wY] at high lo a
  have v:=tag_price6451 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
      (tags47 D).card 0 0 (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) tail
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

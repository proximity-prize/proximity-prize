import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Fourth47
private theorem numer48 (t n m v d e:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (high:2097163+11*v≤7*t+8*(n+m)) (den:d≤ t)
    (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*d+23848*(e-v)<278132000000) :
    e+50*n<35601 := by linarith

theorem AbInput47.tag_cap {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s) :
    (tags47 D).card+50*D.n0 ≤ 35600 := by
  obtain ⟨_,_,_,high,_,_,tail⟩:=h
  have den := Twin.deggcd47 _ D.g2_ne_zero
  have a := (degABC D).1
  have lo := D.hWF_lo
  unfold cost at high a
  norm_num [wY] at high lo a
  have v := numer48 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
      (tags47 D).card (by omega) (by omega) (by omega) (by omega) (by omega) tail
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem ab_tag_price48 (t n m v e b d u i a l J : ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v) (pe:e≤35600)
    (pb:0≤ b) (pd:0≤ d) (pu:0≤ u) (pi:0 ≤ i) (pa:0≤ a)
    (big:2097163+11*v≤7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤300469000+1195*v)
    (lm:l≤80+n+J) (jm:J≤ m) (jd:J≤ d)
    (price:12*b+3*u+16*d+14*i+2*a+3*v≤7*t-2097166+8*(n+m)-8*v)
    (extra:12*b+3*u+16*d+14*i+2*a+3*v+2*(2*J-d)≤7*t-2097166+8*(n+m)-8*v) :
    325223020740072-1085524375*t-3104700318*n-1065256734*m+
      1302626789*v+7000000*(e+n+m+v)+8451200000*l+
      8223387500*b+9665000000*d+8580000000*i+1086000000*(a+u) ≤
      5010000000000+2900000000*J := by
  linarith

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47


import ProximityPrize.SubmissionBinaryLower.EvenMiddle52
import ProximityPrize.SubmissionBinaryLower.EvenMotion49
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)

variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open AstraLog6430

theorem sweep49 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    {bc c P db dt A0 A1 V D0 U F W AA C0 JT Q ρ lev52:ℤ}
    (pr:TerminalPointRows kind n)
    (raw:MoveAt48 db dt kind n)
    (bcz:kind=.zero→bc=0)
    (st:EvenReal48 P kind.lowAllowance bc kind.threeCredit n.determinantRoot
      (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
      n.leading n.secondNumerator c)
    (hP:16≤ P) (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
    (hC:0≤ C0) (hAA:0≤ AA) (hW:U≤ W)
    (hQ:0≤ Q) (nn:0≤ρ)
    (rb:8*(n.determinantRoot-2*db-dt)-4*(n.secondNumerator-n.firstDirection+db)+n.leading-34-31*kind.lowAllowance≤ρ)
    (mid:MidTicket52 kind n db dt (ρ+8*dt)) (hZ:0 ≤ lev52)
    (pay:∀ {i b v k t y w a G c bck τ:ℤ},
        EvenReal48 P i b v k t y w a G c→0≤ bck→8*k-4*w-34-31*i≤ bck →
          0 ≤ τ → MidBill52 i k t w a y G (bck+8*τ) →
          V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+JT*(if 0< G then y else 0)+Q*(bck+lev52*τ)):
    2*(V*kind.threeCredit-A0*kind.lowAllowance+A1*bc)+
      2*(2*D0+U+W)*db+(2*D0+3*U-W)*dt ≤
    2*(D0*n.determinantRoot+U*(2*n.terminalDenominator+n.finalSource)-
      W*(n.secondNumerator-n.firstDirection)-F*n.finalSource+AA*(n.leading-n.leading%2)+
      C0*c+JT*(if 0< n.secondNumerator then n.finalSource else 0)+Q*(ρ+lev52*dt)):=by
  rcases raw with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
  · have ms:=mid 0 n.effectivePole rfl (by decide) (by
      simpa only [mul_zero,Int.zero_emod,sub_zero,add_zero] using plainShape52 pr)
    simp only [mul_zero,Int.zero_emod,sub_zero,add_zero] at ms
    simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_left
      (pay (τ:=0) st nn (by have:=st.an;omega) le_rfl (by simpa only [mul_zero,add_zero] using ms)) (show (0:ℤ)≤2 by decide)
  · obtain ⟨kd,r,w,e⟩:=h.paid pr
    have z:bc=0:=by have:=st.bi;have:=st.bn;have:=h.low;omega
    have aa:=mul_nonneg hAA (show 0≤ n.leading-n.leading%2 by have:=st.an;omega)
    have cc:=mul_nonneg hC st.cn
    have ww:=mul_nonneg (sub_nonneg.mpr hW) st.an
    rw [h.low,h.three,z,ite_eq_right (not_lt.mpr h.noG.le)]
    have nonneg:=mul_nonneg hQ (add_nonneg nn (mul_nonneg hZ st.an))
    linarith only [nonneg,aa,cc,ww,congrArg (D0*·) kd,congrArg (U*·) r,congrArg (W*·) w,
      congrArg (F*·) e]
  have z:=pay (τ:=2*d) (tEven49 pr h bcz st hP hc) nn (by have:=h.a;omega)
    (by have:=h.pos;omega) (mid d _ rfl rfl (h.normalize pr))
  have ss:=mul_nonneg (sub_nonneg.mpr hW) (show 0≤ d%2 by omega)
  have aa:=mul_le_mul_of_nonneg_left (show n.leading-4*d+2*(d%2)-(n.leading-4*d+2*(d%2))%2≤ n.leading-n.leading%2 by
    have:=h.pos;omega) hAA
  linarith only [z,ss,aa]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

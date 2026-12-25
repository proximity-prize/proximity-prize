import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CpTotal60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option linter.unusedVariables false
set_option maxHeartbeats 6200000
set_option maxRecDepth 20000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem local65ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (pr:Prior .ns k l s a d o i b yy P R H T v) :
 0≤2*k-l-2*s+o+8*i+2*P:=by
 have h0:=r.data.site
 have h1:=r.data.parity37
 have h2:=r.data.leading
 have h3:=r.data.middle
 have h4:=r.data.factor
 have h5:=r.data.wronskian
 have h6:=r.data.plane
 have h7:=r.data.plane_upper
 have h8:=r.data.determinant
 have h9:=r.data.companion
 have h10:=r.data.source
 have h11:=r.data.second_source
 have h12:=r.data.denominator
 have h13:=r.data.second_factor
 have h14:=r.data.second_wronskian
 have h15:=r.data.polar
 have h16:=r.data.polar_lower
 have h17:=r.data.leading_odd
 have h18:=r.data.quartic
 have h19:=r.data.fourth
 have h20:=r.data.second_companion
 have u0:=r.bs
 have u1:=r.g0
 have u2:=r.g1
 have u3:=r.node
 have u4:=r.par
 have u5:=r.s0
 have u6:=r.boost
 have u7:=r.h0
 have u8:=r.hc
 have u9:=r.hh
 have u10:=r.tp
 have u11:=r.ro
 have u12:=r.one
 have u13:=r.sharp
 have u14:=r.sharper
 have u15:=r.yr
 have u16:=r.red
 have u17:=r.ke
 have u18:=r.tr
 have u19:=r.large
 have px:=charge r pr
 simp only[grade] at px
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ne:=spec.new
 simp only[Tag.extra] at ne
 obtain ⟨s0,s1,s2,s3⟩:=r.nz rfl
 have op:=pr.1 rfl
 have pay: s≤0 ∨ s≤ -R ∨ s≤ -g₁-T:=by clear * - h20 h12;omega
 by_cases lc:l≤2*i
 ·rcases pay with w|w|w
  ·clear * - lc w h0 h6 h8 h13 u4 s1;omega
  ·clear * - lc w h3 h5 h6 h7 h8 h13 u4 s3;omega
  ·clear * - lc w h13 u2 u4 u10 s1;omega
 rcases pay with w|w|w
 ·clear * - lc w h0 h7 h8 h9 h13 u4 s1;omega
 ·clear * - lc w h3 h5 h7 h8 h9 s3;omega
 clear * - lc w h0 h2 h3 h4 h5 h7 h9 h10 h13 h14 h15 u2 u4 u10 u13 u14 s0 s1 s3
 grind -ring (liaSteps:=5000)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

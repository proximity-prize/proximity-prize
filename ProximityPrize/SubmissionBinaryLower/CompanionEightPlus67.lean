import ProximityPrize.SubmissionBinaryLower.CpNative60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxHeartbeats 1200000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}

theorem r67beight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    {flag active:Bool} (det0:BonusSite64 .eight flag active (k+4*H) o l a g yy R T v w fee):
    0≤k+2*d+3*i+T:=by
 have tp:=r.tp
 by_cases pos:0≤d
 ·omega
 have vals:d= -1 ∧ o= -1 ∧ i=1 ∧ e=1 ∧ a=0 ∧ y=1:=by
  have se:=r.data.site
  have an:=r.data.leading
  have hn:=r.data.middle
  have eq:=r.data.factor
  have so:=r.data.source
  have ss:=r.data.second_source
  have fo:=r.data.second_factor
  omega
 have gp:0<g:=by
  have gy:=(r.node vals.2.2.2.1).1
  split at gy <;>omega
 have yr:yy=0:=r.red.resolve_left (ne_of_gt gp)
 obtain ⟨xr,_,_,zr,eq,_,_,ez,_,_,pick⟩:=r.raw.atPlace
 have pt:=pick.old rfl
 simp only [Tag.route,Route.point] at pt
 obtain ⟨_,_,_,z₀,_,_,_,ez₀,info⟩:=det0
 simp only [detail64] at info
 have cong:z₀%4=0:=info.2.1
 have k4:k%4=0:=by omega
 have t4:T%4=3:=by omega
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

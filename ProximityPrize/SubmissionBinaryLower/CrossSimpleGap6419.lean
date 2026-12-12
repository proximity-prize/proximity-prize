import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407

set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8000

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace AlphaCompanionOrderRows

variable {o g a h y m k Q loss R T θ g₁ z d₂ zpole piBound zd i e : ℤ}

theorem zero_cross_simple (data : AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ zpole piBound zd i e)
    (G_eq : g=g₁) (Y_eq : y=z) (i0 : i=0) (a1 : a=1) :
    3*loss+18*zpole+4 ≤ 18*k+4*a+6*d₂+60*i := by
  subst i a g₁ y
  obtain ⟨site,_,hn,fact,wr,mp,mu,kp,lim,_,zs,dn,sec,qeq,pol,low,lead,pi,tb,zc⟩ := data
  have e0 : 0 ≤ e := by omega
  have h2 : 2 ≤ h := by omega
  have d0 : 0 ≤ d₂ := by omega
  have pm : piBound ≤ 4*m+1 := by omega
  have tm : -m ≤ T := by omega
  have zp : zpole ≤ m := by
    by_cases pos : 0 < zpole
    · have z2 := (zc pos).2; omega
    omega
  clear pi tb site
  by_cases pos : 0 < zpole
  · have z1 := (zc pos).1
    clear zc
    by_cases kcase : θ-m < (m+1)/2
    · specialize pol kcase
      omega
    · omega
  · omega

end AlphaCompanionOrderRows

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

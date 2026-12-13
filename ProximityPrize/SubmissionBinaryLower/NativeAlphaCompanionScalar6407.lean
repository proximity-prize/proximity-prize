import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionNonzeroScalar6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionZeroScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 1800000

structure AlphaCompanionOrderRows (o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e : ℤ) : Prop where
  site : (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)
  leading : 0 ≤ a
  middle : -i ≤ h
  factor : a+h=2*o+y
  wronskian : θ=o+2*g
  plane : 0 ≤ m
  plane_upper : m ≤ 2*θ
  determinant : 2*((m+1)/2)-2*i ≤ k
  companion : loss ≤ max 0 (2*m-θ)+2*i
  source : y=0 ∨ y=1
  second_source : z=0 ∨ z=1
  denominator : 0 ≤ zd
  second_factor : o=2*d₂+z
  second_wronskian : Q=d₂+2*g₁
  polar : θ-m<(m+1)/2 → θ-m-i-a=2*R
  polar_lower : min ((m+1)/2) (θ-m)-i ≤ a+2*R
  leading_odd : o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2 ≤ Q
  quartic : piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
  fourth : -(piBound+1) ≤ 4*T
  second_companion : 0 < Z →
    Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-z-4*T)
  leading_sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-(e-i))+1)/2 ≤ Q
  leading_parity : a+e-i-m < 0 → (a+e-i-m)%2 = 0
  middle_parity : h+i-m < 0 → (h+i-m)%2 = 0

namespace AlphaCompanionOrderRows

variable {o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e : ℤ}

theorem nonzero_cross (data : AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
    (P wp : ℤ) (wp0 : 0 ≤ wp) (cross : P=d₂+2*wp)
    (middle_odd : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) :
    2*loss+2*Z ≤ 4*k+P+d₂+14*i := by
  let ep := (m+1)/2
  let pa := (max 0 (θ-ep-a)+1)/2
  let pb := (max 0 (θ-ep-h-i)+1)/2
  have ZB : 0 < Z → Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-(z+4*T)) := by
    simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
  rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have b := alpha_companion_exterior_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      data.plane_upper rfl data.determinant data.companion data.source data.second_source
      data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
      wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have b := alpha_companion_high_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      data.plane_upper rfl data.determinant data.companion data.source data.second_source
      data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
      wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have pi : piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)) := by
      simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
    exact alpha_companion_low_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
      data.leading data.middle data.factor data.wronskian data.plane data.plane_upper rfl
      data.determinant data.companion data.source data.second_source data.denominator data.second_factor
      data.second_wronskian rfl rfl data.polar data.leading_odd wp0 cross middle_odd pi data.fourth ZB

theorem zero_cross (data : AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
    (G_eq : g=g₁) (Y_eq : y=z)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ z=(if 0<g₁ then 1 else 0)) :
    3*loss+18*Z ≤ 18*k+4*a+6*d₂+60*i := by
  let ep := (m+1)/2
  let pa := (max 0 (θ-ep-a)+1)/2
  have ZB : 0 < Z → Z ≤ max (-(zd+R)) (-(g₁+T)) ∧ 4*Z ≤ max (piBound-4*zd) (-(z+4*T)) := by
    simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
  rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have b := alpha_companion_exterior_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      rfl data.determinant data.companion data.second_source data.denominator data.second_factor
      data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq Y_eq
      (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have b := alpha_companion_high_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
      rfl data.determinant data.companion data.source data.second_source data.denominator data.second_factor
      data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq
      (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
    simpa only [mul_zero,add_zero] using b
  · have pi : piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)) := by
      simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
    obtain ⟨hy,hz⟩ := at_node rfl
    exact alpha_companion_low_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
      data.leading data.middle data.factor data.wronskian data.plane rfl data.determinant data.companion
      data.denominator data.second_factor data.second_wronskian rfl data.polar data.polar_lower
      data.leading_odd hy hz G_eq pi data.fourth ZB

end AlphaCompanionOrderRows

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

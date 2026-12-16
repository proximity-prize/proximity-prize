import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallRows6407

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

private theorem small_unit
    (o g a h m k P loss R θ g₁ z d₂ wp charge : ℤ)
    (an : 0 ≤ a) (ol : -1 ≤ o) (hl : -1 ≤ h)
    (qt : θ=o+2*g) (mn : 0≤ m) (mt : m≤2*θ) (kl : 2*((m+1)/2)-2≤ k)
    (ul : loss≤ max 0 (2*m-θ)+2) (zo : z=0 ∨ z=1) (gn : 0≤ g₁)
    (fact : o=2*d₂+z) (polar : θ-m<(m+1)/2 → θ-m-1-a=2*R)
    (wfac : P=d₂+2*wp) (pn : 0≤ P)
    (pay : g-1-R-(max 0 (θ-(m+1)/2-h-1)+1)/2≤ P)
    (boost : a=0 → m+1≤ k+2)
    (minimum : 0< m → min 0 (min (1+h-2*m) (a+3+z+4*(R-g₁)))≤ a-4*m)
    (triangle : 0< g₁ → z=1 ∧ (wp≤ g ∨ g₁≤ g))
    (c0 : 0≤ charge) (cq : g₁≤ charge+4) (ce : charge%2=0) :
    2*loss≤2*k+P+d₂+charge+8 := by
  have nonneg : 0 ≤ P+d₂ := by omega
  by_cases large : θ< m
  · specialize polar (by omega)
    specialize minimum (by omega)
    rw [max_eq_right (by omega : 0 ≤ 2*m-θ)] at ul
    have hm : max 0 (θ-(m+1)/2-h-1) ≤ θ-(m+1)/2 :=
      max_le (by omega) (by omega)
    have cross : m-θ+(m+1)/2+a-z-2 ≤ 2*(P+d₂) := by omega
    clear hm pay
    rw [min_le_iff,min_le_iff] at minimum
    by_contra deficit
    let u := m-θ
    let M := (m+1)/2
    let q := k-m+2
    have lim : P+d₂+charge ≤ 2*u-2*q-2 := by omega
    have high : 2*m-u-a+1 ≤ 2*g₁ := by omega
    clear minimum ul ce deficit
    have tiny : a< m := by omega
    have pos : 0< g₁ := by omega
    obtain ⟨rfl,tr⟩ := triangle pos
    have root : wp≤ g := by omega
    clear tr zo
    have small : a≤3*(M-u)+1 := by omega
    have wall : M+4*(M-u)+2*q≤6 := by omega
    have eq : u=M := by omega
    have zero : a=0 := by omega
    specialize boost zero
    omega
  · omega

theorem alpha_small_credit6435
    (o g a h y m k P loss R T θ g₁ z d₂ wp zd yd i e H nr : ℤ)
    (B : AlphaSmallRows o g a h y m k P loss R T θ g₁ z d₂ wp zd yd i e)
    (Hcase : H=1 ∨ H=2 ∨ H=4) (power : g₁=H*nr)
    (b : ℤ) (bi : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → m+1 ≤ k+2*i) (pn : 0≤ P) :
    2*loss≤2*k+P+d₂+H*(nr-nr%2)+10*i-2*b := by
  by_cases bz : b=0
  · rw [bz,mul_zero,sub_zero]
    exact alpha_small_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B Hcase power
  rcases B with ⟨site,an,ol,hl,_,qt,mn,mt,kl,ul,zo,gn,red,fact,_,polar,_,wfac,pay,
    ydn,tri,_,roots,_,minimum⟩
  have ib : i=1 := by clear * - site bi bz; omega
  have eb : e=1 := by clear * - site ib; omega
  have bb : b=1 := by clear * - ib bi bz; omega
  subst i e b
  have tr (pos : 0< g₁) : z=1 ∧ (wp≤ g ∨ g₁≤ g) := by
    have hz := (roots rfl).2
    rw [ite_eq_left pos] at hz
    exact ⟨hz,by clear * - pos red ydn tri; omega⟩
  have hm : 0< m → min 0 (min (1+h-2*m) (a+3+z+4*(R-g₁)))≤ a-4*m := by
    simpa only [sub_self,mul_zero,mul_one,add_zero] using minimum
  have charge : 0≤ H*(nr-nr%2) ∧ g₁≤ H*(nr-nr%2)+4 ∧ H*(nr-nr%2)%2=0 := by
    clear * - Hcase power gn
    rcases Hcase with rfl | rfl | rfl <;> omega
  have paid := small_unit o g a h m k P loss R θ g₁ z d₂ wp _
    an ol hl qt mn mt kl ul zo gn fact polar wfac pn pay (boost rfl) hm tr charge.1 charge.2.1 charge.2.2
  clear * - paid
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source unit FirstScalar41.lean
section UnitOfFirstScalar41
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 4600

private theorem penalty_bound_311 (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x - h) + 1) / 2 ≤ x := by
  rcases le_total 0 (x - h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega

theorem first_six6441 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
    5*loss+2*o+a%2 ≤ 5*k+2*P+6*C+22*i+a := by
  dsimp only at plane pole
  rcases orders with ⟨ho, hg, ha, hh, hah, hy, hy'⟩
  rcases plane with ⟨hm, hm', hk, hl⟩
  rcases payers with ⟨hp, hp', hq, hcp, hcq⟩
  by_cases deep : o + 2 * g < m
  · let sig := m - (o + 2 * g)
    let x := o + 2 * g - (m + 1) / 2
    let e := 2 * ((m + 1) / 2) - m
    obtain ⟨hr, hb, hw⟩ := pole deep
    have hx : 0 ≤ x := by dsimp [x]; clear * - hm hm'; omega
    have he : e = 0 ∨ e = 1 := by dsimp [e]; clear * - m; omega
    have hB := penalty_bound_311 x (h + i) hx (by linarith only [hh])
    rw [show x - (h + i) = x - h - i by ring] at hB
    have hA := penalty_bound_311 x a hx ha
    change g - i - R - (max 0 (x - h - i) + 1) / 2 ≤ P at hb
    change o + g - a - R - (max 0 (x - a) + 1) / 2 ≤ Q at hw
    have ht : o + 2 * g = sig + 2 * x + e := by dsimp [x, sig, e]; ring
    have hr' : 2 * R = -sig - i - a := by dsimp [sig]; linarith only [hr]
    have hP : 2 * sig + a + e - o - i ≤ 2 * P := by linarith only [hr', ht, hB, hb]
    have hQ : 2 * sig + o + e + i - a ≤ 2 * Q := by linarith only [hr', ht, hA, hw]
    have hpos : 0 ≤ 2 * m - (o + 2 * g) := by linarith only [deep, hm]
    rw [max_eq_right hpos] at hl
    have extra : 0 < a → 0 < x → 2*sig+o+e+i-a+2 ≤ 2*Q := by
      intro ap xp
      have hpa : (max 0 (x-a)+1)/2 ≤ x-1 := by clear * - ap xp; omega
      linarith only [hr', ht, hpa, hw]
    have hs : 0 < sig := by clear * - deep sig; unfold sig; omega
    have core : 5*sig+2*o+a%2 ≤ 2*P+6*C+2*i+a+5*e := by
      have moreP : 0 < h+i → 0 < x → 2*sig+a+e-o-i+2 ≤ 2*P := by
        intro ap xp
        have hpb : (max 0 (x-h-i)+1)/2 ≤ x-1 := by clear * - ap xp; omega
        linarith only [hr', ht, hpb, hb]
      have hcap : 4*C ≥ 2*sig+2*o+e+i-a-3 := by clear * - hcq hQ; omega
      by_contra bad
      have small : a+15*e+5*i < 9+2*(a%2) := by clear * - hcap bad hP; omega
      have e0 : e=0 := by clear * - small hs ha he site; omega
      have os : o%2=sig%2 := by clear * - ht e0; omega
      have ap : a%2=(sig+i)%2 := by clear * - hr'; omega
      let c : ℤ := o%2
      let A : ℤ := (a-i-c)/2
      have hc : c=0 ∨ c=1 := by clear * - c; unfold c; omega
      have form : a=2*A+i+c := by unfold A c; clear * - os ap; omega
      have cp : 2*P ≥ 2*sig+2*A-2*(o/2) := by unfold c at form; clear * - hP form e0; omega
      have cv : 2*C ≥ sig-c+2*(o/2)+2*((c-A)/2) := by
        unfold c at *; clear * - form hcq hQ os e0; omega
      have test : 4*A+3*i-4*c-a%2+6*((c-A)/2)<0 := by
        unfold c at *; clear * - bad e0 cp form cv; omega
      have posA : a>0 ∧ A≥0 := by clear * - form test hc site ha; omega
      by_cases xp : 0< x
      · have tmp := extra posA.1 xp
        have cv2 : 2*C ≥ sig-c+2*(o/2)+2*((c-A+1)/2) := by
          unfold c at *; clear * - form hcq tmp os e0; omega
        have test2 : 4*A+3*i-4*c-a%2+6*((c-A+1)/2)<0 := by
          unfold c at *; clear * - bad e0 cp form cv2; omega
        have specs : A=1 ∧ a=3 ∧ c=1 ∧ i=0 := by clear * - form test2 hc site ha; omega
        by_cases more : 0< h+i
        · have mp := moreP more xp
          unfold c at *; clear * - bad mp cv2 specs e0; omega
        · unfold c at *; clear * - more specs hah hy cp hcp bad e0 os; omega
      · have lim : a≤ i-o%2 ∨ 2*o+i+o%2≤ a := by
          clear * - oddMin ht hP hQ e0 hx xp; omega
        rcases lim with l|l
        · unfold c at *; clear * - l form test site ha; omega
        · have col : 2*C ≥ 2*(o/2)+sig+o%2 := by
            unfold c at *; clear * - l cp hcp os form; omega
          unfold c at *; clear * - col cp bad e0 os form posA site; omega
    dsimp only [sig,e] at core
    linarith only [core,hl,hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    have ab : a≤2*o+1+i := by omega
    clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
    have bound : loss ≤ k+4*i := by clear * - hk hl hm deep; omega
    by_contra bad
    have exc : (i=0 ∧ o=1 ∧ a≤1) ∨ (i=1 ∧ o= -1 ∧ a=0) := by
      clear * - hp hp' hc bound ho ha bad site ab
      rcases site with h|h <;> omega
    rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
    · apply pos i0 oo aa
      all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
    · apply neg oo aa
      all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega

end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
end UnitOfFirstScalar41

-- Source unit FirstOrderBonus46.lean
section UnitOfFirstOrderBonus46
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4600

private theorem penalty46 (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x - h) + 1) / 2 ≤ x := by
  rcases le_total 0 (x - h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega

theorem first_order_bonus46 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False)
    (b : ℤ) (allow : 0≤ b ∧ b≤ i) (one : b=1 → o=1 → k= -2 → loss=2 → 2≤ a) :
    5*loss+2*o+a%2 ≤ 5*k+2*P+6*C+22*i+a-b := by
  by_cases z : b=0
  · rw [z,sub_zero]
    exact first_six6441 i o g a h y m k P Q C loss R site orders plane payers oddMin pole neg pos
  have b1 : b=1 ∧ i=1 := by clear * - site allow z; omega
  dsimp only at plane pole
  rcases orders with ⟨ho, hg, ha, hh, hah, hy, hy'⟩
  rcases plane with ⟨hm, hm', hk, hl⟩
  rcases payers with ⟨hp, hp', hq, hcp, hcq⟩
  by_cases deep : o + 2 * g < m
  · let sig := m - (o + 2 * g)
    let x := o + 2 * g - (m + 1) / 2
    let e := 2 * ((m + 1) / 2) - m
    obtain ⟨hr, hb, hw⟩ := pole deep
    have hx : 0 ≤ x := by dsimp [x]; clear * - hm hm'; omega
    have he : e = 0 ∨ e = 1 := by dsimp [e]; clear * - m; omega
    have hB := penalty46 x (h + i) hx (by linarith only [hh])
    rw [show x - (h + i) = x - h - i by ring] at hB
    have hA := penalty46 x a hx ha
    change g - i - R - (max 0 (x - h - i) + 1) / 2 ≤ P at hb
    change o + g - a - R - (max 0 (x - a) + 1) / 2 ≤ Q at hw
    have ht : o + 2 * g = sig + 2 * x + e := by dsimp [x, sig, e]; ring
    have hr' : 2 * R = -sig - i - a := by dsimp [sig]; linarith only [hr]
    have hP : 2 * sig + a + e - o - i ≤ 2 * P := by linarith only [hr', ht, hB, hb]
    have hQ : 2 * sig + o + e + i - a ≤ 2 * Q := by linarith only [hr', ht, hA, hw]
    have hpos : 0 ≤ 2 * m - (o + 2 * g) := by linarith only [deep, hm]
    rw [max_eq_right hpos] at hl
    have extra : 0 < a → 0 < x → 2*sig+o+e+i-a+2 ≤ 2*Q := by
      intro ap xp
      have hpa : (max 0 (x-a)+1)/2 ≤ x-1 := by clear * - ap xp; omega
      linarith only [hr', ht, hpa, hw]
    have hs : 0 < sig := by clear * - deep sig; unfold sig; omega
    have core : 5*sig+2*o+a%2 ≤ 2*P+6*C+2*i+a+5*e-b := by
      have moreP : 0 < h+i → 0 < x → 2*sig+a+e-o-i+2 ≤ 2*P := by
        intro ap xp
        have hpb : (max 0 (x-h-i)+1)/2 ≤ x-1 := by clear * - ap xp; omega
        linarith only [hr', ht, hpb, hb]
      have hcap : 4*C ≥ 2*sig+2*o+e+i-a-3 := by clear * - hcq hQ; omega
      by_contra bad
      have small : a+15*e+3*i < 9+2*(a%2) := by clear * - hcap bad hP b1; omega
      have e0 : e=0 := by clear * - small hs ha he site; omega
      have os : o%2=sig%2 := by clear * - ht e0; omega
      have ap : a%2=(sig+i)%2 := by clear * - hr'; omega
      have lim : x=0 → a≤ i-o%2 ∨ 2*o+i+o%2≤ a := by
        intro xx
        clear * - oddMin ht hP hQ e0 xx
        omega
      clear * - b1 bad lim ho hP hQ ha e0 hx os ap hs extra moreP small hcp hcq hh hah hy hy'
      by_cases xp : 0< x
      · by_cases aa : 0< a
        · have := extra aa xp
          omega
        · omega
      · have qq := lim (by omega)
        have aa : a≤2*o+1+i := by clear * - hah hy' hh; omega
        have pair : a=1-o%2 ∨ a=2*o+1+o%2 := by clear * - qq aa ha ap os b1; omega
        clear * - pair ho ha hs b1 bad hP hQ e0 os ap hcp hcq
        have odd : o%2=0 ∨ o%2=1 := by omega
        rcases pair with h|h <;> rcases odd with z|z <;> omega
    dsimp only [sig,e] at core
    linarith only [core,hl,hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    have ab : a≤2*o+1+i := by omega
    have bound : loss ≤ k+4*i := by clear * - hk hl hm deep; omega
    by_contra bad
    have exc : (o=1 ∧ a≤1) ∨ (o= -1 ∧ a=0) := by
      clear * - hp hp' hc bound ho ha bad b1 ab
      omega
    rcases exc with ⟨oo,aa⟩|⟨oo,aa⟩
    · have kk : k= -2 ∧ loss=2 := by clear * - oo aa bad ha hm hk hl hp hc deep b1 hg;omega
      have := one b1.1 oo kk.1 kk.2
      omega
    · apply neg oo aa
      all_goals clear * - b1 oo aa bad ha hm hk hl hp hc deep; omega

end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
end UnitOfFirstOrderBonus46

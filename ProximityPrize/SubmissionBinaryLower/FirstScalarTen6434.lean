import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

private theorem penalty_bound_311 (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x - h) + 1) / 2 ≤ x := by
  rcases le_total 0 (x - h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega

theorem first_ten6434 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
    10*loss+2*o+a%2 ≤ 10*k+6*P+10*C+42*i+a := by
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
    have hs : 0 < sig := by unfold sig; omega
    have core : 10*sig+2*o+a%2 ≤ 6*P+10*C+2*i+a+10*e := by
      clear * - site ha he ht hcq hcp hP hQ oddMin hs extra hr'
      have base : 10*sig+2*o+a%2 ≤ 6*P+10*C+2*i+a+10*e ∨
          2*sig+3*a+31*e+3*i < 10+5*(o%2)+2*(a%2) := by
        clear * - hP hQ hcq; omega
      rcases base with done|small
      · exact done
      have e0 : e=0 := by clear * - small hs he site ha; omega
      by_cases az : a=0
      · clear * - site az hr' hcq hs hP hQ e0
        rcases site with h|h <;> omega
      have ap : 0< a := by omega
      by_cases xp : 0< x
      · have q := extra ap xp
        clear * - ap q hP site hs e0 hcq
        omega
      by_cases oo : o%2=0
      · clear * - site hr' hcq hP hQ hs oo e0 ap
        rcases site with h|h <;> omega
      have lim := oddMin oo
      clear * - hP hQ hcp ht xp hs oo e0 ap lim site
      rcases site with h|h <;> omega
    dsimp only [sig,e] at core
    linarith only [core,hl,hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    have ab : a≤2*o+1+i := by omega
    clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
    by_contra bad
    have bound : loss ≤ k+4*i := by clear * - hk hl hm deep; omega
    have exc : (i=0 ∧ o=1 ∧ a≤1) ∨ (i=1 ∧ o= -1 ∧ a=0) := by
      clear * - hp hc bound ho ha bad site ab
      rcases site with h|h <;> omega
    rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
    · apply pos i0 oo aa
      all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
    · apply neg oo aa
      all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega

theorem first_four6436 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
    4*loss+o+a%2 ≤ 4*k+2*P+4*C+17*i+a := by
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
    have hs : 0 < sig := by unfold sig; omega
    have core : 4*sig+o+a%2 ≤ 2*P+4*C+i+a+4*e := by
      clear * - site ha ho he ht hcq hcp hP hQ oddMin hs extra hr' hx hp hp' hq
      by_contra bad
      have small : a+6*e+i < 2+o%2+a%2 := by clear * - hP hQ hcq bad; omega
      have e0 : e=0 := by clear * - small hs he site ha; omega
      by_cases az : a=0
      · clear * - site az hr' hcq hcp hs hP hQ e0 bad hp hp' ho hq
        rcases site with h|h <;> omega
      have ap : 0< a := by omega
      by_cases xp : 0< x
      · have q := extra ap xp
        clear * - ap q hP site hs e0 hcq hcp bad hr'
        rcases site with h|h <;> omega
      by_cases oo : o%2=0
      · clear * - site hr' hcq hcp hP hQ hs oo e0 ap bad
        rcases site with h|h <;> omega
      have lim := oddMin oo
      clear * - hP hQ hcp hcq ht xp hx hs oo e0 ap lim site bad hr'
      rcases site with h|h <;> omega
    dsimp only [sig,e] at core
    linarith only [core,hl,hk]
  · have hc : o / 2 ≤ C := by clear * - hcp hp'; omega
    have ab : a≤2*o+1+i := by omega
    clear * - hp hp' hc site ho ha neg pos hm hk hl deep ab
    by_contra bad
    have bound : loss ≤ k+4*i := by clear * - hk hl hm deep; omega
    have exc : (i=0 ∧ o=1 ∧ a≤1) ∨ (i=1 ∧ o= -1 ∧ a=0) := by
      clear * - hp hc bound ho ha bad site ab
      rcases site with h|h <;> omega
    rcases exc with ⟨i0,oo,aa⟩|⟨i1,oo,aa⟩
    · apply pos i0 oo aa
      all_goals clear * - i0 oo aa bad ha hm hk hl hp hc deep; omega
    · apply neg oo aa
      all_goals clear * - i1 oo aa bad ha hm hk hl hp hc deep; omega

theorem first_five6438 (i o g a h y m k P Q C loss R : ℤ)
    (site : i = 0 ∨ i = 1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a + h = 2 * o + y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o + 2 * g
             0 ≤ m ∧ m ≤ 2 * th ∧ 2 * ((m + 1) / 2) - 2 * i ≤ k ∧
               loss ≤ max 0 (2 * m - th) + 2 * i)
    (payers : 0 ≤ P ∧ o / 2 ≤ P ∧ o / 2 ≤ Q ∧
      o / 2 + (P - o / 2) / 2 ≤ C ∧ o / 2 + (Q - o / 2) / 2 ≤ C)
    (oddMin : o % 2 ≠ 0 → min P Q ≤ o / 2 + 2 * g)
    (pole : let th := o + 2 * g
            let e := (m + 1) / 2
            th < m → th - m - i - a = 2 * R ∧
              g - i - R - (max 0 (th - e - h - i) + 1) / 2 ≤ P ∧
              o + g - a - R - (max 0 (th - e - a) + 1) / 2 ≤ Q)
    (neg : o = -1 → a=0 → k= -2 → loss=2 → False)
    (pos : i=0 → o=1 → a≤1 → k=0 → loss=0 → False) :
    5*loss+4*o+2*(a%2) ≤ 5*k+2*P+10*C+24*i+2*a := by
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
    have hs : 0 < sig := by unfold sig; omega
    have core : 5*sig+4*o+2*(a%2) ≤ 2*P+10*C+4*i+2*a+5*e := by
      have moreP : 0 < h+i → 0 < x → 2*sig+a+e-o-i+2 ≤ 2*P := by
        intro ap xp
        have hpb : (max 0 (x-h-i)+1)/2 ≤ x-1 := by clear * - ap xp; omega
        linarith only [hr', ht, hpb, hb]
      have hcap : 4*C ≥ 2*sig+2*o+e+i-a-3 := by clear * - hcq hQ; omega
      by_contra bad
      have small : 4*sig+a+17*e+11*i < 15+4*(a%2) := by clear * - hcap bad hP; omega
      have e0 : e=0 := by clear * - small hs ha he site; omega
      have i0 : i=0 := by
        rcases site with hz|ho
        · exact hz
        have s1 : sig=1 := by clear * - small ha hs e0 ho; omega
        have ev : a%2=0 := by clear * - hr' s1 ho; omega
        clear * - small ha ev s1 ho e0
        omega
      have os : o%2=sig%2 := by clear * - ht e0; omega
      have ap : a%2=sig%2 := by clear * - hr' i0; omega
      by_cases so : sig%2=0
      · have tmp : 4*C ≥ 2*sig+2*o-a-2 := by clear * - hcq hQ os so e0 i0; omega
        have d : 4*sig+a<10 := by clear * - bad hP tmp e0 i0 so ap; omega
        have de : sig=2 ∧ a=0 := by clear * - d ha hs so ap; omega
        clear * - de os so hQ hcq bad hP e0 i0
        omega
      have oo : o%2=1 := by clear * - os so; omega
      have aa : a%2=1 := by clear * - ap so; omega
      have bound : sig=1 ∨ sig=3 := by clear * - small ha hs so i0 e0; omega
      by_cases xp : 0< x
      · have inc := extra (by clear * - aa ha; omega) xp
        have tmp : 4*C ≥ 2*sig+2*o-a-1 := by clear * - hcq inc e0 i0; omega
        have d : 4*sig+a < 9 := by clear * - bad hP tmp e0 i0 aa; omega
        have de : sig=1 ∧ (a=1 ∨ a=3) := by clear * - d ha hs aa; omega
        have oo3 : 3 ≤ o := by clear * - de oo ho i0 hP hcp bad e0 hcq inc; omega
        have p := moreP (by clear * - oo3 de hah hy i0; omega) xp
        clear * - de p hcp hcq inc bad e0 i0 oo
        omega
      · have limit := oddMin (by omega)
        have hA : 2*o+1 ≤ a := by
          clear * - limit ht hP hQ e0 i0 oo ha hx xp
          omega
        clear * - hA oo ho i0 e0 hP hcp bound bad ht xp hx ha
        rcases bound with h|h <;> omega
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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

private theorem penalty_bound (x h : ℤ) (hx : 0 ≤ x) (hh : 0 ≤ h) :
    (max 0 (x-h)+1)/2 ≤ x := by
  rcases le_total 0 (x-h) with h₁ | h₁
  · rw [max_eq_right h₁]; omega
  · rw [max_eq_left h₁]; omega

private theorem order_core (i o a e sig P Q C R x g : ℤ)
    (site : i=0 ∨ i=1) (ha : 0 ≤ a) (he : e=0 ∨ e=1)
    (ht : o+2*g=sig+2*x+e) (hr : 2*R= -sig-i-a)
    (hP : 2*sig+a+e-o-i ≤ 2*P) (hQ : 2*sig+o+e+i-a ≤ 2*Q)
    (hcq : o/2+(Q-o/2)/2 ≤ C) :
    5*sig ≤ 4*P+2*C+o+5*e+3*i := by
  have hj : o ≤ 2*(o/2)+1 := by omega
  have hc : Q+o/2-1 ≤ 2*C := by omega
  by_cases h : 3 ≤ 3*a+15*e+3*i
  · linarith only [h,hP,hQ,hj,hc]
  · have hz : a=0 ∧ e=0 ∧ i=0 := by omega
    obtain ⟨rfl,he0,rfl⟩ := hz
    have hdiv : o/2 = -R+x-g := by omega
    have hc' : o/2-R ≤ C := by omega
    linarith only [hP,hc',hdiv,hr,he0,ht]

private theorem shallow_order (i o P C k m loss theta : ℤ) (site : i=0 ∨ i=1)
    (ho : -i ≤ o) (hp : 0 ≤ P) (hc : o/2 ≤ C) (hm : 0 ≤ m)
    (h : m ≤ theta) (hk : 2*((m+1)/2)-2*i ≤ k)
    (hl : loss ≤ max 0 (2*m-theta)+2*i) :
    5*loss ≤ 5*k+4*P+2*C+o+23*i := by
  rcases site with rfl | rfl <;> omega

/-- One set of integer order bounds for exterior points and high nodes
(i=0), and for omitted nodes (i=1). All multiplicities are unbounded. -/
theorem alpha_first_discriminant_scalar (i o g a h y m k P Q C loss R : ℤ)
    (site : i=0 ∨ i=1)
    (orders : -i ≤ o ∧ 0 ≤ g ∧ 0 ≤ a ∧ -i ≤ h ∧
      a+h=2*o+y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o+2*g
             0 ≤ m ∧ m ≤ 2*th ∧ 2*((m+1)/2)-2*i ≤ k ∧
               loss ≤ max 0 (2*m-th)+2*i)
    (payers : 0 ≤ P ∧ o/2 ≤ P ∧ o/2 ≤ Q ∧
      o/2+(P-o/2)/2 ≤ C ∧ o/2+(Q-o/2)/2 ≤ C)
    (pole : let th := o+2*g
            let e := (m+1)/2
            th < m → th-m-i-a = 2*R ∧
              g-i-R-(max 0 (th-e-h-i)+1)/2 ≤ P ∧
              o+g-a-R-(max 0 (th-e-a)+1)/2 ≤ Q) :
    5*loss ≤ 5*k+4*P+2*C+o+23*i := by
  dsimp only at plane pole
  rcases orders with ⟨ho,hg,ha,hh,hah,hy,hy'⟩
  rcases plane with ⟨hm,hm',hk,hl⟩
  rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
  by_cases deep : o+2*g < m
  · let sig := m-(o+2*g)
    let x := o+2*g-(m+1)/2
    let e := 2*((m+1)/2)-m
    obtain ⟨hr,hb,hw⟩ := pole deep
    have hx : 0 ≤ x := by
      dsimp [x]; clear * - hm hm'; omega
    have he : e=0 ∨ e=1 := by
      dsimp [e]; clear * - m; omega
    have hB := penalty_bound x (h+i) hx (by linarith only [hh])
    rw [show x-(h+i)=x-h-i by ring] at hB
    have hA := penalty_bound x a hx ha
    change g-i-R-(max 0 (x-h-i)+1)/2 ≤ P at hb
    change o+g-a-R-(max 0 (x-a)+1)/2 ≤ Q at hw
    have ht : o+2*g=sig+2*x+e := by dsimp [x,sig,e]; ring
    have hr' : 2*R= -sig-i-a := by dsimp [sig]; linarith only [hr]
    have hP : 2*sig+a+e-o-i ≤ 2*P := by linarith only [hr',ht,hB,hb]
    have hQ : 2*sig+o+e+i-a ≤ 2*Q := by linarith only [hr',ht,hA,hw]
    have hsl := order_core i o a e sig P Q C R x g site ha he ht hr' hP hQ hcq
    have hh₁ : 0 ≤ 2*m-(o+2*g) := by linarith only [deep,hm]
    rw [max_eq_right hh₁] at hl
    dsimp only [sig,e] at hsl
    linarith only [hsl,hl,hk]
  · have hc : o/2 ≤ C := by clear * - hcp hp'; omega
    exact shallow_order i o P C k m loss (o+2*g) site ho hp hc hm (le_of_not_gt deep) hk hl

/-- Sharpened three-site scalar bound: at a `k = 3` site (`i = 0`, `a = 1`, `h >= 2`,
`o >= 1`, and `m + 4 <= 2*(o + 2*g)` in the deep regime) one extra unit is saved. -/
theorem alpha_first_discriminant_scalar_three (o g a h y m k P Q C loss R : ℤ)
    (orders : 1 ≤ o ∧ 0 ≤ g ∧ a = 1 ∧ 2 ≤ h ∧
      a+h=2*o+y ∧ 0 ≤ y ∧ y ≤ 1)
    (plane : let th := o+2*g
             0 ≤ m ∧ m ≤ 2*th ∧ 2*((m+1)/2) ≤ k ∧
               loss ≤ max 0 (2*m-th) ∧ (th < m → m + 4 ≤ 2*th))
    (payers : 0 ≤ P ∧ o/2 ≤ P ∧ o/2 ≤ Q ∧
      o/2+(P-o/2)/2 ≤ C ∧ o/2+(Q-o/2)/2 ≤ C)
    (pole : let th := o+2*g
            let e := (m+1)/2
            th < m → th-m-a = 2*R ∧
              g-R-(max 0 (th-e-h)+1)/2 ≤ P ∧
              o+g-a-R-(max 0 (th-e-a)+1)/2 ≤ Q) :
    5*loss ≤ 5*k+4*P+2*C+o-1 := by
  dsimp only at plane pole
  rcases orders with ⟨ho,hg,ha1,hh,hah,hy,hy'⟩
  rcases plane with ⟨hm,hm',hk,hl,hdeep4⟩
  rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
  by_cases deep : o+2*g < m
  · let sig := m-(o+2*g)
    let x := o+2*g-(m+1)/2
    let e := 2*((m+1)/2)-m
    obtain ⟨hr,hb,hw⟩ := pole deep
    have h4 := hdeep4 deep
    have hx : 2 ≤ x := by dsimp [x]; clear * - h4; omega
    have he : e=0 ∨ e=1 := by dsimp [e]; clear * - m; omega
    have hB : (max 0 (x-h)+1)/2 ≤ x-1 := by clear * - hx hh; omega
    have hA : (max 0 (x-a)+1)/2 ≤ x-1 := by clear * - hx ha1; omega
    change g-R-(max 0 (x-h)+1)/2 ≤ P at hb
    change o+g-a-R-(max 0 (x-a)+1)/2 ≤ Q at hw
    have ht : o+2*g=sig+2*x+e := by dsimp [x,sig,e]; ring
    have hr' : 2*R= -sig-a := by dsimp [sig]; linarith only [hr]
    have hP : 2*sig+a+e-o+2 ≤ 2*P := by linarith only [hr',ht,hB,hb]
    have hQ : 2*sig+o+e-a+2 ≤ 2*Q := by linarith only [hr',ht,hA,hw]
    have hj : o ≤ 2*(o/2)+1 := by omega
    have hc : Q+o/2-1 ≤ 2*C := by omega
    have he0 : 0 ≤ e := by rcases he with h|h <;> omega
    have hsl : 5*sig ≤ 4*P+2*C+o+5*e-1 := by linarith only [hP,hQ,hj,hc,ha1,he0]
    have hh₁ : 0 ≤ 2*m-(o+2*g) := by linarith only [deep,hm]
    rw [max_eq_right hh₁] at hl
    dsimp only [sig,e] at hsl
    linarith only [hsl,hl,hk]
  · have hc : o/2 ≤ C := by clear * - hcp hp'; omega
    clear * - ho hp hc hm deep hk hl
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

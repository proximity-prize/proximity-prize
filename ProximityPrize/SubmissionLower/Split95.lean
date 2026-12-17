import ProximityPrize.SubmissionLower.Full95
import ProximityPrize.SubmissionLower.Jet91Basis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

theorem broad_plus {A : Shape} {P Q : Wide} (hp : Broad95 A P) (hq : Broad95 A Q) :
    Broad95 A (Plus P Q) := by
  simp only [Broad95,Wide.H,Plus,Shape.plus,Nat.mul_add,Nat.add_mul] at hp hq ⊢
  omega

theorem broad_scale {A : Shape} {W : Wide} (hw : Broad95 A W) (n : ℕ) :
    Broad95 A (Scale n W) := by
  induction n with
  | zero => simp [Broad95, Scale, Wide.H, Shape.scale,hw.1]
  | succ n ih =>
    have e : Scale (n+1) W = Plus (Scale n W) W := by
      cases W
      simp only [Plus,Scale,Shape.scale,Shape.plus,Nat.add_mul,Nat.one_mul]
    rw [e]
    exact broad_plus ih hw

private theorem both_limits95 (c d x y v z : ℕ) (hcd : c ≤ d) (hv : c+v*x ≤ d+v*y)
    (hz : z ≤ v) : c+z*x ≤ d+z*y := by
  rcases Nat.le_total x y with hxy|hyx
  · exact Nat.add_le_add hcd (Nat.mul_le_mul_left _ hxy)
  · have h := Nat.mul_le_mul_left (v-z) hyx
    rw [Nat.sub_mul, Nat.sub_mul] at h
    have hx := Nat.mul_le_mul_right x hz
    have hy := Nat.mul_le_mul_right y hz
    omega


theorem coords95 {A : Shape} {W : Wide} (hw:Broad95 A W) (m:Exponent) :
    m∈grid95 A W ↔ m 0 + m 1 + m 2 + m 3 + m 4 + 2*(m 4 - 6*W.u)*A.b ≤ 6*W.L.b ∧
      m 1 + 2*m 2 + 3*m 3 + 4*m 4 + 2*(m 4 - 6*W.u)*A.j ≤ 6*W.L.j ∧ m 4≤6*W.H:=by
  rw [grid95,coords,six95,scale_H]
  simp only [Scale,Free95,Shape.scale,Nat.mul_assoc,Wide.H]
  have h:=Nat.mul_le_mul_left (m 4 - 6*W.u) hw.1
  rw [Nat.mul_left_comm] at h
  rw [← Nat.mul_assoc 2 3]
  norm_num
  constructor <;> rintro ⟨hl,hr⟩ <;> omega

theorem broadwindow {A : Shape} {W : Wide} (hw : Broad95 A W) (h : ℕ)
    (hh : h ≤ 6*W.H) :
    ∃ B J : ℕ, B + h + 2*(h-6*W.u)*A.b = 6*W.L.b ∧
      2*J + 4*h + 2*(h-6*W.u)*A.j = 6*W.L.j ∧
      2*J ≤ B ∧ (3∣h → 3∣J) := by
  have hw' := broad_scale hw 6
  simp only [Broad95,Scale,Shape.scale,Wide.H,Nat.mul_assoc] at hw'
  rw [Wide.H] at hh
  have he : h-6*W.u ≤ 6*W.v := by omega
  have bt := Nat.mul_le_mul_right A.j he
  rw [Nat.mul_assoc] at bt
  have bj : 6*W.L.j+h+2*((h-6*W.u)*A.b) ≤ 6*W.L.b+4*h+2*((h-6*W.u)*A.j) := by
    by_cases hz : h ≤ 6*W.u
    · rw [Nat.sub_eq_zero_of_le hz]; simp only [Nat.mul_zero, Nat.zero_mul]; omega
    · have h0 := both_limits95 (6*W.L.j+6*W.u) (6*W.L.b+24*W.u)
          (1+2*A.b) (4+2*A.j) (6*W.v) (h-6*W.u) (by omega) (by
            simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (6*W.v) 2,
              Nat.mul_comm (6*W.v) 4]
            simp only [Nat.mul_assoc]
            omega) he
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h-6*W.u) 2,
        Nat.mul_comm (h-6*W.u) 4] at h0
      omega
  simp only [Nat.mul_assoc]
  refine ⟨6*W.L.b - h - 2*((h-6*W.u)*A.b), 3*W.L.j - 2*h - (h-6*W.u)*A.j,
    by omega,by omega,by omega,?_⟩
  intro hd
  have hh' : 3 ∣ h-6*W.u:=by omega
  have := dvd_mul_of_dvd_left hh' A.j
  omega

private theorem splitHigh95 (m : Exponent) (B J D K h h' : ℕ)
    (hj : 2*J ≤ B) (ht : 3 ∣ J) (hk : 2*K ≤ D)
    (mh : h+h' = m 4) (mj : m 1+2*m 2+3*m 3 ≤ 2*J+2*K)
    (mb : m 0+m 1+m 2+m 3 ≤ B+D) :
    ∃ a b : Exponent, a+b=m ∧ a 4=h ∧ b 4=h' ∧
       a 1+2*a 2+3*a 3 ≤ 2*J ∧ b 1+2*b 2+3*b 3 ≤ 2*K ∧
       a 0+a 1+a 2+a 3 ≤ B ∧ b 0+b 1+b 2+b 3 ≤ D := by
  let T:=J/3
  have he:3*T=J:=by dsimp [T];omega
  let t := min (m 3) (2 * T)
  let t' := m 3 - t
  have ht0 : t+t'=m 3 ∧ t≤2*T ∧ t'≤2*K/3 := by dsimp [t,t']; omega
  let j := 2*J-3*t
  let j' := 2*K-3*t'
  have hj0 : j+3*t=2*J ∧ j'+3*t'=2*K := by dsimp [j,j']; omega
  have hhalf : (j + j') / 2 = j / 2 + j' / 2 := by
    by_cases h₀ : m 3 ≤ 2*T
    · have h'₀ : t' = 0 := by dsimp [t,t']; omega
      omega
    · have h₁ : t = 2*T := min_eq_right (by omega)
      omega
  let y := min (m 2) (j / 2)
  let y' := m 2 - y
  have hy : y + y' = m 2 ∧ 2 * y ≤ j ∧ 2 * y' ≤ j' := by dsimp [y,y']; omega
  let x := min (m 1) (j - 2 * y)
  let x' := m 1 - x
  have hx : x+x'=m 1 ∧ x+2*y≤j ∧ x'+2*y'≤j' := by dsimp [x,x']; omega
  let u := min (m 0) (B - (x+y+t))
  let u' := m 0 - u
  have hu0 : u+u'=m 0 ∧ u+x+y+t≤B ∧ u'+x'+y'+t'≤D := by dsimp [u,u']; omega
  let v : Exponent := Finsupp.equivFunOnFinite.symm ![u, x, y, t, h]
  let v' : Exponent := Finsupp.equivFunOnFinite.symm ![u', x', y', t', h']
  refine ⟨v,v',?_,rfl,rfl,?_,?_,hu0.2.1,hu0.2.2⟩
  · ext i
    fin_cases i
    · exact hu0.1
    · exact hx.1
    · exact hy.1
    · exact ht0.1
    · exact mh
  · change x+2*y+3*t≤2*J; omega
  · change x'+2*y'+3*t'≤2*K; omega


private theorem split_height95 (m p q v w : ℕ) (hm : m ≤ 6*(p+v)+6*(q+w)) :
    ∃ h k, h+k=m ∧ h ≤ 6*(p+v) ∧ k ≤ 6*(q+w) ∧
      2*(m-6*(p+q)) = 2*(h-6*p)+2*(k-6*q) ∧ (3∣h ∨ 3∣k) := by
  let h := min m (6*p) + min (m-6*(p+q)) (6*v)
  refine ⟨h,m-h,?_⟩
  dsimp [h]
  omega

theorem split95 {A : Shape} {P Q : Wide} (hp : Broad95 A P) (hq : Broad95 A Q)
    (m : Exponent) (hm : m ∈ grid95 A (Plus P Q)) :
    ∃ x ∈ grid95 A P, ∃ y ∈ grid95 A Q, x+y=m ∧
      2*(m 4 - 6*(P.u+Q.u)) = 2*(x 4 - 6*P.u) + 2*(y 4 - 6*Q.u) := by
  rw [coords95 (broad_plus hp hq), plus_H] at hm
  obtain ⟨h,k,hs,hh,hk,hw,ha⟩ := split_height95 (m 4) P.u Q.u P.v Q.v (by
    simpa only [Wide.H,Nat.mul_add] using hm.2.2)
  obtain ⟨B,J,wb,wj,hj,hJ⟩ := broadwindow hp h hh
  obtain ⟨D,K,wb',wj',hk',hK⟩ := broadwindow hq k hk
  simp only [Plus, Shape.plus,hw,Nat.add_mul] at hm
  rcases ha with dh|dk
  · obtain ⟨x,y,hxy,hx,hy,hxj,hyj,hxb,hyb⟩ :=
      splitHigh95 m B J D K h k hj (hJ dh) hk' hs (by omega) (by omega)
    refine ⟨x,?_,y,?_,hxy,by rw [hx,hy,hw]⟩
    · rw [coords95 hp,hx]; exact ⟨by omega,by omega,hh⟩
    · rw [coords95 hq,hy]; exact ⟨by omega,by omega,hk⟩
  · obtain ⟨y,x,hxy,hy,hx,hyj,hxj,hyb,hxb⟩ :=
      splitHigh95 m D K B J k h hk' (hK dk) hj (by omega) (by omega) (by omega)
    refine ⟨x,?_,y,?_,by rw [add_comm,hxy],by rw [hx,hy,hw]⟩
    · rw [coords95 hp,hx]; exact ⟨by omega,by omega,hh⟩
    · rw [coords95 hq,hy]; exact ⟨by omega,by omega,hk⟩

end Jet91

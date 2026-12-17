import ProximityPrize.SubmissionLower.Jet91Lattice

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

theorem valid_plus {A : Shape} {P Q : Wide} (hp : Valid A P) (hq : Valid A Q) :
    Valid A (Plus P Q) := by
  simp only [Valid,Wide.H,Plus,Shape.plus,Nat.mul_add,Nat.add_mul] at hp hq ⊢
  omega

theorem valid_scale {A : Shape} {W : Wide} (hw : Valid A W) (n : ℕ) :
    Valid A (Scale n W) := by
  induction n with
  | zero => simp [Valid, Scale, Wide.H, Shape.scale]
  | succ n ih =>
    have e : Scale (n+1) W = Plus (Scale n W) W := by
      cases W
      simp only [Plus,Scale,Shape.scale,Shape.plus,Nat.add_mul,Nat.one_mul]
    rw [e]
    exact valid_plus ih hw

private theorem lin_interp (c d x y v z : ℕ) (hcd : c ≤ d) (hv : c+v*x ≤ d+v*y)
    (hz : z ≤ v) : c+z*x ≤ d+z*y := by
  rcases Nat.le_total x y with hxy|hyx
  · exact Nat.add_le_add hcd (Nat.mul_le_mul_left _ hxy)
  · have h := Nat.mul_le_mul_left (v-z) hyx
    rw [Nat.sub_mul, Nat.sub_mul] at h
    have hx := Nat.mul_le_mul_right x hz
    have hy := Nat.mul_le_mul_right y hz
    omega

private theorem window {A : Shape} {W : Wide} (hw : Valid A W) (h : ℕ)
    (hh : h ≤ 2*W.H) :
    ∃ B J T : ℕ, B + h + 2*(h-2*W.u)*A.b = 2*W.L.b ∧
      2*J + 4*h + 2*(h-2*W.u)*A.j = 2*W.L.j ∧
      2*T + 2*h + 2*(h-2*W.u)*A.t = 2*W.L.t ∧
      2*J ≤ B ∧ 3*T ≤ J := by
  have hw' := valid_scale hw 2
  simp only [Valid,Scale,Shape.scale,Wide.H,Nat.mul_assoc] at hw'
  rw [Wide.H] at hh
  have he : h-2*W.u ≤ 2*W.v := by omega
  have bt := Nat.mul_le_mul_right A.t he
  rw [Nat.mul_assoc] at bt
  have bj : 2*W.L.j+h+2*((h-2*W.u)*A.b) ≤ 2*W.L.b+4*h+2*((h-2*W.u)*A.j) := by
    by_cases hz : h ≤ 2*W.u
    · rw [Nat.sub_eq_zero_of_le hz]; simp only [Nat.mul_zero, Nat.zero_mul]; omega
    · have h0 := lin_interp (2*W.L.j+2*W.u) (2*W.L.b+8*W.u)
          (1+2*A.b) (4+2*A.j) (2*W.v) (h-2*W.u) (by omega) (by
            simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2*W.v) 2,
              Nat.mul_comm (2*W.v) 4]
            simp only [Nat.mul_assoc]
            omega) he
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (h-2*W.u) 2,
        Nat.mul_comm (h-2*W.u) 4] at h0
      omega
  have jt : 6*W.L.t+4*h+2*((h-2*W.u)*A.j) ≤ 2*W.L.j+6*h+6*((h-2*W.u)*A.t) := by
    by_cases hz : h ≤ 2*W.u
    · rw [Nat.sub_eq_zero_of_le hz]; simp only [Nat.mul_zero,Nat.zero_mul]; omega
    · have h0 := lin_interp (6*W.L.t+8*W.u) (2*W.L.j+12*W.u)
          (4+2*A.j) (6+6*A.t) (2*W.v) (h-2*W.u) (by omega) (by
            simp only [Nat.mul_add,Nat.mul_left_comm (2*W.v) 2,Nat.mul_left_comm (2*W.v) 6,
              Nat.mul_comm (2*W.v) 4,Nat.mul_comm (2*W.v) 6]
            simp only [Nat.mul_assoc]
            omega) he
      simp only [Nat.mul_add,Nat.mul_left_comm (h-2*W.u) 2,Nat.mul_left_comm (h-2*W.u) 6,
        Nat.mul_comm (h-2*W.u) 4,Nat.mul_comm (h-2*W.u) 6] at h0
      omega
  simp only [Nat.mul_assoc]
  refine ⟨2*W.L.b - h - 2*((h-2*W.u)*A.b), W.L.j - 2*h - (h-2*W.u)*A.j,
    W.L.t - h - (h-2*W.u)*A.t, ?_⟩
  omega

private theorem greedy (m : Exponent) (B J T D K U h h' : ℕ)
    (hj : 2*J ≤ B) (ht : 3*T ≤ J) (hk : 2*K ≤ D) (hu : 3*U ≤ K)
    (mh : h+h' = m 4) (mt : m 3 ≤ 2*T+2*U) (mj : m 1+2*m 2+3*m 3 ≤ 2*J+2*K)
    (mb : m 0+m 1+m 2+m 3 ≤ B+D) :
    ∃ a b : Exponent, a+b=m ∧ a 4=h ∧ b 4=h' ∧ a 3≤2*T ∧ b 3≤2*U ∧
       a 1+2*a 2+3*a 3 ≤ 2*J ∧ b 1+2*b 2+3*b 3 ≤ 2*K ∧
       a 0+a 1+a 2+a 3 ≤ B ∧ b 0+b 1+b 2+b 3 ≤ D := by
  let t := min (m 3) (2 * T)
  let t' := m 3 - t
  have ht0 : t+t'=m 3 ∧ t≤2*T ∧ t'≤2*U := by dsimp [t,t']; omega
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
  refine ⟨v,v',?_,rfl,rfl,ht0.2.1,ht0.2.2,?_,?_,hu0.2.1,hu0.2.2⟩
  · ext i
    fin_cases i
    · exact hu0.1
    · exact hx.1
    · exact hy.1
    · exact ht0.1
    · exact mh
  · change x+2*y+3*t≤2*J; omega
  · change x'+2*y'+3*t'≤2*K; omega

private theorem split_height (m p q v w : ℕ) (hm : m ≤ 2*(p+v)+2*(q+w)) :
    ∃ h k, h+k=m ∧ h ≤ 2*(p+v) ∧ k ≤ 2*(q+w) ∧
      2*(m-2*(p+q)) = 2*(h-2*p)+2*(k-2*q) := by
  let h := min m (2*p) + min (m-2*(p+q)) (2*v)
  refine ⟨h,m-h,?_⟩
  dsimp [h]
  omega

theorem split_lattice {A : Shape} {P Q : Wide} (hp : Valid A P) (hq : Valid A Q)
    (m : Exponent) (hm : m ∈ latticePoints A (Plus P Q)) :
    ∃ x ∈ latticePoints A P, ∃ y ∈ latticePoints A Q, x+y=m ∧
      2*(m 4 - 2*(P.u+Q.u)) = 2*(x 4 - 2*P.u) + 2*(y 4 - 2*Q.u) := by
  rw [coords, plus_H] at hm
  obtain ⟨h,k,hs,hh,hk,hw⟩ := split_height (m 4) P.u Q.u P.v Q.v (by
    simpa only [Wide.H,Nat.mul_add] using hm.2.2.2)
  obtain ⟨B,J,T,wb,wj,wt,hj,ht⟩ := window hp h hh
  obtain ⟨D,K,U,wb',wj',wt',hk',hu⟩ := window hq k hk
  simp only [Plus, Shape.plus,hw,Nat.add_mul] at hm
  obtain ⟨x,y,hxy,hx,hy,hxt,hyt,hxj,hyj,hxb,hyb⟩ :=
    greedy m B J T D K U h k hj ht hk' hu hs (by omega) (by omega) (by omega)
  refine ⟨x,?_,y,?_,hxy,by rw [hx,hy,hw]⟩
  · rw [coords,hx]; exact ⟨by omega,by omega,by omega,hh⟩
  · rw [coords,hy]; exact ⟨by omega,by omega,by omega,hk⟩

end Jet91

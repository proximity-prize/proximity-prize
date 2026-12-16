import ProximityPrize.SubmissionBinaryLower.PDCShift47
import ProximityPrize.SubmissionBinaryLower.GroupOfJVPAdapter45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def PayC47 (n o r a b c q : ℤ) : Prop :=
  let t0:=n+(0-n)%8
  let t1:=n+(1-n)%8
  let t2:=n+(2-n)%8
  let t3:=n+(3-n)%8
  let t4:=n+(4-n)%8
  let t5:=n+(5-n)%8
  let t6:=n+(6-n)%8
  let t7:=n+(7-n)%8
  o≤ t1 ∧ o≤ t3 ∧ o≤ t5 ∧ o≤ t7 ∧ o≤1 ∧
  r≤ t0 ∧ r≤ t2 ∧ r≤ t4 ∧ r≤ t6 ∧
  a≤2*o+t4 ∧ a≤2*r+t6 ∧ b≤2*o+t3 ∧ b≤2*r+t5 ∧ b≤2*r+1 ∧
  c≤2*o+t2 ∧ c≤2*r+t4 ∧
  q≤ t6+t0+3*a ∧ q≤2*t7+3*a ∧ q≤ t6+t3+3*b ∧ q≤ t7+t2+3*b ∧
  q≤ t1+t3+3*c ∧ q≤2*t2+3*c

theorem lowerTerm47 (p : Place F) (L x0 x1 x2 x3 x4 x5 x6 x7 u : F) (z : Gpoly x0 x1 x2 x3 x6 x7=0)
    (zt : oddG47 x0 x1 x2 x3 x6 x7=0)
    {n o r a b c q h : ℤ} (pay : PayC47 n o r a b c q)
    (l0 : p.lb L h) (pu : p.lb u 1)
    (h0 : p.lb x0 (n+(0-n)%8))
    (h1 : p.lb x1 (n+(1-n)%8))
    (h2 : p.lb x2 (n+(2-n)%8))
    (h3 : p.lb x3 (n+(3-n)%8))
    (h4 : p.lb x4 (n+(4-n)%8))
    (h5 : p.lb x5 (n+(5-n)%8))
    (h6 : p.lb x6 (n+(6-n)%8))
    (h7 : p.lb x7 (n+(7-n)%8)) :
    p.lb (L*((VP45 x0 x1 x2 x3 x4 x5 x6 x7 u)^3/((x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2)^2)) (h+q) := by
  obtain ⟨_,_,hk,hl,hr⟩ := components47 x0 x1 x2 x3 x6 x7 z zt
  have shift := shiftVP47 x0 x1 x2 x3 x4 x5 x6 x7 u z zt
  dsimp only at shift
  have X : (x2+x3+x6+x7)*x3+(x3+x7)*(x2+x3)=x6*x3+x7*x2 := by
    linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3^2+x3*x7)
  have Y : (x1+x3)*x3+(x2+x3)^2=x1*x3+x2^2 := by
    linear_combination CharTwo.two_eq_zero (R:=F)*(x3^2+x2*x3)
  rw [X] at hl
  rw [Y] at hr
  obtain ⟨o1,o3,o5,o7,ou,r0,r2,r4,r6,a1,a2,b1,b2,b3,c1,c2,q1,q2,q3,q4,q5,q6⟩ := pay
  have P := (((((h1.weaken o1).add (h3.weaken o3)).add (h5.weaken o5)).add
    (h7.weaken o7)).add (pu.weaken ou)).power 2 (by decide)
  have R := ((((h0.weaken r0).add (h2.weaken r2)).add (h4.weaken r4)).add
    (h6.weaken r6)).power 2 (by decide)
  have A := ((P.mul h4).weaken a1).add ((R.mul h6).weaken a2)
  have B := ((P.mul h3).weaken b1).add ((R.mul ((h5.weaken
      (m:=b-2*r) (by omega)).add (pu.weaken (by omega)))).weaken (by omega : b≤_))
  have C := ((P.mul h2).weaken c1).add ((R.mul h4).weaken c2)
  rw [shift]
  refine triple47 p _ _ _ _ _ _ _ _ _ _ _ _ hk hl hr ?_ ?_ ?_
  · have m := ((h6.mul h0).weaken (m:=q-3*a) (by omega)).add
      ((h7.power 2 (by decide)).weaken (by omega))
    exact l0.mul ((m.mul (A.power 3 (by decide))).weaken (by omega))
  · have m := ((h6.mul h3).weaken (m:=q-3*b) (by omega)).add
      ((h7.mul h2).weaken (by omega))
    exact l0.mul ((m.mul (B.power 3 (by decide))).weaken (by omega))
  · have m := ((h1.mul h3).weaken (m:=q-3*c) (by omega)).add
      ((h2.power 2 (by decide)).weaken (by omega))
    exact l0.mul ((m.mul (C.power 3 (by decide))).weaken (by omega))

def SimpleC47 (b ν T : ℤ) : Prop :=
  (-15+11*min 0 b ≤ T) ∧ (b=0 → -10≤ T) ∧ (b=1 → -3≤ T) ∧ (b=2 → 0≤ T) ∧
  (b=3 → -13≤ T) ∧ (b=4 → -2≤ T) ∧ (b=5 → -3≤ T) ∧ (b=6 → -12≤ T) ∧ (b=7 → -9≤ T) ∧
  (b=0 → (1≤ν → -10 ≤ T) ∧ (2≤ν → -2 ≤ T) ∧ (3≤ν → 6 ≤ T) ∧ (4≤ν → 30 ≤ T))

theorem simpleC47 (s : Coeff F) (u A : F) (p : Place F) (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u ≠ 0)
    (an : A≠0) (ao : p.ord A=0) (nn : jetC47 s u A ≠ 0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0) {f : F}
    (fn : f≠0) (fp : f+1≠0) (hf : g s u=u/f) :
    SimpleC47 (p.ord f) (p.ord (f+1)) (p.ord (jetC47 s u A)) := by
  have gp : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  obtain ⟨z,zt⟩ := zeroG47 s u hu ns zero
  have pay {n o r a b c q : ℤ} (lb : p.lb (g s u+u) n) (price : PayC47 n o r a b c q) :
      -15-11*p.ord (g s u)+q ≤ p.ord (jetC47 s u A) := by
    rw [← shift_g] at lb
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := lowerCoordP45 p (plusOne s) u hu us lb
    simp only [plusOne] at h0 h1 h2 h3 h4 h5 h6 h7
    have sc : p.lb (scale47 s u A) (-15-11*p.ord (g s u)) := by
      right
      unfold scale47
      rw [p.div (pow_ne_zero 24 an) (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)),
        p.mul (pow_ne_zero 15 hu) (pow_ne_zero 11 hg),p.pow an,p.pow hu,p.pow hg,us,ao]
      omega
    exact (lowerTerm47 p (scale47 s u A) _ _ _ _ _ _ _ _ _ z zt price sc
      (Or.inr us.ge) h0 h1 h2 h3 h4 h5 h6 h7).resolve_left nn
  have near {n : ℤ} (b : p.ord f=0) (v : n≤1+p.ord (f+1)) : p.lb (g s u+u) n := by
    right
    rw [show g s u +u=u*(f+1)/f by rw [hf]; field_simp; ring,
      p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun b => ⟨?_,?_,?_,?_⟩⟩
  · let d := min (p.ord (g s u)) 1
    have ld : d≤ p.ord (g s u) := min_le_left _ _
    have od : d≤1 := min_le_right _ _
    have pr : PayC47 d d d (3*d) (3*d) (3*d) (11*d) := by
      unfold PayC47
      exact ⟨by omega,by omega,by omega,by omega,od,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega⟩
    have h := pay (Place.lb.add (Or.inr ld) (Or.inr (by omega))) pr
    unfold d at h
    omega
  · intro hb
    have pr : PayC47 (1) (1) (2) (6) (5) (4) (16) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (0) (1) (0) (6) (1) (4) (12) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-1) (-1) (0) (2) (1) (0) (4) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-2) (-1) (-2) (-6) (-3) (0) (-20) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-3) (-3) (-2) (-6) (-7) (-4) (-20) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-4) (-3) (-4) (-10) (-11) (-12) (-32) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-5) (-5) (-4) (-14) (-15) (-12) (-52) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (-6) (-5) (-6) (-14) (-15) (-16) (-60) := by unfold PayC47; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : PayC47 (2) (1) (2) (6) (5) (4) (16) := by unfold PayC47; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : PayC47 (3) (1) (4) (6) (5) (12) (24) := by unfold PayC47; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : PayC47 (4) (1) (4) (6) (9) (12) (32) := by unfold PayC47; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : PayC47 (5) (1) (6) (14) (13) (12) (56) := by unfold PayC47; decide
    have h := pay (near b (by omega)) pr
    omega

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial

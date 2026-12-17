import ProximityPrize.SubmissionBinaryLower.JointBase51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace Nev51
variable {K : Type} [Field K]

/-- A divisor of a power with no prime cube dividing it divides the square. -/
theorem square_of_power {W R : K[X]} {n : ℕ} (wn : W ≠ 0)
    (power : W ∣ R^n) (free : ∀ d : K[X], Prime d → ¬ d^3 ∣ W) : W ∣ R^2 := by
  classical
  let c := EuclideanDomain.gcd W (R^2)
  obtain ⟨a,ha⟩ : c ∣ W := EuclideanDomain.gcd_dvd_left ..
  obtain ⟨b,hb⟩ : c ∣ R^2 := EuclideanDomain.gcd_dvd_right ..
  have nc : c ≠ 0 := left_ne_zero_of_mul (ha ▸ wn : c*a ≠ 0)
  have na : a ≠ 0 := right_ne_zero_of_mul (ha ▸ wn : c*a ≠ 0)
  have cop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA W (R^2), EuclideanDomain.gcdB W (R^2), ?_⟩
    apply mul_left_cancel₀ nc
    rw [mul_add,mul_left_comm c _ a,← ha,mul_left_comm c _ b,← hb,mul_one]
    simpa only [mul_comm] using (EuclideanDomain.gcd_eq_gcd_ab W (R^2)).symm
  by_cases au : IsUnit a
  · rw [ha,hb]
    exact mul_dvd_mul_left _ au.dvd
  obtain ⟨d,pi,da⟩ := WfDvdMonoid.exists_irreducible_factor au na
  have pr := pi.prime
  have dr := pr.dvd_of_dvd_pow (da.trans ((show a ∣ W from ha ▸ dvd_mul_left _ _).trans power))
  have db : IsCoprime d b := cop.of_isCoprime_of_dvd_left da
  have dc : d^2 ∣ c := db.pow_left.dvd_of_dvd_mul_right (hb ▸ pow_dvd_pow_of_dvd dr 2)
  exfalso
  apply (free d pr)
  rw [ha,pow_succ]
  exact mul_dvd_mul dc da

variable [CharP K 2]

theorem dsq (a : K[X]) : derivative (a^2) = 0 := by
  rw [derivative_pow, Nat.cast_ofNat, CharTwo.two_eq_zero (R:=K), map_zero, zero_mul, zero_mul]

theorem deriv_dvd {d a : K[X]} (h : d^2 ∣ a) : d^2 ∣ derivative a := by
  obtain ⟨t,rfl⟩ := h
  rw [derivative_mul,dsq,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem square_down {d a : K[X]} (pr : Prime d) (h : d^3 ∣ a^2) : d^2 ∣ a := by
  have da := pr.dvd_of_dvd_pow ((dvd_pow_self d (by decide : 3 ≠ 0)).trans h)
  obtain ⟨b,rfl⟩ := da
  rw [show d^3=d^2*d by ring,mul_pow] at h
  have db := pr.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero 2 pr.ne_zero)).mp h)
  rw [sq]
  exact mul_dvd_mul_left _ db

/-- Two ordinary differentiations separated by a square extraction detect
all three coefficients, without extending the field to split the roots. -/
theorem cube_coeff {l d : K[X]} (dl : IsUnit (derivative l)) (pr : Prime d)
    (a b c : K[X]) (h : d^3 ∣ a^4 + b^4*l + c^4*l^2) : d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  have dh := deriv_dvd ((pow_dvd_pow d (by decide : 2 ≤ 3)).trans h)
  have df (v : K[X]) : derivative (v^4) = 0 := by rw [show v^4=(v^2)^2 by ring,dsq]
  simp only [derivative_add,derivative_mul,df,dsq,zero_mul,mul_zero,zero_add,add_zero] at dh
  have db := pr.dvd_of_dvd_pow ((dvd_pow_self d (by decide : 2 ≠ 0)).trans (dl.dvd_mul_right.mp dh))
  have hs : d^3 ∣ (a^2+c^2*l)^2 := by
    have bv : d^3 ∣ b^4*l := dvd_mul_of_dvd_left
      ((pow_dvd_pow d (by decide : 3 ≤ 4)).trans (pow_dvd_pow_of_dvd db 4)) _
    rw [add_pow_char _ _ 2,mul_pow]
    convert dvd_sub h bv using 1
    ring
  have ht := deriv_dvd (square_down pr hs)
  simp only [derivative_add,derivative_mul,dsq,zero_mul,zero_add] at ht
  have dc := pr.dvd_of_dvd_pow ((dvd_pow_self d (by decide : 2 ≠ 0)).trans (dl.dvd_mul_right.mp ht))
  have ha : d ∣ a^2 := by
    have x := (dvd_pow_self d (by decide : 2 ≠ 0)).trans (square_down pr hs)
    simpa only [add_sub_cancel_right] using dvd_sub x (dvd_mul_of_dvd_left (dvd_pow dc (by decide : 2 ≠ 0)) l)
  exact ⟨pr.dvd_of_dvd_pow ha,db,dc⟩


section
variable {K : Type} [Field K]
abbrev Row (K : Type) [Field K] := Fin 3 → K[X]
def ev (F : Row K) (p e : K[X]) := F 0*e^2 + F 1*p*e + F 2*p^2
def minor (F G : Row K) (i j : Fin 3) := F i*G j - F j*G i
def res (F G : Row K) :=
  (minor F G 0 2)^2 - minor F G 0 1*minor F G 1 2

/-- Two homogeneous Bezout identities with the same denominator. -/
theorem bez (F G : Row K) (p e : K[X]) :
    res F G * e^3 =
      (minor F G 0 2*e-minor F G 1 2*p)*(G 2*ev F p e-F 2*ev G p e) -
      minor F G 1 2*e*(G 1*ev F p e-F 1*ev G p e) ∧
    res F G * p^3 =
      (minor F G 0 2*p-minor F G 0 1*e)*(F 0*ev G p e-G 0*ev F p e) +
      minor F G 0 1*p*(G 1*ev F p e-F 1*ev G p e) := by
  unfold res minor ev
  constructor <;> ring

theorem common {F G : Row K} {p e W : K[X]} (cp : IsCoprime p e)
    (f : W ∣ ev F p e) (g : W ∣ ev G p e) : W ∣ res F G := by
  obtain ⟨a,b,h⟩ : IsCoprime (p^3) (e^3) := cp.pow_left.pow_right
  have k (i : Fin 3) := dvd_sub (dvd_mul_of_dvd_right f (G i)) (dvd_mul_of_dvd_right g (F i))
  have he : W ∣ res F G * e^3 := by
    rw [(bez F G p e).1]
    exact dvd_sub (dvd_mul_of_dvd_right (k 2) _) (dvd_mul_of_dvd_right (k 1) _)
  have hp : W ∣ res F G * p^3 := by
    rw [(bez F G p e).2]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_of_dvd_right f _)) _)
      (dvd_mul_of_dvd_right (k 1) _)
  rw [← mul_one (res F G),← h,mul_add,mul_left_comm (res F G) a,mul_left_comm (res F G) b]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right he _)

def cap (F : Row K) (m : ℕ) := ∀ i, (F i).natDegree ≤ m

theorem minor_le {F G : Row K} {m n : ℕ} (f : cap F m) (g : cap G n) (i j : Fin 3) :
    (minor F G i j).natDegree ≤ m+n :=
  natDegree_sub_le _ _ |>.trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (f i) (g j)))
    (natDegree_mul_le.trans (Nat.add_le_add (f j) (g i))))

theorem res_le {F G : Row K} {m n : ℕ} (f : cap F m) (g : cap G n) :
    (res F G).natDegree ≤ 2*(m+n) := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (minor_le f g _ _)
  · rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (minor_le f g _ _) (minor_le f g _ _))

theorem height {F G : Row K} {p e h : K[X]} {w : ℕ}
    (f : cap F w) (g : cap G w) (cp : IsCoprime p e)
    (rel : ev F p e = h * ev G p e) (gn : ev G p e ≠ 0) (rn : res F G ≠ 0) :
    2*max p.natDegree e.natDegree ≤ h.natDegree + 3*w := by
  let q := max p.natDegree e.natDegree
  have pay := natDegree_le_of_dvd (common cp (show ev G p e ∣ ev F p e by rw [rel];exact dvd_mul_left _ _) dvd_rfl) rn
  have ub (i : Fin 3) : (G i*ev F p e-F i*ev G p e).natDegree ≤
      w+(h.natDegree+(res F G).natDegree) := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [rel]
      exact natDegree_mul_le.trans (Nat.add_le_add (g i) (natDegree_mul_le.trans (Nat.add_le_add_left pay _)))
    · exact natDegree_mul_le.trans (Nat.add_le_add (f i) (pay.trans (Nat.le_add_left _ _)))
  have left (i j : Fin 3) (x : K[X]) (b : x.natDegree ≤ q) :
      (minor F G i j*x).natDegree ≤ w+w+q :=
    natDegree_mul_le.trans (Nat.add_le_add (minor_le f g i j) b)
  have ep : e.natDegree ≤ q := le_max_right _ _
  have pp : p.natDegree ≤ q := le_max_left _ _
  let B := w+w+q+(w+(h.natDegree+(res F G).natDegree))
  have be : (res F G*e^3).natDegree ≤ B := by
    rw [(bez F G p e).1]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_sub_le _ _).trans (max_le (left _ _ _ ep) (left _ _ _ pp))) (ub 2)))
      (natDegree_mul_le.trans (Nat.add_le_add (left _ _ _ ep) (ub 1))))
  have bp : (res F G*p^3).natDegree ≤ B := by
    rw [(bez F G p e).2]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_sub_le _ _).trans (max_le (left _ _ _ pp) (left _ _ _ ep)))
        (by rw [← neg_sub,natDegree_neg];exact ub 0)))
      (natDegree_mul_le.trans (Nat.add_le_add (left _ _ _ pp) (ub 1))))
  dsimp [B,q] at be bp
  rcases le_total p.natDegree e.natDegree with a|a
  · by_cases z : e = 0
    · rw [z,natDegree_zero] at a ⊢; omega
    rw [natDegree_mul rn (pow_ne_zero _ z),natDegree_pow] at be
    omega
  · by_cases z : p = 0
    · rw [z,natDegree_zero] at a ⊢; omega
    rw [natDegree_mul rn (pow_ne_zero _ z),natDegree_pow] at bp
    omega

variable [CharP K 2]
def fr (j : ℕ) (F : Row K) : Row K := fun i => (F i)^(2^(j+2))
def hat (j : ℕ) (F : Row K) (l : K[X]) := ev (fr j F) l 1

theorem res_fr (j : ℕ) (F G : Row K) :
    res (fr j F) (fr j G) = (res F G)^(2^(j+2)) := by
  have h (i k : Fin 3) : minor (fr j F) (fr j G) i k = (minor F G i k)^(2^(j+2)) := by
    simp only [minor,fr,sub_pow_char_pow,mul_pow]
  unfold res
  rw [h,h,h,sub_pow_char_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (2^(j+2)) 2]

theorem hat_cube {l d : K[X]} (dl : IsUnit (derivative l)) (pr : Prime d)
    (j : ℕ) (F : Row K) (h : d^3 ∣ hat j F l) : ∀ i, d ∣ F i := by
  simp only [hat,ev,fr,one_pow,mul_one,pow_add,pow_mul] at h
  obtain ⟨u,v,w⟩ := cube_coeff dl pr (F 0^(2^j)) (F 1^(2^j)) (F 2^(2^j)) h
  intro i
  fin_cases i
  · exact pr.dvd_of_dvd_pow u
  · exact pr.dvd_of_dvd_pow v
  · exact pr.dvd_of_dvd_pow w

def primitive (F G : Row K) :=
  ∀ d : K[X], Prime d → (∀ i, d ∣ F i) → (∀ i, d ∣ G i) → False

theorem hat_bound {l W : K[X]} {F G : Row K} {m n : ℕ} {j : ℕ}
    (dl : IsUnit (derivative l)) (wn : W ≠ 0) (rn : res F G ≠ 0)
    (prim : primitive F G) (f : cap F m) (g : cap G n)
    (a : W ∣ hat j F l) (b : W ∣ hat j G l) :
    W.natDegree ≤ 4*(m+n) := by
  have dvd : W ∣ res (fr j F) (fr j G) :=
    common (show IsCoprime l 1 from ⟨0,1,by simp⟩) a b
  rw [res_fr] at dvd
  have sq := square_of_power wn dvd (fun d pr h =>
    prim d pr (hat_cube dl pr j F (h.trans a)) (hat_cube dl pr j G (h.trans b)))
  have z := natDegree_le_of_dvd sq (pow_ne_zero 2 rn)
  rw [natDegree_pow] at z
  have := res_le f g
  omega

theorem hat_fac {l e p h : K[X]} {F G : Row K} {j : ℕ}
    (en : e ≠ 0) (cp : IsCoprime p e) (gn : hat j G l ≠ 0)
    (eq : e*hat j F l+(h*e+p)*hat j G l = 0) :
    ∃ W : K[X], W ≠ 0 ∧ hat j G l = e*W ∧ hat j F l = (h*e+p)*W := by
  have a : e*hat j F l = (h*e+p)*hat j G l := by
    rw [← CharTwo.neg_eq ((h*e+p)*hat j G l)]
    exact eq_neg_of_add_eq_zero_left eq
  have d : e ∣ p*hat j G l := by
    rw [add_mul] at a
    exact ⟨hat j F l - h*hat j G l, by linear_combination -a⟩
  obtain ⟨W,w⟩ := cp.symm.dvd_of_dvd_mul_left d
  refine ⟨W,right_ne_zero_of_mul (w ▸ gn : e*W ≠ 0),w,?_⟩
  apply mul_left_cancel₀ en
  rw [a,w,mul_left_comm]


theorem deriv_le {a l h : K[X]} (dl : IsUnit (derivative l)) (dh : derivative h = a*derivative l) :
    a.natDegree ≤ h.natDegree := by
  by_cases z : a = 0
  · simp [z]
  have b := (natDegree_derivative_le h).trans (Nat.sub_le _ _)
  rwa [dh,natDegree_mul z dl.ne_zero,natDegree_eq_zero_of_isUnit dl,add_zero] at b

theorem hat_degrees {l : K[X]} (dl : IsUnit (derivative l)) (j : ℕ) (F : Row K) :
    let P := 2^(j+2)
    let h := (hat j F l).natDegree
    let t := max h (P*(F 1).natDegree+l.natDegree)
    P*(F 1).natDegree ≤ h ∧ P*(F 2).natDegree ≤ t ∧
    P*(F 0).natDegree ≤ max t (P*(F 2).natDegree+2*l.natDegree) := by
  intro P h t
  let m := 2^(j+1)
  have pm : P = m*2 := pow_succ _ _
  have d (v : K[X]) : derivative (v^P) = 0 := by rw [pm,pow_mul,dsq]
  have d' (v : K[X]) : derivative (v^m) = 0 := by
    unfold m
    rw [pow_succ,pow_mul,dsq]
  have he : hat j F l = (F 0)^P+(F 1)^P*l+(F 2)^P*l^2 := by
    simp only [hat,ev,fr,one_pow,mul_one,P]
  have db : P*(F 1).natDegree ≤ h := by
    rw [← natDegree_pow]
    apply deriv_le dl
    rw [he]
    simp only [derivative_add,derivative_mul,d,dsq,zero_mul,mul_zero,zero_add,add_zero]
  let H := (F 0)^m+(F 2)^m*l
  have split : H^2 = hat j F l-(F 1)^P*l := by
    unfold H
    rw [add_pow_char _ _ 2,mul_pow,he,pm,pow_mul,pow_mul,pow_mul]
    ring
  have hs : (H^2).natDegree ≤ t := by
    rw [split]
    apply (natDegree_sub_le _ _).trans
    apply max_le_max le_rfl
    exact natDegree_mul_le.trans (by rw [natDegree_pow])
  have dc : m*(F 2).natDegree ≤ H.natDegree := by
    rw [← natDegree_pow]
    apply deriv_le dl
    unfold H
    simp only [derivative_add,derivative_mul,d',zero_mul,zero_add]
  refine ⟨db,?_,?_⟩
  · rw [natDegree_pow] at hs
    rw [pm,mul_right_comm]
    omega
  · have e : (F 0)^P = H^2 - (F 2)^P*l^2 := by rw [split,he];ring
    rw [← natDegree_pow,e]
    apply (natDegree_sub_le _ _).trans
    exact max_le_max hs (natDegree_mul_le.trans (by rw [natDegree_pow,natDegree_pow]))


theorem row_le {l : K[X]} (dl : IsUnit (derivative l)) (j : ℕ) (F : Row K) (i : Fin 3) :
    2^(j+2)*(F i).natDegree ≤ (hat j F l).natDegree+3*l.natDegree := by
  obtain ⟨a,b,c⟩ := hat_degrees dl j F
  fin_cases i
  · change 2^(j+2)*(F 0).natDegree ≤ _
    omega
  · exact a.trans (Nat.le_add_right _ _)
  · change 2^(j+2)*(F 2).natDegree ≤ _
    omega

theorem small_row {l : K[X]} (dl : IsUnit (derivative l)) {j : ℕ} {F : Row K}
    (dd : l.natDegree ≤ 2^(j+1)) (low : (hat j F l).natDegree < 2^(j+2)) :
    cap F 1 ∧ (F 1).natDegree = 0 ∧ (F 2).natDegree = 0 := by
  obtain ⟨a,b,c⟩ := hat_degrees dl j F
  have a0 : (F 1).natDegree = 0 := by
    by_contra ne
    exact (not_le.mpr low) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne)).trans a)
  rw [a0,mul_zero,zero_add] at b c
  have d : l.natDegree < 2^(j+2) := dd.trans_lt (by
    rw [pow_succ 2 (j+1)]
    have : 0 < 2^(j+1) := by positivity
    omega)
  have b0 : (F 2).natDegree = 0 := by
    by_contra ne
    exact (not_le.mpr (max_lt low d)) ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne)).trans b)
  rw [b0,mul_zero,zero_add] at c
  refine ⟨?_,a0,b0⟩
  intro i
  fin_cases i
  · change (F 0).natDegree ≤ 1
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(j+2))
    apply c.trans
    rw [mul_one]
    exact max_le (max_lt low d).le (by rw [pow_succ 2 (j+1)];omega)
  · exact a0.le.trans (by decide)
  · exact b0.le.trans (by decide)

theorem tight {l p e h r : K[X]} {F G : Row K} {j : ℕ}
    (hj : j=5 ∨ j=6 ∨ j=7) (dl : IsUnit (derivative l))
    (dl' : l.natDegree ≤ 2^(j+1)) (dr : r.natDegree ≤ 2^(j+1))
    (dh : h.natDegree ≤ 128) (cp : IsCoprime p e) (en : e ≠ 0)
    (rel : ev F p e = h*ev G p e) (gn : ev G p e ≠ 0)
    (rn : res F G ≠ 0) (prim : primitive F G)
    (ng : hat j G l ≠ 0) (eq : e*hat j F l + (r*e+p)*hat j G l = 0)
    (w : ℕ) (f : cap F w) (g : cap G w) : cap F 2 ∧ cap G 2 := by
  obtain ⟨W,wn,a,b⟩ := hat_fac en cp ng eq
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases sm : w ≤ 2
    · exact ⟨fun i => (f i).trans sm,fun i => (g i).trans sm⟩
    have cut := height f g cp rel gn rn
    have cost := hat_bound dl wn rn prim f g (j:=j) (show W ∣ hat j F l by rw [b];exact dvd_mul_left _ _) (show W ∣ hat j G l by rw [a];exact dvd_mul_left _ _)
    have ub : (hat j F l).natDegree ≤ 2^(j+1) + max p.natDegree e.natDegree + W.natDegree := by
      rw [b]
      apply natDegree_mul_le.trans
      apply Nat.add_le_add_right
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add dr (le_max_right _ _)))
        ((le_max_left _ _).trans (Nat.le_add_left _ _)))
    have ug : (hat j G l).natDegree ≤ 2^(j+1) + max p.natDegree e.natDegree + W.natDegree := by
      rw [a]
      exact natDegree_mul_le.trans (Nat.add_le_add_right
        ((le_max_right _ _).trans (Nat.le_add_left _ _)) _)
    have less (A : Row K) (u : (hat j A l).natDegree ≤ 2^(j+1) + max p.natDegree e.natDegree + W.natDegree) :
        cap A (w-1) := by
      intro i
      have ed := row_le dl j A i
      rcases hj with rfl|rfl|rfl <;> norm_num at ed dl' u <;> omega
    exact ih (w-1) (by omega) (less F ub) (less G ug)


theorem hat_ne {l p e : K[X]} {j : ℕ} {G : Row K}
    (dl : IsUnit (derivative l)) (gn : ev G p e ≠ 0) : hat j G l ≠ 0 := by
  intro z
  have d (v : K[X]) : derivative (v^(2^(j+1))) = 0 := by
    rw [pow_succ 2 j,pow_mul,dsq]
  have d' (v : K[X]) : derivative (v^(2^(j+2))) = 0 := by
    rw [pow_succ 2 (j+1),pow_mul,dsq]
  simp only [hat,ev,fr,one_pow,mul_one] at z
  have hz := congrArg derivative z
  simp only [derivative_add,derivative_mul,d',dsq,zero_mul,mul_zero,zero_add,add_zero,map_zero] at hz
  have b : G 1 = 0 := by
    by_contra n
    exact mul_ne_zero (pow_ne_zero _ n) dl.ne_zero hz
  rw [b,zero_pow (by positivity),zero_mul,add_zero] at z
  have eq : (G 0)^(2^(j+1))+(G 2)^(2^(j+1))*l = 0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    rw [add_pow_char _ _ 2,mul_pow,← pow_mul,← pow_mul,← pow_succ]
    exact z
  have hd := congrArg derivative eq
  simp only [derivative_add,derivative_mul,d,zero_mul,zero_add,map_zero] at hd
  have c : G 2 = 0 := by
    by_contra n
    exact mul_ne_zero (pow_ne_zero _ n) dl.ne_zero hd
  rw [c,zero_pow (by positivity),zero_mul,add_zero] at eq
  have a : G 0 = 0 := eq_zero_of_pow_eq_zero eq
  exact gn (by simp [ev,a,b,c])

structure Bad (j : ℕ) (l p e h r : K[X]) (F G : Row K) : Prop where
  gn : ev G p e ≠ 0
  rel : ev F p e = h * ev G p e
  aux : e*hat j F l+(r*e+p)*hat j G l = 0

def lin (F G : Row K) := F 2 = 0 ∧ G 2 = 0
def cut (A : Row K) (u t : K[X]) : Row K :=
  ![A 1*u-A 2*t,A 2*u,0]

theorem cut_id {F G : Row K} (z : res F G = 0) (p e : K[X]) :
    let u := minor F G 1 2
    let t := minor F G 0 2
    ∀ A : Row K, A = F ∨ A = G →
      ev (cut A u t) p e * (u*p+t*e) = u^2*e*ev A p e := by
  intro u t A h
  dsimp [u,t,ev,cut,minor]
  unfold res minor at z
  rcases h with h|h
  · rw [h]; linear_combination -F 2*e^3*z
  · rw [h]; linear_combination -G 2*e^3*z

variable {j : ℕ} {l p e h r : K[X]} {F G : Row K}

theorem cut_bad (b : Bad j l p e h r F G) (dl : IsUnit (derivative l)) (en : e ≠ 0)
    (z : res F G = 0) (nz : minor F G 1 2 ≠ 0) :
    ∃ A B : Row K, Bad j l p e h r A B ∧ lin A B := by
  let u := minor F G 1 2
  let t := minor F G 0 2
  have ef := cut_id z p e F (.inl rfl)
  have eg := cut_id z p e G (.inr rfl)
  have ne := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nz) en) b.gn
  rw [← eg] at ne
  refine ⟨cut F u t,cut G u t,⟨left_ne_zero_of_mul ne,?_,?_⟩,rfl,rfl⟩
  · apply mul_right_cancel₀ (right_ne_zero_of_mul ne)
    rw [ef,mul_assoc h,eg,b.rel]
    ring
  have same (A : Row K) : fr j (cut A u t) =
      cut (fr j A) (minor (fr j F) (fr j G) 1 2) (minor (fr j F) (fr j G) 0 2) := by
    funext i
    fin_cases i <;> simp [cut,fr,u,t,minor,sub_pow_char_pow,mul_pow]
  have z' : res (fr j F) (fr j G) = 0 := by rw [res_fr,z,zero_pow (by positivity)]
  have hf := cut_id z' l 1 (fr j F) (.inl rfl)
  have hg := cut_id z' l 1 (fr j G) (.inr rfl)
  have nz' : minor (fr j F) (fr j G) 1 2 ≠ 0 := by
    simpa only [minor,fr,sub_pow_char_pow,mul_pow] using pow_ne_zero (2^(j+2)) nz
  have nh := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nz') (one_ne_zero : (1:K[X]) ≠ 0))
    (show ev (fr j G) l 1 ≠ 0 from hat_ne (j:=j) dl b.gn)
  rw [← hg] at nh
  apply mul_right_cancel₀ (right_ne_zero_of_mul nh)
  unfold hat
  rw [same,same,add_mul,mul_assoc e, hf,mul_assoc (r*e+p),hg,zero_mul]
  have a := b.aux
  unfold hat at a
  linear_combination ((minor (fr j F) (fr j G) 1 2)^2)*a


theorem normalize (b : Bad j l p e h r F G) (ok : res F G ≠ 0 ∨ lin F G) :
    ∃ A B : Row K, Bad j l p e h r A B ∧ (res A B ≠ 0 ∨ lin A B) ∧ primitive A B := by
  classical
  generalize hn : (ev G p e).natDegree = n
  induction n using Nat.strong_induction_on generalizing F G with
  | ind n ih =>
    by_cases good : primitive F G
    · exact ⟨F,G,b,ok,good⟩
    have fac : ∃ d : K[X], Prime d ∧ (∀ i, d ∣ F i) ∧ ∀ i, d ∣ G i := by
      by_contra no
      exact good (fun d pr u v => no ⟨d,pr,u,v⟩)
    obtain ⟨d,pr,u,v⟩ := fac
    choose A ha using u
    choose B hb using v
    have sc (C D : Row K) (c : ∀ i, C i = d*D i) : ev C p e = d*ev D p e ∧
        hat j C l = d^(2^(j+2))*hat j D l := by
      simp only [hat,ev,fr,c,mul_pow]
      constructor <;> ring
    obtain ⟨af,hf⟩ := sc F A ha
    obtain ⟨ag,hg⟩ := sc G B hb
    obtain ⟨gn,rel,aux⟩ := b
    rw [ag] at gn hn
    have ng := right_ne_zero_of_mul gn
    rw [natDegree_mul pr.ne_zero ng] at hn
    have pos : 0 < d.natDegree := Nat.pos_of_ne_zero fun z => pr.irreducible.not_isUnit
      (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree pr.ne_zero,z]; rfl))
    refine ih (ev B p e).natDegree (by omega) (F:=A) (G:=B) ⟨ng,?_,?_⟩ ?_ rfl
    · rw [af,ag,mul_left_comm h] at rel
      exact mul_left_cancel₀ pr.ne_zero rel
    · rw [hf,hg,mul_left_comm e,mul_left_comm (r*e+p),← mul_add] at aux
      exact (mul_eq_zero.mp aux).resolve_left (pow_ne_zero _ pr.ne_zero)
    · rcases ok with rn|⟨x,y⟩
      · left
        have eq : res F G = d^4*res A B := by simp only [res,minor,ha,hb]; ring
        rw [eq] at rn
        exact right_ne_zero_of_mul rn
      · rw [ha] at x
        rw [hb] at y
        exact .inr ⟨(mul_eq_zero.mp x).resolve_left pr.ne_zero,(mul_eq_zero.mp y).resolve_left pr.ne_zero⟩

theorem independent (b : Bad j l p e h r F G) (dl : IsUnit (derivative l))
    (jn : (r+h^(2^(j+2)))*e+p ≠ 0)
    (u : minor F G 1 2 = 0) (t : minor F G 0 2 = 0) : minor F G 0 1 ≠ 0 := by
  intro d
  unfold minor at u t d
  have sc (i : Fin 3) : F i = h*G i := by
    apply mul_right_cancel₀ b.gn
    rw [mul_right_comm h,← b.rel]
    unfold ev
    fin_cases i
    · change F 0*_ = _*G 0
      linear_combination p*e*d+p^2*t
    · change F 1*_ = _*G 1
      linear_combination -e^2*d+p^2*u
    · change F 2*_ = _*G 2
      linear_combination -e^2*t-p*e*u
  have hf : hat j F l = h^(2^(j+2))*hat j G l := by simp only [hat,ev,fr,sc,mul_pow];ring
  have a := b.aux
  rw [hf] at a
  apply mul_ne_zero jn (hat_ne (j:=j) dl b.gn)
  linear_combination a

theorem reduce_bad (b : Bad j l p e h r F G) (dl : IsUnit (derivative l))
    (jn : (r+h^(2^(j+2)))*e+p ≠ 0) (en : e ≠ 0) :
    ∃ A B : Row K, Bad j l p e h r A B ∧ (res A B ≠ 0 ∨ lin A B) ∧ primitive A B := by
  by_cases rn : res F G = 0
  · by_cases u : minor F G 1 2 = 0
    · unfold res at rn
      rw [u,mul_zero,sub_zero] at rn
      have t := eq_zero_of_pow_eq_zero rn
      have d := independent b dl jn u t
      apply normalize b
      right
      unfold minor at u t d
      constructor
      · apply mul_right_cancel₀ d
        linear_combination F 1*t-F 0*u
      · apply mul_right_cancel₀ d
        linear_combination G 1*t-G 0*u
    obtain ⟨A,B,ab,li⟩ := cut_bad b dl en rn u
    exact normalize ab (.inr li)
  exact normalize b (.inl rn)


theorem lin_bound {W : K[X]} {w : ℕ}
    (dl : IsUnit (derivative l)) (wn : W ≠ 0) (d : minor F G 0 1 ≠ 0)
    (fu : F 2 = 0) (gu : G 2 = 0) (prim : primitive F G) (f : cap F w) (g : cap G w)
    (a : W ∣ hat j F l) (b : W ∣ hat j G l) : W.natDegree ≤ 4*w := by
  have dv : W ∣ (minor F G 0 1)^(2^(j+2)) := by
    have id : (minor F G 0 1)^(2^(j+2)) =
        hat j F l * fr j G 1 - hat j G l * fr j F 1 := by
      simp only [hat,fr,ev,fu,gu,minor,sub_pow_char_pow,mul_pow,zero_pow (by positivity : 2^(j+2) ≠ 0)]
      ring
    rw [id]
    exact dvd_sub (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  have sq := square_of_power wn dv (fun y pr z =>
    prim y pr (hat_cube dl pr j F (z.trans a)) (hat_cube dl pr j G (z.trans b)))
  have z := natDegree_le_of_dvd sq (pow_ne_zero 2 d)
  rw [natDegree_pow] at z
  have := minor_le f g 0 1
  omega

theorem lin_degrees (hj : j=5 ∨ j=6 ∨ j=7) (dl : l.natDegree = 2^(j+1))
    (fu : F 2 = 0) :
    2^(j+2)*(F 0).natDegree ≤ (hat j F l).natDegree ∧
    2^(j+2)*(F 1).natDegree ≤ (hat j F l).natDegree ∧
    ((F 1).natDegree=0 ∨ 2^(j+2)*(F 1).natDegree+2^(j+1) ≤ (hat j F l).natDegree) := by
  simp only [hat,ev,fr,fu,zero_pow (by positivity : 2^(j+2) ≠ 0),zero_mul,add_zero,one_pow,mul_one]
  by_cases bn : F 1 = 0
  · simp [bn,zero_pow (by positivity : 2^(j+2) ≠ 0),natDegree_pow]
  have ln : l ≠ 0 := by
    intro z
    rw [z,natDegree_zero] at dl
    exact (by positivity : 0 < 2^(j+1)).ne dl
  have db := natDegree_mul (pow_ne_zero (2^(j+2)) bn) ln
  rw [natDegree_pow,dl] at db
  rcases lt_trichotomy ((F 0)^(2^(j+2))).natDegree ((F 1)^(2^(j+2))*l).natDegree with lt|eq|gt
  · rw [natDegree_add_eq_right_of_natDegree_lt lt,db]
    rw [natDegree_pow,db] at lt
    omega
  · rw [natDegree_pow,db] at eq
    rcases hj with rfl|rfl|rfl <;> norm_num at eq <;> omega
  · rw [natDegree_add_eq_left_of_natDegree_lt gt,natDegree_pow]
    rw [natDegree_pow,db] at gt
    omega

theorem lin_tight {W : K[X]} (hj : j=5 ∨ j=6 ∨ j=7)
    (dl : IsUnit (derivative l)) (de : l.natDegree = 2^(j+1)) (dr : r.natDegree ≤ 2^(j+1))
    (bd : max e.natDegree p.natDegree ≤ 146)
    (wn : W ≠ 0) (d : minor F G 0 1 ≠ 0) (fu : F 2 = 0) (gu : G 2 = 0)
    (prim : primitive F G) (a : hat j F l = (r*e+p)*W) (b : hat j G l = e*W) :
    (F 0).natDegree ≤ 1 ∧ (F 1).natDegree ≤ 1 ∧
    (G 0).natDegree ≤ 1 ∧ (G 1).natDegree = 0 ∧ W.natDegree ≤ 4 := by
  let w := max (max (F 0).natDegree (F 1).natDegree) (max (G 0).natDegree (G 1).natDegree)
  have f : cap F w := by
    intro i
    fin_cases i <;> simp [w,fu] <;> omega
  have g : cap G w := by
    intro i
    fin_cases i <;> simp [w,gu] <;> omega
  have ww := lin_bound dl wn d fu gu prim f g (j:=j)
    (by rw [a];exact dvd_mul_left _ _) (by rw [b];exact dvd_mul_left _ _)
  have ub : (hat j F l).natDegree ≤ 2^(j+1)+146+W.natDegree := by
    rw [a]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add_right
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add dr (by omega))) (by omega))
  have ug : (hat j G l).natDegree ≤ 146+W.natDegree := by
    rw [b]
    exact natDegree_mul_le.trans (Nat.add_le_add_right (by omega) _)
  obtain ⟨x,y,_⟩ := lin_degrees hj de fu
  obtain ⟨z,t,m⟩ := lin_degrees hj de gu
  unfold w at ww
  rcases hj with rfl|rfl|rfl <;> norm_num at x y z t m ub <;> omega

end

end Nev51

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary Nev51
local notation "K" => BinaryIRSProfile.Field

theorem mixed_reduce51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (endcase : ∀ (F G:Fin 3→K[X]), sub51 F p S.e=upper51 j*sub51 G p S.e →
      sub51 G p S.e≠0 → max S.e.natDegree p.natDegree≤limit51 j →
      ∀ (W:K[X]), W≠0 →
      hat51 j F=(lower51 j*S.e+p)*W → hat51 j G=S.e*W →
      (((∀i,(F i).natDegree≤2) ∧ (G 0).natDegree≤1 ∧
       (G 1).natDegree=0 ∧ (G 2).natDegree=0 ∧ W.natDegree≤12 ∧
       2*max p.natDegree S.e.natDegree≤(upper51 j).natDegree+6) ∨
       ((F 0).natDegree≤1 ∧ (F 1).natDegree≤1 ∧ F 2=0 ∧
        (G 0).natDegree≤1 ∧ (G 1).natDegree=0 ∧ G 2=0 ∧ W.natDegree≤4)) → False)
    (U V:Fin 3→K[X]) (rel:sub51 U p S.e=upper51 j*sub51 V p S.e)
    (gn:sub51 V p S.e≠0) (bd:max S.e.natDegree p.natDegree≤limit51 j) :
    aux51 j U V p S.e≠0 := by
  intro z
  have hf (A : Row K) : hat j A (lo51 j) = hat51 j A := by
    simp only [hat,ev,fr,hat51,one_pow,mul_one]
  have b : Bad j (lo51 j) p S.e (upper51 j) (lower51 j) U V :=
    ⟨gn,rel,by rw [hf,hf];exact z⟩
  have cp : IsCoprime p S.e := by
    obtain ⟨a,b,ab⟩ := f.red
    rw [f.ej] at ab
    exact ⟨a,b+a*hi51 j,by linear_combination ab⟩
  have jn := f.jn
  rw [f.ej,hi_eq51 hj] at jn
  have dl := lo_unit51 hj
  obtain ⟨F,G,bad,ok,prim⟩ := reduce_bad b dl jn f.en
  have ng := hat_ne (j:=j) dl bad.gn
  obtain ⟨W,wn,ag,af⟩ := hat_fac f.en cp ng bad.aux
  refine endcase F G bad.rel bad.gn bd W wn ((hf F).symm.trans af) ((hf G).symm.trans ag) ?_
  obtain ⟨dh,dr,de⟩ := deg51 hj
  rcases ok with rn|⟨fu,gu⟩
  · left
    have dh' : (upper51 j).natDegree ≤ 128 := by
      rw [dh];rcases hj with rfl|rfl|rfl <;> decide
    let w := Finset.univ.sup fun i => max (F i).natDegree (G i).natDegree
    have wg (i : Fin 3) : max (F i).natDegree (G i).natDegree ≤ w :=
      Finset.le_sup (f:=fun k => max (F k).natDegree (G k).natDegree) (Finset.mem_univ i)
    obtain ⟨fc,gc⟩ := tight hj dl de.le dr dh' cp f.en bad.rel bad.gn rn prim ng bad.aux w
      (fun i => (le_max_left _ _).trans (wg i)) (fun i => (le_max_right _ _).trans (wg i))
    have ht := height fc gc cp bad.rel bad.gn rn
    have dwf : W ∣ hat j F (lo51 j) := by rw [af];exact dvd_mul_left _ _
    have dwg : W ∣ hat j G (lo51 j) := by rw [ag];exact dvd_mul_left _ _
    have cost := hat_bound dl wn rn prim fc gc dwf dwg
    have low : (hat j G (lo51 j)).natDegree < 2^(j+2) := by
      rw [ag]
      apply lt_of_le_of_lt natDegree_mul_le
      have high : 128 ≤ 2^(j+2) := by rcases hj with rfl|rfl|rfl <;> decide
      omega
    obtain ⟨gc',g1,g2⟩ := small_row dl de.le low
    exact ⟨fc,gc' 0,g1,g2,hat_bound dl wn rn prim fc gc' dwf dwg,ht⟩
  · right
    have d := independent bad dl jn (by simp [minor,fu,gu]) (by simp [minor,fu,gu])
    have bd' : max S.e.natDegree p.natDegree ≤ 146 :=
      bd.trans (by rcases hj with rfl|rfl|rfl <;> decide)
    obtain ⟨x,y,z,t,c⟩ := lin_tight hj dl de dr bd' wn d fu gu prim af ag
    exact ⟨x,y,fu,z,t,gu,c⟩

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet

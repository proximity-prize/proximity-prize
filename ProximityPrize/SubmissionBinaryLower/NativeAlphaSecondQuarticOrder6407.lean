import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem three_orders (x : F) {u v w : E} (n : ℤ) (hn : u+v+w≠0)
    (a : u=0 ∨ n ≤ ord x u) (b : v=0 ∨ n ≤ ord x v) (c : w=0 ∨ n ≤ ord x w) :
    n ≤ ord x (u+v+w) := by
  by_cases z : u+v=0
  · rw [z,zero_add] at hn ⊢
    exact c.resolve_left hn
  have h := general_ord_add_lower x z a b
  rw [min_self] at h
  simpa only [min_self] using general_ord_add_lower x hn (Or.inr h) c

/-- Finite quartic bound for the second-layer companion. The shift
e−i is one at high nodes and zero at exterior or low points. -/
theorem alpha_second_quartic_orders (x : F) {a b c V H M R T : E}
    (an : a≠0) (bn : b≠0) (Mn : M≠0) (Tn : T≠0)
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0)
    (norm : H/a=M^3*R^4+M^4*T^4) (line : H=a*V^4+b*V^2+c)
    (e i m : ℤ) (me : ord x M=e)
    (vO : V=0 ∨ e-i-m ≤ ord x V) (cO : c=0 ∨ 3*(e-i) ≤ ord x c) :
    let α := ord x a
    let h := ord x b-e
    let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
    let W := R^4+M*T^4
    W≠0 ∧ -piBound ≤ ord x W ∧ -(piBound+1) ≤ 4*ord x T := by
  let α := ord x a
  let h := ord x b-e
  let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  let W := R^4+M*T^4
  let n := α+3*e-piBound
  obtain ⟨Hn,TH⟩ := general_quartic_T_upper_order x an Mn Tn Md Md0 norm
  rw [me] at TH
  have b₁ : α+3*i ≤ piBound := le_max_left _ _
  have b₂ : 4*m+4*i-e ≤ piBound := (le_max_left _ _).trans (le_max_right _ _)
  have b₃ : 2*m+α+2*i-h ≤ piBound := (le_max_right _ _).trans (le_max_right _ _)
  have aV : a*V^4=0 ∨ n ≤ ord x (a*V^4) := by
    by_cases z : V=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
    have vBound := vO.resolve_left z
    right
    change n ≤ α+4*ord x V
    unfold n
    linarith only [vBound,b₂]
  have bV : b*V^2=0 ∨ n ≤ ord x (b*V^2) := by
    by_cases z : V=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
    have vBound := vO.resolve_left z
    right
    have bh : ord x b=h+e := by unfold h; ring
    change n ≤ ord x b+2*ord x V
    unfold n
    linarith only [vBound,b₃,bh]
  have c' : c=0 ∨ n ≤ ord x c := cO.imp_right (by
    intro h
    unfold n
    linarith only [b₁,h])
  have low := three_orders x n (line ▸ Hn) aV bV c'
  rw [←line] at low
  have form : H/a=M^3*W := by unfold W; rw [norm]; ring
  have Wn : W≠0 := fun z => div_ne_zero Hn an (by rw [form,z,mul_zero])
  have hb := congrArg (ord x) form
  rw [ord_div x Hn an,ord_mul x (pow_ne_zero _ Mn) Wn,ord_pow x Mn,me] at hb
  change ord x H-α=3*e+ord x W at hb
  refine ⟨Wn,?_,?_⟩
  · change -piBound ≤ ord x W
    unfold n at low
    linarith only [hb,low]
  · change -(piBound+1) ≤ 4*ord x T
    change ord x H-α ≤ 3*e+4*ord x T+1 at TH
    unfold n at low
    linarith only [TH,low]

/-- Both local upper bounds on the pole of Φz, from its linear
presentation and its fourth-power companion identity. -/
theorem alpha_second_companion_pole_local (x : F) {R T W d num source lam Φ : E}
    (Rn : R≠0) (Tn : T≠0) (Wn : W≠0) (dn : d≠0) (Gn : num≠0)
    (Yn : source≠0) (ln : lam≠0) (Φn : Φ≠0)
    (linear : Φ=d*R+num*T) (fourth : Φ^4+lam*source*T^4=d^4*W)
    (lam0 : ord x lam=0) (piBound : ℤ) (bound : -piBound ≤ ord x W) :
    let pole := max 0 (-ord x Φ)
    0 < pole →
      pole ≤ max (-(ord x d+ord x R)) (-(ord x num+ord x T)) ∧
      4*pole ≤ max (piBound-4*ord x d) (-ord x source-4*ord x T) := by
  let pole := max 0 (-ord x Φ)
  change 0 < pole →
    pole ≤ max (-(ord x d+ord x R)) (-(ord x num+ord x T)) ∧
      4*pole ≤ max (piBound-4*ord x d) (-ord x source-4*ord x T)
  intro hz
  have z : pole= -ord x Φ := by unfold pole; rw [max_eq_right (by unfold pole at hz; omega)]
  have lower := min_le_ord_add x (mul_ne_zero dn Rn) (mul_ne_zero Gn Tn)
    (linear ▸ Φn)
  rw [←linear,ord_mul x dn Rn,ord_mul x Gn Tn] at lower
  have four : Φ^4=d^4*W+lam*source*T^4 := by rw [←fourth,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have upper := min_le_ord_add x (mul_ne_zero (pow_ne_zero _ dn) Wn)
    (mul_ne_zero (mul_ne_zero ln Yn) (pow_ne_zero _ Tn)) (four ▸ pow_ne_zero _ Φn)
  rw [←four,ord_mul x (pow_ne_zero _ dn) Wn,ord_mul x (mul_ne_zero ln Yn) (pow_ne_zero _ Tn),
    ord_mul x ln Yn,ord_pow x dn,ord_pow x Tn,ord_pow x Φn,lam0,zero_add] at upper
  have termOrd : min (4*ord x d-piBound) (ord x source+4*ord x T) ≤ 4*ord x Φ :=
    (min_le_min (by omega) (by omega)).trans upper
  refine ⟨?_,?_⟩
  · rw [z]
    rcases le_total (ord x d+ord x R) (ord x num+ord x T) with h|h
    · rw [min_eq_left h] at lower
      exact (by omega : -ord x Φ ≤ -(ord x d+ord x R)).trans (le_max_left _ _)
    · rw [min_eq_right h] at lower
      exact (by omega : -ord x Φ ≤ -(ord x num+ord x T)).trans (le_max_right _ _)
  · rw [z]
    rcases le_total (4*ord x d-piBound) (ord x source+4*ord x T) with h|h
    · rw [min_eq_left h] at termOrd
      exact (by omega : 4*(-ord x Φ) ≤ piBound-4*ord x d).trans (le_max_left _ _)
    · rw [min_eq_right h] at termOrd
      exact (by omega : 4*(-ord x Φ) ≤ -ord x source-4*ord x T).trans (le_max_right _ _)


theorem alpha_polar_order_rows (x : F) {a p q v M gamma R : E}
    (an : a≠0) (qn : q≠0) (Mn : M≠0) (γn : gamma≠0) (Rn : R≠0)
    (γ0 : ord x gamma=0) (line : q*v+p=M*a*(gamma*R)^2)
    (e i m : ℤ) (me : ord x M=e) (m0 : 0 ≤ m) (q0 : 0 ≤ ord x q)
    (vO : v=0 ∨ e-i-m ≤ ord x v) (pO : p=0 ∨ (m+1)/2+(e-i) ≤ ord x p)
    (positive : 0 < m → v≠0 ∧ ord x v=e-i-m) :
    min ((m+1)/2) (ord x q-m)-i ≤ ord x a+2*ord x R ∧
    (ord x q-m<(m+1)/2 → ord x q-m-i-ord x a=2*ord x R) := by
  have qv : q*v=0 ∨ ord x q+e-i-m ≤ ord x (q*v) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,mul_zero])
    have h := vO.resolve_left z
    rw [ord_mul x qn z]
    exact Or.inr (by omega)
  have total := general_ord_add_lower x (line.symm ▸
    mul_ne_zero (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn))) qv pO
  rw [line,ord_mul x (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn)),
    ord_mul x Mn an,ord_pow x (mul_ne_zero γn Rn),ord_mul x γn Rn,γ0,zero_add,me] at total
  constructor
  · rcases le_total (ord x q-m) ((m+1)/2) with h|h
    · rw [min_eq_right h]
      rw [min_eq_left (by omega)] at total
      omega
    · rw [min_eq_left h]
      rw [min_eq_right (by omega)] at total
      omega
  · intro h
    have mP : 0 < m := by omega
    obtain ⟨vn,vo⟩ := positive mP
    have t : p=0 ∨ ord x q+ord x v < ord x p := pO.imp_right (by rw [vo]; omega)
    have eq := (general_ord_polar x qn vn Mn an γn γ0 line t).2
    rw [vo,me] at eq
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

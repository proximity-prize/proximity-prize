import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

open Polynomial

local notation "E" => FractionRing F[X]

omit [PerfectRing F 2] in
private theorem beta_quartic_pole_rewrite (a b c V M d e R : E) (dn : d≠0) (rn : R≠0)
    (eq : c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8) :
    c=a*R^4*(((V+M*e^2*R/d^2)/R)^4+M^3)+b*V^2 := by
  rw [eq,div_pow,show (V+M*e^2*R/d^2)^4=V^4+(M*e^2*R/d^2)^4 from
    add_pow_char_pow V (M*e^2*R/d^2) 2 2]
  field_simp
  ring

theorem exterior_tail_order (x : F) (U M lam : E) (mn : M≠0) (ln : lam≠0)
    (mo : ord x M=0) (lo : ord x lam=0) (md : rationalDerivative M=lam) :
    U^4+M^3≠0 ∧ ord x (U^4+M^3)≤1 := by
  have e : rationalDerivative (U^4+M^3)=M^2*lam := by
    rw [rationalDerivative_add,rationalDerivative_fourth,rationalDerivative_cube,md,zero_add]
  have dn : rationalDerivative (U^4+M^3)≠0 := e ▸ mul_ne_zero (pow_ne_zero 2 mn) ln
  have n : U^4+M^3≠0 := by
    intro z
    apply dn
    rw [z]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have h := rational_derivative_lower_order x n dn
  rw [e,ord_mul _ (pow_ne_zero 2 mn) ln,ord_pow _ mn,mo,lo] at h
  exact ⟨n,by omega⟩

omit [CharP F 2] [PerfectRing F 2] in
private theorem original_tail_order (x : F) (U M : E) (mn : M≠0) (mo : ord x M=1) :
    U^4+M^3≠0 ∧ ord x (U^4+M^3)≤3 := by
  have m : ord x (M^3)=3 := by rw [ord_pow _ mn,mo]; norm_num
  by_cases un : U=0
  · simpa only [un,zero_pow (by decide : 4≠0),zero_add,m] using
      (show M^3≠0 ∧ (3:ℤ)≤3 from ⟨pow_ne_zero 3 mn,le_rfl⟩)
  have u := ord_pow x un 4
  by_cases h : ord x (U^4)< ord x (M^3)
  · obtain ⟨n,e⟩ := ord_add_of_lt x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) h
    exact ⟨n,by omega⟩
  · have lt : ord x (M^3)< ord x (U^4) := by omega
    obtain ⟨n,e⟩ := ord_add_of_lt x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt
    rw [add_comm] at n e
    exact ⟨n,by omega⟩

omit [CharP F 2] [PerfectRing F 2] in
private theorem original_tail_order_formula (x : F) (U M : E) (un : U≠0) (mn : M≠0)
    (mo : ord x M=1) : ord x (U^4+M^3)=min (4*ord x U) 3 := by
  have m : ord x (M^3)=3 := by rw [ord_pow _ mn,mo]; norm_num
  have u : ord x (U^4)=4*ord x U := by rw [ord_pow _ un]; norm_num
  by_cases h : 4*ord x U<3
  · have lt : ord x (U^4)< ord x (M^3) := by omega
    rw [(ord_add_of_lt x (pow_ne_zero 4 un) (pow_ne_zero 3 mn) lt).2,u,min_eq_left h.le]
  · have lt : ord x (M^3)< ord x (U^4) := by omega
    rw [add_comm,(ord_add_of_lt x (pow_ne_zero 3 mn) (pow_ne_zero 4 un) lt).2,m,min_eq_right (by omega)]

omit [CharP F 2] [PerfectRing F 2] in
private theorem tie_of_integral_sum (x : F) (a b c : E) (an : a≠0) (bn : b≠0)
    (sum : c=a+b) (low : ord x a< ord x c) : ord x a=ord x b := by
  by_contra! h
  rcases lt_or_gt_of_ne h with ls|ls
  · have e := (ord_add_of_lt x an bn ls).2
    rw [←sum] at e
    omega
  · have e := (ord_add_of_lt x bn an ls).2
    rw [add_comm,←sum] at e
    omega

/-- Basic off-numerator pole classes at an exterior place, from the actual
beta quartic and the original locator's nonzero constant derivative. -/
theorem beta_exterior_off_numerator_pole_strong (x : F) (a b c V M d e R lam : E) (yn : ℤ)
    (an : a≠0) (bn : b≠0) (vn : V≠0) (Mn : M≠0) (dn : d≠0) (rn : R≠0) (ln : lam≠0)
    (Munit : ord x M=0) (lunit : ord x lam=0) (md : rationalDerivative M=lam)
    (bo : 0≤ ord x b) (co : 0≤ ord x c) (pole : ord x R<0)
    (rshape : c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
    (wr : 5*(-ord x V)≤ ord x a+ord x b-yn)
    (parity : (ord x a+ord x b-yn)%2=0) (ynBound : 0≤ yn ∧ yn≤1) :
    3*(-ord x R)≤ ord x a ∨ 20*(-ord x R)+3*ord x b-3*yn≤7*ord x a := by
  let U := (V+M*e^2*R/d^2)/R
  let Xi := U^4+M^3
  obtain ⟨zn,zo⟩ := exterior_tail_order x U M lam Mn ln Munit lunit md
  change Xi≠0 at zn
  change ord x Xi≤1 at zo
  have form : c=a*R^4*Xi+b*V^2 := beta_quartic_pole_rewrite a b c V M d e R dn rn rshape
  have aXi : ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi := by
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
    ring
  have bV : ord x (b*V^2)=ord x b+2*ord x V := by rw [ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]; ring
  by_cases large : 3*(-ord x R)≤ ord x a
  · exact Or.inl large
  have low : ord x (a*R^4*Xi)< ord x c := by rw [aXi]; omega
  have tie := tie_of_integral_sum x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 vn)) form low
  rw [aXi,bV] at tie
  have bill : 20*(-ord x R)≤7*ord x a-3*ord x b+5*ord x Xi-2*yn := by omega
  by_cases yy : yn=0
  · have xiEven : ord x Xi%2=0 := by omega
    exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem beta_pole_source_one_bound (pole leading : ℤ) (pos : 0< pole) (row : 20*pole≤7*leading+3) :
    11*pole≤4*leading := by
  by_cases large : 4≤ pole
  · omega
  have h : pole=1 ∨ pole=2 ∨ pole=3 := by omega
  rcases h with h|h|h <;> rw [h] at row ⊢ <;> omega


omit [PerfectRing F 2] in
/-- Off-numerator pole inequality at an original node. The contact constants
give the high, order-one, and order-zero versions by integer substitution. -/
theorem beta_original_off_numerator_pole (x : F) (a b c V M d e R : E) (c₀ e₀ : ℤ)
    (an : a≠0) (bn : b≠0) (vn : V≠0) (Mn : M≠0) (dn : d≠0) (rn : R≠0)
    (Mon : ord x M=1) (co : c₀≤ ord x c)
    (form : c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
    (wr : 5*(-ord x V)+e₀≤ ord x a+ord x b-1) :
    4*(-ord x R)+c₀-3≤ ord x a ∨
      20*(-ord x R)≤7*ord x a-3*(ord x b-1)+10-2*e₀ := by
  let U := (V+M*e^2*R/d^2)/R
  let Xi := U^4+M^3
  obtain ⟨zn,zo⟩ := original_tail_order x U M Mn Mon
  change Xi≠0 at zn
  change ord x Xi≤3 at zo
  have C : c=a*R^4*Xi+b*V^2 := beta_quartic_pole_rewrite a b c V M d e R dn rn form
  have aXi : ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi := by
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
    ring
  have bV : ord x (b*V^2)=ord x b+2*ord x V := by rw [ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]; ring
  by_cases high : c₀≤ ord x (a*R^4*Xi)
  · rw [aXi] at high
    exact Or.inl (by omega)
  have low : ord x (a*R^4*Xi)< ord x c := by omega
  have tie := tie_of_integral_sum x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 vn)) C low
  rw [aXi,bV] at tie
  exact Or.inr (by omega)

/-- The order of the quartic term at an original numerator root. In the tie
case the interval includes the unchanged order and arbitrary cancellation
up to the locator's order-three term. -/
def BetaNodeRootOrder (a H ρ τ m c₀ : ℤ) : Prop :=
  ∃ F₀ : ℤ,
    ((-m-ρ<1-2*τ ∧ F₀=a-4*m) ∨
      (1-2*τ< -m-ρ ∧ F₀=a+4+4*ρ-8*τ) ∨
      (-m-ρ=1-2*τ ∧ a+4+4*ρ-8*τ≤ F₀ ∧ F₀≤ a+4*ρ+3)) ∧
    ((c₀≤ F₀ ∧ c₀≤1+H-2*m) ∨ F₀=1+H-2*m)

omit [PerfectRing F 2] in
theorem beta_original_numerator_root (x : F) (a b c V M d e R : E) (c₀ : ℤ)
    (an : a≠0) (bn : b≠0) (vn : V≠0) (Mn : M≠0) (dn : d≠0) (en : e≠0) (rn : R≠0)
    (Mon : ord x M=1) (eUnit : ord x e=0) (dr : 0< ord x d) (co : c₀≤ ord x c)
    (form : c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8) :
    BetaNodeRootOrder (ord x a) (ord x b-1) (ord x R) (ord x d) (-ord x V) c₀ := by
  let U₁ := V/R
  let U₂ := M*e^2/d^2
  let U := (V+M*e^2*R/d^2)/R
  let Xi := U^4+M^3
  have Ueq : U=U₁+U₂ := by unfold U U₁ U₂; field_simp
  have u₁n : U₁≠0 := div_ne_zero vn rn
  have u₂n : U₂≠0 := div_ne_zero (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn)
  have u₁ : ord x U₁=ord x V-ord x R := ord_div x vn rn
  have u₂ : ord x U₂=1-2*ord x d := by
    unfold U₂
    rw [ord_div _ (mul_ne_zero Mn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn),
      ord_mul _ Mn (pow_ne_zero 2 en),ord_pow _ en,ord_pow _ dn,Mon,eUnit]
    ring
  obtain ⟨zn,zo⟩ := original_tail_order x U M Mn Mon
  change Xi≠0 at zn
  change ord x Xi≤3 at zo
  have sum : c=a*R^4*Xi+b*V^2 := beta_quartic_pole_rewrite a b c V M d e R dn rn form
  have FOrd : ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi := by
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
    ring
  have BOrd : ord x (b*V^2)=ord x b+2*ord x V := by rw [ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]; ring
  refine ⟨ord x (a*R^4*Xi),?_,?_⟩
  · rcases lt_trichotomy (ord x U₁) (ord x U₂) with h|h|h
    · obtain ⟨n,e⟩ := ord_add_of_lt x u₁n u₂n h
      have Un : U≠0 := Ueq.symm ▸ n
      have small : 4*ord x U≤3 := by rw [Ueq,e]; omega
      have xi : ord x Xi=4*ord x U := by
        unfold Xi
        rw [original_tail_order_formula x U M Un Mn Mon,min_eq_left small]
      rw [FOrd,xi,Ueq,e]
      exact Or.inl ⟨by omega,by omega⟩
    · have lo : 4*(1-2*ord x d)≤ ord x Xi := by
        by_cases u : U=0
        · unfold Xi
          rw [u,zero_pow (by decide : 4≠0),zero_add,ord_pow _ Mn,Mon]
          omega
        have r : min (ord x U₁) (ord x U₂)≤ ord x U :=
          Ueq.symm ▸ min_le_ord_add x u₁n u₂n (Ueq ▸ u)
        unfold Xi
        rw [original_tail_order_formula x U M u Mn Mon]
        omega
      rw [FOrd]
      exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
    · obtain ⟨n,e⟩ := ord_add_of_lt x u₂n u₁n h
      rw [add_comm] at n e
      have Un : U≠0 := Ueq.symm ▸ n
      have small : 4*ord x U≤3 := by rw [Ueq,e]; omega
      have xi : ord x Xi=4*ord x U := by
        unfold Xi
        rw [original_tail_order_formula x U M Un Mn Mon,min_eq_left small]
      rw [FOrd,xi,Ueq,e]
      exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · by_cases hi : c₀≤ ord x (a*R^4*Xi)
    · by_cases hj : c₀≤1+(ord x b-1)-2*(-ord x V)
      · exact Or.inl ⟨hi,hj⟩
      have low : ord x (b*V^2)< ord x c := by rw [BOrd]; omega
      have swap : c=b*V^2+a*R^4*Xi := sum.trans (add_comm _ _)
      have tie := tie_of_integral_sum x _ _ _ (mul_ne_zero bn (pow_ne_zero 2 vn))
        (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn) swap low
      rw [BOrd] at tie
      omega
    · have low : ord x (a*R^4*Xi)< ord x c := by omega
      have tie := tie_of_integral_sum x _ _ _ (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
        (mul_ne_zero bn (pow_ne_zero 2 vn)) sum low
      rw [BOrd] at tie
      exact Or.inr (by omega)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondQuarticOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4700

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem terminal_wronskian_order_bound (x : F) {u p : E} (sq : rationalDerivative u=p^2)
    (n : ℤ) (lower : u=0 ∨ n≤ord x u) : p=0 ∨ n/2≤ord x p := by
  by_cases pn : p=0
  · exact Or.inl pn
  have dn : rationalDerivative u≠0 := sq.symm ▸ pow_ne_zero 2 pn
  have un : u≠0 := fun z => dn (by rw [z,general_derivative_zero])
  have bound := rational_derivative_lower_of_bound x un dn n (lower.resolve_left un)
  rw [sq,ord_pow x pn] at bound
  exact Or.inr (by omega)

theorem terminal_determinant_order_lower (x : F) {p q r M k : E}
    (qn : q≠0) (mn : M≠0) (kn : k≠0) (eq : M^2*k=p^2+q*r)
    (a : ℤ) (pc : p=0 ∨ a≤2*ord x p) (qc : r=0 ∨ a≤ord x q+ord x r) :
    a-2*ord x M≤ord x k := by
  have one : p^2=0 ∨ a≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (pc.resolve_left z)
  have two : q*r=0 ∨ a≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (qc.resolve_left z)
  have s := general_ord_add_lower x (eq ▸ mul_ne_zero (pow_ne_zero _ mn) kn) one two
  rw [min_self,←eq,ord_mul x (pow_ne_zero _ mn) kn,ord_pow x mn] at s
  omega

/-- General bound for S, using the ordinary quartic and determinant.
For a low site the allowance i is one. -/
theorem terminal_S_ordinary_budget (a h m k u z e i : ℤ)
    (low : i=0 ∨ i=1) (e0 : 0≤e) (m0 : 0 ≤ m) (hl : -i≤h)
    (mk : m≤k+2*i) (ak : a/2≤k+2*i) (z1 : z≤1)
    (quartic : -(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))≤z+4*u) :
    -3*i≤k+u := by
  have K0 : 0≤k+2*i := by omega
  have bound : (max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))≤4*(k+2*i)+1+3*i := by
    apply max_le
    · omega
    apply max_le
    · rcases low with z|z <;> omega
    · omega
  rcases low with z|z <;> omega

/-- At order one a translated nonfit raises the determinant by an order.
A fit needs only the free-row contact and the exclusion of the sole
small exceptional determinant configuration. -/
theorem terminal_S_order_one_budget (a h m k u z : ℤ)
    (m0 : 0 ≤ m) (h0 : -1≤h) (z1 : z≤1)
    (mk : m≤k+2) (ak : a/2≤k+2)
    (nonfit_fit :
      (m≤k+1 ∧ -(max (a+2) (max (4*m+3) (2*m+a+2-h)))≤z+4*u) ∨
      (-(a+2)≤z+4*u ∧ (k= -2 → a+z≤1))) :
    -2≤k+u := by
  rcases nonfit_fit with ⟨mB,ord⟩|⟨ord,except⟩
  · have mB' : 0≤k+1 := by omega
    have up : max (a+2) (max (4*m+3) (2*m+a+2-h))≤4*(k+2)+2 := by
      apply max_le <;> try omega
    omega
  · by_cases low : k= -2
    · have h := except low
      omega
    · omega


private theorem terminal_slope_order_lower (x : F) {a b c v H : E}
    (an : a≠0) (bn : b≠0) (hn : H≠0) (form : H=a*v^4+b*v^2+c)
    (n minV : ℤ) (vO : v=0 ∨ minV≤ord x v)
    (aB : n≤ord x a+4*minV) (bB : n≤ord x b+2*minV) (cB : c=0 ∨ n≤ord x c) :
    n≤ord x H := by
  have aV : a*v^4=0 ∨ n≤ord x (a*v^4) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    rw [ord_mul x an (pow_ne_zero 4 z),ord_pow x z]
    have v := vO.resolve_left z
    exact Or.inr (by omega)
  have bV : b*v^2=0 ∨ n≤ord x (b*v^2) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x bn (pow_ne_zero 2 z),ord_pow x z]
    have v := vO.resolve_left z
    exact Or.inr (by omega)
  by_cases z : a*v^4+b*v^2=0
  · rw [form,z,zero_add] at hn ⊢
    exact cB.resolve_left hn
  have left := general_ord_add_lower x z aV bV
  rw [min_self] at left
  have low := general_ord_add_lower x (form ▸ hn) (Or.inr left) cB
  rwa [min_self,←form] at low

/-- The order-one S bound on the actual translated quartic data. -/
theorem terminal_S_at_order_one (x : F) {a b c v p q r M k U H : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (mn : M≠0) (kn : k≠0)
    (hn : H≠0) (form : H=a*v^4+b*v^2+c)
    (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (a0 : 0≤ord x a) (b0 : 0≤ord x b) (c1 : c=0 ∨ 1≤ord x c)
    (pd : rationalDerivative (a*c)=p^2) (qd : rationalDerivative (a*b)=q^2)
    (rd : rationalDerivative (b*c)=r^2)
    (qV : 0≤ord x (q^2*v))
    (mix : v≠0 → (p=0 ∨ 1≤2*ord x p+ord x v) ∧ (r=0 ∨ 1≤2*ord x r+ord x v))
    (o g y z f₂ : ℤ) (o0 : -1≤o) (g0 : 0≤g) (y0 : 0≤y) (y1 : y≤1) (z1 : z≤1)
    (fB : o=2*f₂+z) (fA : ord x a+ord x b-1=2*o+y)
    (qB : ord x q=o+2*g) (hB : ord x H=ord x a+3+z+4*ord x U) :
    -2≤ord x k+ord x U := by
  let α := ord x a
  let β := ord x b
  let θ := ord x q
  let h := β-1
  have a0' : 0≤α := a0
  have b0' : 0≤β := b0
  have pC : p=0 ∨ (α+1)/2≤ord x p := by
    apply terminal_wronskian_order_bound x pd
    by_cases z : c=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x an z]
    have cO := c1.resolve_left z
    exact Or.inr (by unfold α; omega)
  have qC : (α+β)/2≤θ := (terminal_wronskian_order_bound x qd (α+β)
    (Or.inr (by rw [ord_mul x an bn]))).resolve_left qn
  have rC : r=0 ∨ (β+1)/2≤ord x r := by
    apply terminal_wronskian_order_bound x rd
    by_cases z : c=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x bn z]
    have cO := c1.resolve_left z
    exact Or.inr (by unfold β; omega)
  have kC := terminal_determinant_order_lower x qn mn kn det (α/2)
    (pC.imp_right (by omega)) (rC.imp_right (by intro rO; change _≤θ+_; omega))
  rw [me] at kC
  have fitBudget (fit : v=0 ∨ 1≤ord x v) : -2≤ord x k+ord x U := by
    have lo := terminal_slope_order_lower x an bn hn form 1 1 fit
      (by omega) (by omega) c1
    rw [hB] at lo
    have ex (k2 : ord x k= -2) : α+z≤1 := by
      by_contra! ex
      have a1 : α=1 := by omega
      have zEq : z=1 := by omega
      change α+β-1=2*o+y at fA
      have op : 1≤o := by omega
      have bp : 2≤β := by omega
      have qp : 1≤θ := by change θ=o+2*g at qB; omega
      have kd := terminal_determinant_order_lower x qn mn kn det 2
        (pC.imp_right (by omega)) (rC.imp_right (by intro rO; change _≤θ+_; omega))
      rw [me,k2] at kd
      omega
    have h' : -(α+2)≤z+4*ord x U := by change 1≤α+3+z+4*ord x U at lo; omega
    exact terminal_S_order_one_budget α h 0 (ord x k) (ord x U) z (by omega)
      (by unfold h; omega) z1 (by omega) (by omega) (Or.inr ⟨h',ex⟩)
  by_cases fit : v=0 ∨ 1≤ord x v
  · exact fitBudget fit
  have vn : v≠0 := fun e => fit (Or.inl e)
  have v0 : ord x v≤0 := by by_contra! h; exact fit (Or.inr (by omega))
  let m := -ord x v
  have vo : ord x v= -m := by unfold m; ring
  have m0 : 0 ≤ m := by unfold m; omega
  obtain ⟨pV,rV⟩ := mix vn
  rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn,vo] at qV
  rw [vo] at pV rV
  have nonfit := terminal_determinant_order_lower x qn mn kn det (m+1)
    (pV.imp_right (by omega)) (rV.imp_right (by omega))
  rw [me] at nonfit
  let P := max (α+2) (max (4*m+3) (2*m+α+2-h))
  have aP : α+2≤P := le_max_left _ _
  have mP : 4*m+3≤P := (le_max_left _ _).trans (le_max_right _ _)
  have bP : 2*m+α+2-h≤P := (le_max_right _ _).trans (le_max_right _ _)
  have wO : α+3-P≤ord x H := by
    apply terminal_slope_order_lower x an bn hn form _ (-m) (Or.inr (by rw [vo]))
    · change α+3-P≤α+4*(-m)
      omega
    · change α+3-P≤β+2*(-m)
      unfold h at bP
      omega
    · exact c1.imp_right (by omega)
  rw [hB] at wO
  have uC : -P≤z+4*ord x U := by change α+3-P≤α+3+z+4*ord x U at wO; omega
  exact terminal_S_order_one_budget α h m (ord x k) (ord x U) z m0
    (by unfold h; omega) z1 (by omega) (by omega) (Or.inl ⟨by omega,uC⟩)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

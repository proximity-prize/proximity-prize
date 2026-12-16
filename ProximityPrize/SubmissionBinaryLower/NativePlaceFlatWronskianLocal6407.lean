import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTPoleLocal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareContacts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6300

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem flat_division (a b : E) (bn : b≠0)
    (ha : rationalDerivative a=0) (hb : rationalDerivative b=0) :
    rationalDerivative (a/b)=0 := by
  rw [rationalDerivative_div _ _ bn,ha,hb,zero_mul,mul_zero,add_zero,zero_div]

private theorem flat_middle_derivative (b a q p M j v f O : E)
    (qn : q≠0) (Mn : M≠0) (an : a≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f)
    (flatJ : rationalDerivative (j/a)=0) (flatQ : rationalDerivative q=0)
    (fh : rationalDerivative f=O^2) :
    rationalDerivative (b*v)=rationalDerivative (b*p/q)+M^2*(j/a/q)*O^2 := by
  let w := M^2*(j/a/q)
  have pl : q*v=M*j+p := by
    rw [←line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have bv : b*v=b*p/q+w*f := by
    have k : b*v=b*p/q+M*b*j/q := by
      rw [←add_div,eq_div_iff qn]
      linear_combination b*pl
    rw [k]
    unfold w
    field_simp
    linear_combination M*j*ab
  have wf : rationalDerivative w=0 := by
    unfold w
    rw [rationalDerivative_mul,rationalDerivative_square,
      flat_division _ _ qn flatJ flatQ,zero_mul,mul_zero,add_zero]
  rw [bv,rationalDerivative_add,rationalDerivative_mul,wf,fh,zero_mul,zero_add]

private theorem flat_middle_order (x : F) {a b q p M j v f O : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatQ : rationalDerivative q=0)
    (pmin c : ℤ) (contact : rationalDerivative (b*v)=0 ∨ c≤ord x (rationalDerivative (b*v)))
    (pOrd : p=0 ∨ pmin≤ord x p) :
    min (c-2*ord x M-ord x j+ord x a+ord x q)
      (ord x f+pmin-ord x M-ord x j-1)≤2*ord x O := by
  let W := M^2*(j/a/q)*O^2
  have Wn : W≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Mn)
    (div_ne_zero (div_ne_zero jn an) qn)) (pow_ne_zero _ On)
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have d := flat_middle_derivative b a q p M j v f O qn Mn an line ab flatJ flatQ fh
  have Wf : W=rationalDerivative (b*v)+rationalDerivative (b*p/q) := by
    change W=rationalDerivative (b*v)+_
    rw [d,add_comm (rationalDerivative (b*p/q)) _,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  let t := ord x b+pmin-ord x q-1
  have B : rationalDerivative (b*p/q)=0 ∨ t≤ord x (rationalDerivative (b*p/q)) := by
    by_cases e : rationalDerivative (b*p/q)=0
    · exact Or.inl e
    have pn : p≠0 := fun z => e (by rw [z,mul_zero,zero_div,general_derivative_zero])
    have h := rational_derivative_lower_order x (div_ne_zero (mul_ne_zero bn pn) qn) e
    rw [ord_div x (mul_ne_zero bn pn) qn,ord_mul x bn pn] at h
    have p := pOrd.resolve_left pn
    exact Or.inr (by unfold t; omega)
  have charge := general_ord_add_lower x (Wf ▸ Wn) contact B
  rw [←Wf] at charge
  have cmp := congrArg (ord x) ab
  rw [ord_mul x an bn,ord_mul x Mn fn] at cmp
  have wOrd : ord x W=2*ord x M+ord x j-ord x a-ord x q+2*ord x O := by
    unfold W
    rw [ord_mul x (mul_ne_zero (pow_ne_zero _ Mn) (div_ne_zero (div_ne_zero jn an) qn)) (pow_ne_zero _ On),
      ord_mul x (pow_ne_zero _ Mn) (div_ne_zero (div_ne_zero jn an) qn),
      ord_pow x Mn,ord_div x (div_ne_zero jn an) qn,ord_div x jn an,ord_pow x On]
    simp only [Nat.cast_ofNat]
    ring
  rw [wOrd] at charge
  rcases le_total c t with h|h
  · rw [min_eq_left h] at charge
    exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right h] at charge
    exact (min_le_right _ _).trans (by unfold t at charge; omega)

private theorem ratio_controls_coefficient_order (x : F) {q f O ratio M lam : E}
    (qn : q≠0) (On : O≠0) (Mn : M≠0) (ln : lam≠0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (fn : f≠0) (M0 : 0≤ord x M) (lam0 : ord x lam=0) :
    (0≤ord x ratio → 2*ord x O≤ord x f) ∧ (ord x ratio<0 → ord x f=2*ord x q) := by
  have Ln : ratio≠0 := fun z => qn (by rw [qRatio,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have sumN : M+ratio^4≠0 := fun z => mul_ne_zero ln fn (by rw [fRatio,z,mul_zero])
  have de := congrArg (ord x) fRatio
  rw [ord_mul x ln fn,lam0,zero_add,ord_mul x (pow_ne_zero _ On) sumN,ord_pow x On] at de
  have qe := congrArg (ord x) qRatio
  rw [ord_mul x On (pow_ne_zero _ Ln),ord_pow x Ln] at qe
  constructor
  · intro l0
    have z := min_le_ord_add x Mn (pow_ne_zero _ Ln) sumN
    rw [ord_pow x Ln] at z
    have e : 0≤min (ord x M) ((4:ℤ)*ord x ratio) := le_min M0 (by omega)
    have j := e.trans z
    omega
  · intro pole
    have a : ord x (ratio^4)<ord x M := by rw [ord_pow x Ln]; omega
    have z := (ord_add_of_lt x (pow_ne_zero _ Ln) Mn a).2
    rw [add_comm,ord_pow x Ln] at z
    omega

/-- At a genuine polar pole, both differentiated translated rows
bound the odd part. The lone simple low pole costs two units. -/
theorem flat_wronskian_pole_charge (x : F) {a b q p M j v f O ratio lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0) (ln : lam≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatA : rationalDerivative (a*j/q)=0)
    (flatQ : rationalDerivative q=0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0) (lam0 : ord x lam=0)
    (e low : ℤ) (me : ord x M=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
    (O0 : 0≤ord x O) (jp : ord x j<0)
    (θb : -ord x j≤ord x q+low)
    (ca : rationalDerivative (a*v)=0 ∨ 0≤ord x (rationalDerivative (a*v)))
    (cb : rationalDerivative (b*v)=0 ∨ 2*(e-low)≤ord x (rationalDerivative (b*v)))
    (pOrd : -ord x j>low → p=0 ∨ -ord x j+e-2*low≤ord x p) :
    2*(-ord x j)≤ord x O+2*low := by
  let σ := -ord x j
  by_cases simple : σ≤low
  · change 2*σ≤ord x O+2*low
    omega
  have po := pOrd (by exact lt_of_not_ge simple)
  have strict : p=0 ∨ ord x j<ord x p-1 := po.imp_right (by
    change σ+e-2*low≤_ → _
    have hs : 0<σ := by unfold σ; omega
    rcases ec with h|⟨h,c⟩
    · omega
    · rcases c with h|h <;> omega)
  have alpha := square_polar_leading_order x an qn jn line flatA Md Md0 ca strict
  have b := flat_middle_order x an bn qn Mn jn On line ab fh flatJ flatQ
    (σ+e-2*low) (2*(e-low)) cb po
  rw [me] at b
  let b₁ := 2*(e-low)-2*e-ord x j+ord x a+ord x q
  let b₂ := ord x f+(σ+e-2*low)-e-ord x j-1
  change min b₁ b₂≤2*ord x O at b
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have e0 : 0≤e := by rcases ec with h|h <;> omega
  have fo := ratio_controls_coefficient_order x qn On Mn ln qRatio fRatio fn (me.symm ▸ e0) lam0
  rcases le_total b₁ b₂ with h|h
  · rw [min_eq_left h] at b
    unfold b₁ at b
    unfold σ at simple
    omega
  · rw [min_eq_right h] at b
    unfold b₂ at b
    by_cases L0 : 0≤ord x ratio
    · have z := fo.1 L0
      change ord x O+2*low≥2*σ
      have ss : σ≥low+1 := by omega
      unfold σ at b ss ⊢
      omega
    · have z := fo.2 (lt_of_not_ge L0)
      rw [z] at b
      change 2*σ≤ord x O+2*low
      unfold σ at b ⊢
      omega

/-- The three translated contact orders give the polar denominator charge
and the lower order used for the p-row derivative. -/
theorem flat_wronskian_contact_thresholds (x : F) {q p M j v : E}
    (qn : q≠0) (Mn : M≠0) (jn : j≠0) (line : q*v+p=M*j)
    (e low : ℤ) (me : ord x M=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
    (q0 : 0≤ord x q) (pole : ord x j<0)
    (p1 : p=0 ∨ e-low≤ord x p)
    (rows : v≠0 → ord x v≤0 →
      (e-low≤2*ord x q+ord x v) ∧ (p=0 ∨ 3*(e-low)≤2*ord x p+ord x v)) :
    -ord x j≤ord x q+low ∧
      (-ord x j>low → p=0 ∨ -ord x j+e-2*low≤ord x p) := by
  by_cases simple : -ord x j≤low
  · exact ⟨by omega,fun z => (not_lt_of_ge simple z).elim⟩
  have d : p=0 ∨ ord x M+ord x j<ord x p := p1.imp_right (by rw [me]; omega)
  obtain ⟨vn,vo⟩ := polar_line_order x qn Mn jn line d
  rw [me] at vo
  have nonpos : ord x v≤0 := by
    rcases ec with z|⟨z,c⟩
    · omega
    · rcases c with z|z <;> omega
  obtain ⟨qv,pv⟩ := rows vn nonpos
  have qbound : -ord x j≤ord x q+low := by omega
  exact ⟨qbound,fun _ => pv.imp_right (by omega)⟩

theorem flat_odd_order_nonnegative (x : F) {f O : E} (fn : f≠0) (On : O≠0)
    (fD : rationalDerivative f=O^2) (flat : rationalDerivative O=0)
    (lower : -1≤ord x f) : 0≤ord x O := by
  have h := rational_derivative_lower_of_bound x fn (fD.symm ▸ pow_ne_zero _ On) (-1) lower
  rw [fD,ord_pow x On] at h
  change -1-(-1:ℤ)%2≤2*ord x O at h
  by_contra! pole
  have oe : ord x O= -1 := by omega
  have ordOdd : ord x O%2=1 := by rw [oe]; decide
  exact (rational_derivative_odd_order x On ordOdd).1 flat

theorem flat_odd_order_two (x : F) {f O : E} (fn : f≠0) (On : O≠0)
    (fD : rationalDerivative f=O^2) (flat : rationalDerivative O=0)
    (lower : 2≤ord x f) : 2≤ord x O := by
  have h := rational_derivative_lower_of_bound x fn (fD.symm ▸ pow_ne_zero _ On) 2 lower
  rw [fD,ord_pow x On] at h
  change 2-(2:ℤ)%2≤2*ord x O at h
  by_contra! low
  have oe : ord x O=1 := by omega
  have ordOdd : ord x O%2=1 := by rw [oe]; decide
  exact (rational_derivative_odd_order x On ordOdd).1 flat

private theorem square_polar_leading_order_two (x : F) {a q py M J V : E}
    (an : a≠0) (qn : q≠0) (jn : J≠0)
    (line : q*V+py=M*J) (flat : rationalDerivative (a*J/q)=0)
    (mdn : rationalDerivative M≠0) (mdUnit : ord x (rationalDerivative M)=0)
    (contact : rationalDerivative (a*V)=0 ∨ 2≤ord x (rationalDerivative (a*V)))
    (higher : py=0 ∨ ord x J<ord x py-1) :
    2≤ord x a+ord x J-ord x q := by
  let w := a*J/q
  have wn : w≠0 := div_ne_zero (mul_ne_zero an jn) qn
  have eq : a*V=a*py/q+M*w := by
    have rel : q*V=M*J+py := by rw [←line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    unfold w
    rw [←mul_div_assoc M (a*J) q,←add_div,eq_div_iff qn]
    linear_combination a*rel
  have ed : rationalDerivative (a*V)=rationalDerivative (a*py/q)+rationalDerivative M*w := by
    rw [eq,rationalDerivative_add,rationalDerivative_mul,show rationalDerivative w=0 from flat,
      mul_zero,add_zero]
  have zon := mul_ne_zero mdn wn
  have zo : ord x (rationalDerivative M*w)=ord x a+ord x J-ord x q := by
    rw [ord_mul x mdn wn,mdUnit,zero_add]
    unfold w
    rw [ord_div x (mul_ne_zero an jn) qn,ord_mul x an jn]
  by_cases h : rationalDerivative (a*py/q)=0
  · rw [ed,h,zero_add] at contact
    simpa only [zo] using contact.resolve_left zon
  have pn : py≠0 := fun z => h (by rw [z,mul_zero,zero_div,general_derivative_zero])
  have d := rational_derivative_lower_order x (div_ne_zero (mul_ne_zero an pn) qn) h
  rw [ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn] at d
  have strict : ord x (rationalDerivative M*w)<ord x (rationalDerivative (a*py/q)) := by
    have hp := higher.resolve_left pn
    omega
  obtain ⟨nz,ordEq⟩ := ord_add_of_lt x zon h strict
  rw [add_comm,←ed] at nz ordEq
  have hc := contact.resolve_left nz
  omega

theorem flat_wronskian_pole_charge_three (x : F) {a b q p M j v f O ratio lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0) (ln : lam≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatA : rationalDerivative (a*j/q)=0)
    (flatQ : rationalDerivative q=0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0) (lam0 : ord x lam=0)
    (me : ord x M=1) (b2 : 2≤ord x b) (jp : ord x j<0)
    (θb : -ord x j≤ord x q)
    (ca : rationalDerivative (a*v)=0 ∨ 2≤ord x (rationalDerivative (a*v)))
    (cb : rationalDerivative (b*v)=0 ∨ 4≤ord x (rationalDerivative (b*v)))
    (pOrd : p=0 ∨ -ord x j+1≤ord x p) :
    2*(-ord x j)+2≤ord x O := by
  let σ := -ord x j
  have strict : p=0 ∨ ord x j<ord x p-1 := pOrd.imp_right (by omega)
  have alpha := square_polar_leading_order_two x an qn jn line flatA Md Md0 ca strict
  have b := flat_middle_order x an bn qn Mn jn On line ab fh flatJ flatQ (σ+1) 4 cb pOrd
  rw [me] at b
  let b₁ := 4-2-ord x j+ord x a+ord x q
  let b₂ := ord x f+(σ+1)-1-ord x j-1
  change min b₁ b₂≤2*ord x O at b
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have cmp := congrArg (ord x) ab
  rw [ord_mul x an bn,ord_mul x Mn fn,me] at cmp
  have fo := ratio_controls_coefficient_order x qn On Mn ln qRatio fRatio fn (by omega) lam0
  rcases le_total b₁ b₂ with h|h
  · rw [min_eq_left h] at b
    unfold b₁ at b
    omega
  · rw [min_eq_right h] at b
    unfold b₂ at b
    by_cases L0 : 0≤ord x ratio
    · have z := fo.1 L0
      unfold σ at b
      omega
    · have z := fo.2 (lt_of_not_ge L0)
      unfold σ at b
      omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

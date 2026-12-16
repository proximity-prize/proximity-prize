import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralPolarMassLocal6407

-- Source unit NativePlaceGeneralTPoleLocal6407.lean
section UnitOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false

-- merged module NativePlaceGeneralQuotientLocal6407
section Merged_NativePlaceGeneralQuotientLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem general_polar_quotient_order (x : F) {q v p M J : E}
    (qn : q≠0) (vn : v≠0) (Mn : M≠0) (line : M*J=q*v+p)
    (dominates : p=0 ∨ ord x q+ord x v< ord x p) :
    J≠0 ∧ ord x J=ord x q+ord x v-ord x M := by
  have qvn := mul_ne_zero qn vn
  have low : q*v+p≠0 ∧ ord x (q*v+p)=ord x q+ord x v := by
    by_cases z : p=0
    · rw [z,add_zero,ord_mul x qn vn]
      exact ⟨qvn,rfl⟩
    have h := dominates.resolve_left z
    rw [←ord_mul x qn vn] at h
    obtain ⟨n,o⟩ := ord_add_of_lt x qvn z h
    exact ⟨n,o.trans (ord_mul x qn vn)⟩
  have Jn : J≠0 := fun e => low.1 (by rw [←line,e,mul_zero])
  have o := low.2
  rw [←line,ord_mul x Mn Jn] at o
  exact ⟨Jn,by omega⟩

theorem general_quotient_at_high_fit (x : F) {q v r M U : E}
    (qn : q≠0) (Mn : M≠0) (Un : U≠0) (M1 : ord x M=1)
    (q0 : 0≤ ord x q) (r2 : r=0 ∨ 2≤ ord x r) (fit : v=0 ∨ 1≤ ord x v)
    (quot : M^2*U=r+q*v^2) : 0≤ ord x U := by
  have qv : q*v^2=0 ∨ 2≤ ord x (q*v^2) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z]
    exact Or.inr (by have h := fit.resolve_left z; omega)
  have h := general_ord_add_lower x (quot ▸ mul_ne_zero (pow_ne_zero _ Mn) Un) r2 qv
  rw [min_self,←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,M1] at h
  omega

theorem general_quotient_at_high_mismatch (x : F) {q v r M U : E}
    (qn : q≠0) (vn : v≠0) (Mn : M≠0) (Un : U≠0) (M1 : ord x M=1)
    (r2 : r=0 ∨ 2≤ ord x r) (quot : M^2*U=r+q*v^2) :
    min 0 (ord x q+2*ord x v-2)≤ ord x U := by
  have qv : q*v^2=0 ∨ ord x q+2*ord x v≤ ord x (q*v^2) := by
    rw [ord_mul x qn (pow_ne_zero _ vn),ord_pow x vn]
    exact Or.inr (by omega)
  have h := general_ord_add_lower x (quot ▸ mul_ne_zero (pow_ne_zero _ Mn) Un) r2 qv
  rw [←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,M1] at h
  rcases le_total (2:ℤ) (ord x q+2*ord x v) with a|a
  · rw [min_eq_left a] at h
    rw [min_eq_left (by omega)]
    omega
  · rw [min_eq_right a] at h
    rw [min_eq_right (by omega)]
    omega

theorem general_companion_pole_off_high (x : F) {p q r v M J k U : E}
    (qn : q≠0) (Mn : M≠0) (Un : U≠0)
    (line : M*J=q*v+p) (quot : M^2*U=r+q*v^2)
    (e : ℤ) (e0 : 0≤ e) (me : ord x M=e)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (km : max 0 (-ord x v)-2*e≤ ord x k) :
    -4*e≤ ord x k+max 0 (-ord x J)+ord x U := by
  let m := max 0 (-ord x v)
  let θ := ord x q
  have m0 : 0≤ m := le_max_left _ _
  have eq0 : ord x q=θ := rfl
  have eU := general_quotient_order x qn Mn Un quot (le_max_right _ _) (Or.inr r0)
  rw [me] at eU
  change min 0 (θ-2*m)-2*e≤ ord x U at eU
  change m-2*e≤ ord x k at km
  have J0 : 0≤ max 0 (-ord x J) := le_max_left _ _
  by_cases case : θ< m
  · have pos : 0< m := lt_of_le_of_lt q0 case
    have vo : ord x v= -m := by
      unfold m at pos ⊢
      have neg : ord x v<0 := by
        by_contra! h
        rw [max_eq_left (by omega)] at pos
        omega
      rw [max_eq_right (by omega),neg_neg]
    have vn : v≠0 := fun z => by rw [z,general_ord_zero] at vo; omega
    have j := (general_polar_quotient_order x qn vn Mn line (Or.inr (by rw [eq0,vo]; omega))).2
    rw [me,eq0,vo] at j
    rw [max_eq_right (by omega)] at J0 ⊢
    rw [min_eq_right (by omega)] at eU
    omega
  · rcases le_total (0:ℤ) (θ-2*m) with g|g
    · rw [min_eq_left g] at eU
      omega
    · rw [min_eq_right g] at eU
      omega

theorem general_companion_pole_off_high_neg_J (x : F) {p q r v M J k U : E}
    (qn : q≠0) (Mn : M≠0) (Un : U≠0)
    (line : M*J=q*v+p) (quot : M^2*U=r+q*v^2)
    (me : ord x M=1)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (km : max 0 (-ord x v)-2≤ ord x k)
    (jneg : ord x J<0) :
    -3≤ ord x k+(-ord x J)+ord x U := by
  let m := max 0 (-ord x v)
  let θ := ord x q
  have m0 : 0≤ m := le_max_left _ _
  have eq0 : ord x q=θ := rfl
  have eU := general_quotient_order x qn Mn Un quot (le_max_right _ _) (Or.inr r0)
  rw [me] at eU
  change min 0 (θ-2*m)-2≤ ord x U at eU
  change m-2≤ ord x k at km
  by_cases case : θ< m
  · have pos : 0< m := lt_of_le_of_lt q0 case
    have vo : ord x v= -m := by
      unfold m at pos ⊢
      have neg : ord x v<0 := by
        by_contra! h
        rw [max_eq_left (by omega)] at pos
        omega
      rw [max_eq_right (by omega),neg_neg]
    have vn : v≠0 := fun z => by rw [z,general_ord_zero] at vo; omega
    have j := (general_polar_quotient_order x qn vn Mn line (Or.inr (by rw [eq0,vo]; omega))).2
    rw [me,eq0,vo] at j
    rw [min_eq_right (by omega)] at eU
    omega
  · rcases le_total (0:ℤ) (θ-2*m) with g|g
    · rw [min_eq_left g] at eU
      omega
    · rw [min_eq_right g] at eU
      omega

theorem general_companion_pole_high (x : F) {p q r V M J k U : E}
    (qn : q≠0) (Mn : M≠0) (Un : U≠0)
    (line : M*J=q*V+p) (quot : M^2*U=r+q*V^2) (M1 : ord x M=1)
    (q0 : 0≤ ord x q) (r2 : r=0 ∨ 2≤ ord x r) (k0 : 0≤ ord x k)
    (mixed : V≠0 → ord x V≤0 → (p=0 ∨ 3≤2*ord x p+ord x V) ∧ 1-ord x V≤ ord x k) :
    0≤ ord x k+max 0 (-ord x J)+ord x U := by
  have J0 : 0≤ max 0 (-ord x J) := le_max_left _ _
  by_cases fit : V=0 ∨ 1≤ ord x V
  · have U0 := general_quotient_at_high_fit x qn Mn Un M1 q0 r2 fit quot
    omega
  have vn : V≠0 := fun z => fit (Or.inl z)
  have vo : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
  obtain ⟨pp,kk⟩ := mixed vn vo
  have oo := general_quotient_at_high_mismatch x qn vn Mn Un M1 r2 quot
  by_cases h : ord x q+ord x V≤0
  · have j := (general_polar_quotient_order x qn vn Mn line (pp.imp_right (by omega))).2
    rw [M1] at j
    rw [max_eq_right (by omega)]
    rw [min_eq_right (by omega)] at oo
    omega
  · rcases le_total (0:ℤ) (ord x q+2*ord x V-2) with e|e
    · rw [min_eq_left e] at oo
      omega
    · rw [min_eq_right e] at oo
      omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralQuotientLocal6407

-- merged module NativePlaceGeneralTPoleLocal6407
section Merged_NativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6300

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem sum_three_lower (x : F) {u v w : E} {s : ℤ} (nz : u+v+w≠0)
    (a : u=0 ∨ s≤ ord x u) (b : v=0 ∨ s≤ ord x v) (c : w=0 ∨ s≤ ord x w) :
    s≤ ord x (u+v+w) := by
  by_cases e : u+v=0
  · rw [e,zero_add] at nz ⊢
    exact c.resolve_left nz
  have h := general_ord_add_lower x e a b
  rw [min_self] at h
  simpa only [min_self] using general_ord_add_lower x nz (Or.inr h) c

/-- The normalized quartic has at most one order of cancellation after
division by the fourth power of T, by the unit derivative of the locator. -/
theorem general_quartic_T_upper_order (x : F) {a H M R T : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0)
    (Md : rationalDerivative M≠0) (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) :
    H≠0 ∧ ord x H-ord x a≤3*ord x M+4*ord x T+1 := by
  let W := (R/T)^4+M
  have wD : rationalDerivative W=rationalDerivative M := by
    unfold W
    rw [rationalDerivative_add,rationalDerivative_fourth,zero_add]
  have wDn : rationalDerivative W≠0 := wD.symm ▸ Md
  have wn : W≠0 := fun z => wDn (by rw [z,general_derivative_zero])
  have upper : ord x W≤1 := by
    by_contra! h
    have b := rational_derivative_lower_of_bound x wn wDn 2 (by omega)
    rw [wD,unit] at b
    omega
  have form : H/a=M^3*T^4*W := by
    rw [normal]
    unfold W
    rw [div_pow,mul_add,mul_assoc (M^3),mul_comm (T^4),div_mul_cancel₀ _ (pow_ne_zero _ Tn)]
    ring
  have hN : H≠0 := fun z => (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Tn)) wn)
    (by rw [←form,z,zero_div])
  have o := congrArg (ord x) form
  rw [ord_div x hN an,ord_mul x (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Tn)) wn,
    ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Tn),ord_pow x Mn,ord_pow x Tn] at o
  exact ⟨hN,by omega⟩

private theorem quartic_lower_at_plane (x : F) {a b c v H : E}
    (an : a≠0) (Hn : H≠0) (Hform : H=a*v^4+b*v^2+c)
    (b0 : 0≤ ord x b) (c0 : 0≤ ord x c) :
    let m := max 0 (-ord x v)
    min (ord x a-4*m) (-2*m)≤ ord x H := by
  let m := max 0 (-ord x v)
  let s := min (ord x a-4*m) (-2*m)
  have m0 : 0≤ m := le_max_left _ _
  have vBound : -ord x v≤ m := le_max_right _ _
  have aV : a*v^4=0 ∨ s≤ ord x (a*v^4) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
    have h : s≤ ord x a-4*m := min_le_left _ _
    exact Or.inr (by omega)
  have bV : b*v^2=0 ∨ s≤ ord x (b*v^2) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    by_cases zb : b=0
    · exact Or.inl (by rw [zb,zero_mul])
    rw [ord_mul x zb (pow_ne_zero _ z),ord_pow x z]
    have h : s≤-2*m := min_le_right _ _
    exact Or.inr (by omega)
  have cB : c=0 ∨ s≤ ord x c := by
    have h : s≤-2*m := min_le_right _ _
    exact Or.inr (by omega)
  change s≤ ord x H
  rw [Hform]
  exact sum_three_lower x (Hform ▸ Hn) aV bV cB

theorem general_T_pole_off_high (x : F) {a b c v H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*v^4+b*v^2+c)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c0 : 0≤ ord x c)
    (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e)
    (kmin : max 0 (-ord x v)-2*e≤ ord x k) :
    2*max 0 (-ord x T)≤2*ord x k+ord x a+6*e := by
  let m := max 0 (-ord x v)
  have m0 : 0≤ m := le_max_left _ _
  change m-2*e≤ ord x k at kmin
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have loc := quartic_lower_at_plane x an Hn Hform b0 c0
  change min (ord x a-4*m) (-2*m)≤ ord x H at loc
  by_cases pole : ord x T<0
  · rw [max_eq_right (by omega)]
    rcases le_total (ord x a-4*m) (-2*m) with low|low
    · rw [min_eq_left low] at loc
      rcases e01 with rfl|rfl <;> omega
    · rw [min_eq_right low] at loc
      rcases e01 with rfl|rfl <;> omega
  · rw [max_eq_left (by omega),mul_zero]
    rcases e01 with rfl|rfl <;> omega

theorem general_T_pole_high (x : F) {a b c V H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*V^4+b*V^2+c)
    (a0 : 0≤ ord x a) (b1 : 1≤ ord x b) (c3 : c=0 ∨ 3≤ ord x c)
    (me : ord x M=1) (k0 : 0≤ ord x k)
    (km : V≠0 → ord x V≤0 → 1-ord x V≤ ord x k) :
    2*max 0 (-ord x T)≤2*ord x k+ord x a := by
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have c0 : 0≤ ord x c := by
    rcases c3 with z|z
    · rw [z,general_ord_zero]
    · omega
  by_cases tp : ord x T<0
  · rw [max_eq_right (by omega)]
    by_cases fit : V=0 ∨ 1≤ ord x V
    · have aV : a*V^4=0 ∨ 3≤ ord x (a*V^4) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
        rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have bn : b≠0 := fun z => by rw [z,general_ord_zero] at b1; omega
      have bV : b*V^2=0 ∨ 3≤ ord x (b*V^2) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
        rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have o := sum_three_lower x (Hform ▸ Hn) aV bV c3
      rw [←Hform] at o
      omega
    · have Vn : V≠0 := fun z => fit (Or.inl z)
      have v0 : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
      have loc := quartic_lower_at_plane x an Hn Hform (by omega) c0
      dsimp only at loc
      rw [max_eq_right (by omega)] at loc
      have ks := km Vn v0
      rcases le_total (ord x a-4*(-ord x V)) (-2*(-ord x V)) with low|low
      · rw [min_eq_left low] at loc
        omega
      · rw [min_eq_right low] at loc
        omega
  · rw [max_eq_left (by omega),mul_zero]
    omega

theorem general_T_pole_off_high_tight (x : F) {a b c v H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*v^4+b*v^2+c)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c0 : 0≤ ord x c)
    (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e)
    (kmin : max 0 (-ord x v)-2*e≤ ord x k) :
    3*max 0 (-ord x T)≤3*ord x k+ord x a+9*e := by
  let m := max 0 (-ord x v)
  have m0 : 0≤ m := le_max_left _ _
  change m-2*e≤ ord x k at kmin
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have loc := quartic_lower_at_plane x an Hn Hform b0 c0
  change min (ord x a-4*m) (-2*m)≤ ord x H at loc
  by_cases pole : ord x T<0
  · rw [max_eq_right (by omega)]
    rcases le_total (ord x a-4*m) (-2*m) with low|low
    · rw [min_eq_left low] at loc
      rcases e01 with rfl|rfl <;> omega
    · rw [min_eq_right low] at loc
      rcases e01 with rfl|rfl <;> omega
  · rw [max_eq_left (by omega),mul_zero]
    rcases e01 with rfl|rfl <;> omega

theorem general_T_pole_high_tight (x : F) {a b c V H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*V^4+b*V^2+c)
    (a0 : 0≤ ord x a) (b1 : 1≤ ord x b) (c3 : c=0 ∨ 3≤ ord x c)
    (me : ord x M=1) (k0 : 0≤ ord x k)
    (km : V≠0 → ord x V≤0 → 1-ord x V≤ ord x k) :
    3*max 0 (-ord x T)≤3*ord x k+ord x a := by
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have c0 : 0≤ ord x c := by
    rcases c3 with z|z
    · rw [z,general_ord_zero]
    · omega
  by_cases tp : ord x T<0
  · rw [max_eq_right (by omega)]
    by_cases fit : V=0 ∨ 1≤ ord x V
    · have aV : a*V^4=0 ∨ 3≤ ord x (a*V^4) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
        rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have bn : b≠0 := fun z => by rw [z,general_ord_zero] at b1; omega
      have bV : b*V^2=0 ∨ 3≤ ord x (b*V^2) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
        rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have o := sum_three_lower x (Hform ▸ Hn) aV bV c3
      rw [←Hform] at o
      omega
    · have Vn : V≠0 := fun z => fit (Or.inl z)
      have v0 : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
      have loc := quartic_lower_at_plane x an Hn Hform (by omega) c0
      dsimp only at loc
      rw [max_eq_right (by omega)] at loc
      have ks := km Vn v0
      rcases le_total (ord x a-4*(-ord x V)) (-2*(-ord x V)) with low|low
      · rw [min_eq_left low] at loc
        omega
      · rw [min_eq_right low] at loc
        omega
  · rw [max_eq_left (by omega),mul_zero]
    omega

theorem general_companion_T_poles_off_high (x : F) {a b c p q r v H M J k U R T : E}
    (an : a≠0) (qn : q≠0) (Mn : M≠0) (Tn : T≠0) (Un : U≠0)
    (Md : rationalDerivative M≠0) (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*v^4+b*v^2+c)
    (line : M*J=q*v+p) (quot : M^2*U=r+q*v^2)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c0 : 0≤ ord x c)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e)
    (kmin : max 0 (-ord x v)-2*ord x M≤ ord x k) :
    -4*e≤ ord x k+max 0 (-ord x J)+ord x U ∧
    2*max 0 (-ord x T)≤2*ord x k+ord x a+6*e := by
  rw [me] at kmin
  have nn : 0≤ e := by rcases e01 with h|h <;> omega
  exact ⟨general_companion_pole_off_high x qn Mn Un line quot e nn me p0 q0 r0 kmin,
    general_T_pole_off_high x an Mn Tn Md unit normal Hform a0 b0 c0 e e01 me kmin⟩

theorem general_companion_T_poles_off_high_tight (x : F) {a b c p q r v H M J k U R T : E}
    (an : a≠0) (qn : q≠0) (Mn : M≠0) (Tn : T≠0) (Un : U≠0)
    (Md : rationalDerivative M≠0) (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*v^4+b*v^2+c)
    (line : M*J=q*v+p) (quot : M^2*U=r+q*v^2)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c0 : 0≤ ord x c)
    (p0 : 0≤ ord x p) (q0 : 0≤ ord x q) (r0 : 0≤ ord x r)
    (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e)
    (kmin : max 0 (-ord x v)-2*ord x M≤ ord x k) :
    -4*e≤ ord x k+max 0 (-ord x J)+ord x U ∧
    3*max 0 (-ord x T)≤3*ord x k+ord x a+9*e := by
  rw [me] at kmin
  have nn : 0≤ e := by rcases e01 with h|h <;> omega
  exact ⟨general_companion_pole_off_high x qn Mn Un line quot e nn me p0 q0 r0 kmin,
    general_T_pole_off_high_tight x an Mn Tn Md unit normal Hform a0 b0 c0 e e01 me kmin⟩

theorem general_T_pole_off_high_no_a (x : F) {a b c v H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*v^4+b*v^2+c)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c0 : 0≤ ord x c)
    (e : ℤ) (e01 : e=0 ∨ e=1) (me : ord x M=e)
    (kmin : max 0 (-ord x v)-2*e≤ ord x k)
    (ka : ord x a/2-2*e≤ ord x k) :
    max 0 (-ord x T)≤ ord x k+3*e := by
  let m := max 0 (-ord x v)
  have m0 : 0≤ m := le_max_left _ _
  change m-2*e≤ ord x k at kmin
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have loc := quartic_lower_at_plane x an Hn Hform b0 c0
  change min (ord x a-4*m) (-2*m)≤ ord x H at loc
  by_cases pole : ord x T<0
  · rw [max_eq_right (by omega)]
    rcases le_total (ord x a-4*m) (-2*m) with low|low
    · rw [min_eq_left low] at loc
      rcases e01 with rfl|rfl <;> omega
    · rw [min_eq_right low] at loc
      rcases e01 with rfl|rfl <;> omega
  · rw [max_eq_left (by omega)]
    rcases e01 with rfl|rfl <;> omega

theorem general_T_pole_high_no_a (x : F) {a b c V H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*V^4+b*V^2+c)
    (a0 : 0≤ ord x a) (b1 : 1≤ ord x b) (c3 : c=0 ∨ 3≤ ord x c)
    (me : ord x M=1) (k0 : 0≤ ord x k)
    (km : V≠0 → ord x V≤0 → 1-ord x V≤ ord x k)
    (ka : (ord x a+1)/2≤ ord x k) :
    max 0 (-ord x T)≤ ord x k := by
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have c0 : 0≤ ord x c := by
    rcases c3 with z|z
    · rw [z,general_ord_zero]
    · omega
  by_cases tp : ord x T<0
  · rw [max_eq_right (by omega)]
    by_cases fit : V=0 ∨ 1≤ ord x V
    · have aV : a*V^4=0 ∨ 3≤ ord x (a*V^4) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
        rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have bn : b≠0 := fun z => by rw [z,general_ord_zero] at b1; omega
      have bV : b*V^2=0 ∨ 3≤ ord x (b*V^2) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
        rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have o := sum_three_lower x (Hform ▸ Hn) aV bV c3
      rw [←Hform] at o
      omega
    · have Vn : V≠0 := fun z => fit (Or.inl z)
      have v0 : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
      have loc := quartic_lower_at_plane x an Hn Hform (by omega) c0
      dsimp only at loc
      rw [max_eq_right (by omega)] at loc
      have ks := km Vn v0
      rcases le_total (ord x a-4*(-ord x V)) (-2*(-ord x V)) with low|low
      · rw [min_eq_left low] at loc
        omega
      · rw [min_eq_right low] at loc
        omega
  · rw [max_eq_left (by omega)]
    omega

theorem general_T_pole_high_no_a_three (x : F) {a b c V H M R T k : E}
    (an : a≠0) (Mn : M≠0) (Tn : T≠0) (Md : rationalDerivative M≠0)
    (unit : ord x (rationalDerivative M)=0)
    (normal : H/a=M^3*R^4+M^4*T^4) (Hform : H=a*V^4+b*V^2+c)
    (a1 : 1≤ ord x a) (b3 : 3≤ ord x b) (c5 : c=0 ∨ 5≤ ord x c)
    (me : ord x M=1) (k4 : 4≤ ord x k)
    (km : V≠0 → ord x V≤0 → 5-ord x V≤ ord x k)
    (ka : (ord x a+3)/2+2≤ ord x k) :
    max 0 (-ord x T)≤ ord x k-4 := by
  obtain ⟨Hn,cap⟩ := general_quartic_T_upper_order x an Mn Tn Md unit normal
  rw [me] at cap
  have bn : b≠0 := fun z => by rw [z,general_ord_zero] at b3; omega
  by_cases tp : ord x T<0
  · rw [max_eq_right (by omega)]
    by_cases fit : V=0 ∨ 1≤ ord x V
    · have aV : a*V^4=0 ∨ 5≤ ord x (a*V^4) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
        rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have bV : b*V^2=0 ∨ 5≤ ord x (b*V^2) := by
        by_cases z : V=0
        · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
        rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
        exact Or.inr (by have v := fit.resolve_left z; omega)
      have o := sum_three_lower x (Hform ▸ Hn) aV bV c5
      rw [←Hform] at o
      omega
    · have Vn : V≠0 := fun z => fit (Or.inl z)
      have v0 : ord x V≤0 := by by_contra! h; exact fit (Or.inr (by omega))
      let s := min (ord x a+4*ord x V) (3+2*ord x V)
      have aV : a*V^4=0 ∨ s≤ ord x (a*V^4) := by
        rw [ord_mul x an (pow_ne_zero _ Vn),ord_pow x Vn]
        have hs : s≤ ord x a+4*ord x V := min_le_left _ _
        exact Or.inr (by omega)
      have bV : b*V^2=0 ∨ s≤ ord x (b*V^2) := by
        rw [ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn]
        have hs : s≤3+2*ord x V := min_le_right _ _
        exact Or.inr (by omega)
      have cB : c=0 ∨ s≤ ord x c :=
        c5.imp_right (fun hc => by
          have hs : s≤3+2*ord x V := min_le_right _ _
          omega)
      have loc : s≤ ord x H := by
        rw [Hform]
        exact sum_three_lower x (Hform ▸ Hn) aV bV cB
      have ks := km Vn v0
      rcases le_total (ord x a+4*ord x V) (3+2*ord x V) with low|low
      · have hs : s=ord x a+4*ord x V := min_eq_left low
        rw [hs] at loc
        omega
      · have hs : s=3+2*ord x V := min_eq_right low
        rw [hs] at loc
        omega
  · rw [max_eq_left (by omega)]
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralTPoleLocal6407
end UnitOfNativePlaceGeneralTPoleLocal6407

-- Source unit NativePlaceGeneralPolarMass6407.lean
section UnitOfNativePlaceGeneralPolarMass6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

noncomputable def nativePolarQuotient {D : KerD45Data} (S : KerD45Syzygy D) (p q : K[X]) : E :=
  (planeMap q*planeValue S+planeMap p)/planeMap Ndom

noncomputable def nativePolarDenDegree {D : KerD45Data} (S : KerD45Syzygy D) (p q : K[X]) : ℕ :=
  (ratModel (ext (nativePolarQuotient S p q))).denom.natDegree

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_polar_mass_site {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) (x : L) :
    2*max 0 (-ord x (ext (nativePolarQuotient S p q)))≤
      ord x (ext (nativeDeterminantValue p q r))+4*squarePolarAllowance D x := by
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let R := ext (planeMap r)
  let M := ext (planeMap Ndom)
  let J := ext (nativePolarQuotient S p q)
  let v := ext (planeValue S)
  let k := ext (nativeDeterminantValue p q r)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have Mne : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have kn : k≠0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero S p q r p2 q2 r2)
  have line : M*J=Q*v+P := by
    have h : planeMap Ndom*nativePolarQuotient S p q=planeMap q*planeValue S+planeMap p := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
  have det : M^2*k=P^2+Q*R := by
    have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=
        (planeMap p)^2+planeMap q*planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
  have P0 : 0≤ ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have R0 : 0≤ ord x R := by dsimp only [R]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have Rv : 0≤ ord x (R^2*v) := polynomial_product_regular S 1 0 r r2 x
  change 2*max 0 (-ord x J)≤ ord x k+4*squarePolarAllowance D x
  have off (e : ℤ) (e0 : 0≤ e) (me : ord x M=e) (p : squarePolarAllowance D x=e) :
      2*max 0 (-ord x J)≤ ord x k+4*squarePolarAllowance D x := by
    rw [p]
    exact general_polar_mass_off_high x Qn Mne kn line det e e0 me P0 Q0 R0 Pv Qv Rv
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have Mo : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤ D.k i
    · have al : squarePolarAllowance D x=0 := by
        unfold squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨n,h,eq⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain n)=x at eq
        have ni := BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
        have t := (Finset.mem_filter.mp h).2
        rw [ni] at t
        omega
      let y := C (D.y i)
      let V := ext (planeValue S+planeMap y)
      let P₀ := ext (planeMap (p+q*y))
      let R₀ := ext (planeMap (r+q*y^2))
      have Ve : V=v+ext (planeMap y) := by simp only [V,v,map_add]
      have Pe : P₀=P+Q*ext (planeMap y) := by simp only [P₀,P,Q,map_add,map_mul]
      have Re : R₀=R+Q*(ext (planeMap y))^2 := by simp only [R₀,R,Q,map_add,map_mul,map_pow]
      obtain ⟨e₁,e₂,_⟩ := translated_sums Q P R v (ext (planeMap y))
      have line' : M*J=Q*V+P₀ := by rw [Ve,Pe,e₁]; exact line
      have det' : M^2*k=P₀^2+Q*R₀ := by rw [Pe,Re,e₂]; exact det
      have P1 : P₀=0 ∨ 1≤ ord x P₀ := by
        rw [ix]
        apply extended_order_at_least _ _ 1
        have d := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact d.imp (by intro z; rw [z,map_zero]) (by intro z; rw [ord_algebraMap]; exact_mod_cast z)
      obtain ⟨R2,mixed⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      have h := general_polar_mass_high x Qn Mne kn line' det' Mo Q0 P1 R2 mixed
      rw [al,mul_zero,add_zero]
      exact h
    · have al : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off 1 (by decide) Mo al
  · have Mo := square_polar_order_locator_exterior x loc
    have al : squarePolarAllowance D x=0 := by
      unfold squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨n,_,eq⟩ := Finset.mem_map.mp h
      exact loc ⟨n,eq.symm⟩
    exact off 0 (by decide) Mo al

theorem native_polar_mass_signed_degree {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : K[X]) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (cap : ∀ i,D.k i≤3) :
    2*(nativePolarDenDegree S p q:ℤ)≤
      spatialDegree (nativeDeterminantValue p q r)+4*((D.n0+D.n1:ℕ):ℤ) := by
  let J := ext (nativePolarQuotient S p q)
  let k := ext (nativeDeterminantValue p q r)
  let A := (ratModel J).denom.roots.toFinset
  let B := (ratModel k).num.roots.toFinset
  let C := (ratModel k).denom.roots.toFinset
  let U := A∪(B∪C)
  have row (x : L) (_ : x∈U) : 2*((-ord x J).toNat:ℤ)≤ ord x k+4*squarePolarAllowance D x := by
    have h := native_polar_mass_site S p q r bn qn p2 q2 r2 cap x
    change 2*max 0 (-ord x J)≤ ord x k+4*squarePolarAllowance D x at h
    omega
  have sum := Finset.sum_le_sum row
  have n : (ratModel J).denom.roots.toFinset⊆U := Finset.subset_union_left
  have b : (ratModel k).num.roots.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_right
  have c : (ratModel k).denom.roots.toFinset⊆U := Finset.subset_union_right.trans Finset.subset_union_right
  rw [←Finset.mul_sum,←Nat.cast_sum,sum_neg_ord_eq_denom_degree J U n,Finset.sum_add_distrib,
    sum_ord_eq_intDegree k U b c,←Finset.mul_sum] at sum
  have g := sum_allowance_le D U
  rw [←spatialDegree_extend jK _ (native_determinant_nonzero S p q r p2 q2 r2)]
  change 2*((ratModel J).denom.natDegree:ℤ)≤(ratModel k).intDegree+4*((D.n0+D.n1:ℕ):ℤ)
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralPolarMass6407

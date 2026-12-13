import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree

omit [CharP F 2] [PerfectRing F 2] in
theorem cap_add {u v : E} {m : ℤ}
    (a : u ≠ 0 → deg u ≤ m) (b : v ≠ 0 → deg v ≤ m) (n : u+v ≠ 0) :
    deg (u+v) ≤ m := by
  by_cases un : u = 0
  · rw [un,zero_add] at n ⊢
    exact b n
  by_cases vn : v = 0
  · rw [vn,add_zero] at n ⊢
    exact a n
  exact (spatialDegree_add_le n).trans (max_le (a un) (b vn))

omit [PerfectRing F 2] in
private theorem source_lower (g M m l : E) (k : ℕ)
    (split : M = l + (m^k)^4) :
    (g + m^k)^4 = (g^4 + M) + l := by
  rw [show (g+m^k)^4=g^4+(m^k)^4 from add_pow_char_pow _ _ 2 2,split]
  rw [add_assoc,add_comm l,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem g_degree {g M m l : E} {s : ℤ} (s0 : 0 ≤ s)
    (small : deg l < 8) (split : M = l + m^8) (source : deg (g^4+M) ≤ s)
    (n : ∂ g ≠ 0) : 4 * deg (∂ g) ≤ s := by
  let v := g + m^2
  have v4 : v^4 = (g^4+M)+l := source_lower g M m l 2 (by rw [split,←pow_mul])
  have d : ∂ v = ∂ g := by unfold v; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have vn : v ≠ 0 := by
    intro h
    apply n
    rw [←d,h]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have le := spatialDegree_add_le (v4 ▸ pow_ne_zero 4 vn)
  rw [←v4,spatialDegree_pow vn] at le
  have c := rational_derivative_spatial_degree_le v (d ▸ n)
  rw [d] at c
  omega


/-- Differentiating the high fourth-power part of the locator leaves only the
low residual in R + ν T and the low derivative of ν. -/
theorem product_degree (R T ν : E) (n : ℤ) (tn : T ≠ 0)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0)
    (td : 4*deg T ≤ n)
    (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (nz : ∂ (R*T) ≠ 0) :
    2*deg (∂ (R*T)) ≤ n := by
  have form : ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2 := by
    have h : R*T = (R+ν*T)*T + ν*T^2 := by
      linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
    rw [h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
  rw [form] at nz ⊢
  suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2) ≤ n/2 by omega
  refine cap_add ?_ ?_ nz
  · intro dn
    have vn : R+ν*T ≠ 0 := by
      intro e
      apply dn
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [e,zero_mul]; simp⟩
    have hd := rational_derivative_spatial_degree_le _ dn
    rw [spatialDegree_mul vn tn] at hd
    have cap := rd.resolve_left vn
    omega
  · intro z
    have dn := left_ne_zero_of_mul z
    rw [spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
    have low := dν dn
    omega

/-- Differentiating the high fourth-power part of the locator leaves only the
low residual in R + ν T and the low derivative of ν. -/
theorem product_degree39 (R T ν : E) (n : ℤ) (tn : T ≠ 0)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0)
    (td : 4*deg T ≤ n)
    (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (nz : ∂ (R*T) ≠ 0) :
    2*deg (∂ (R*T)) ≤ n/2+2*deg T := by
  have form : ∂ (R*T) = ∂ ((R+ν*T)*T) + ∂ ν*T^2 := by
    have h : R*T = (R+ν*T)*T + ν*T^2 := by
      linear_combination -(ν*T^2)*CharTwo.two_eq_zero (R:=E)
    rw [h,rationalDerivative_add,rationalDerivative_mul ν,rationalDerivative_square,mul_zero,add_zero]
  rw [form] at nz ⊢
  suffices deg (∂ ((R+ν*T)*T) + ∂ ν*T^2) ≤ (n/2+2*deg T)/2 by omega
  refine cap_add ?_ ?_ nz
  · intro dn
    have vn : R+ν*T ≠ 0 := by
      intro e
      apply dn
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [e,zero_mul]; simp⟩
    have hd := rational_derivative_spatial_degree_le _ dn
    rw [spatialDegree_mul vn tn] at hd
    have cap := rd.resolve_left vn
    omega
  · intro z
    have dn := left_ne_zero_of_mul z
    rw [spatialDegree_mul dn (pow_ne_zero 2 tn),spatialDegree_pow tn]
    have low := dν dn
    omega

/-- Remove the high Frobenius part of the locator before differentiating
one square root of the quotient. -/
theorem square_degree39 (R T ν U : E) (n : ℤ) (tn : T ≠ 0)
    (td : 4*deg T ≤ n) (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (low : ∃ h : E, deg (ν+h^4) < 4)
    (eq : R/T=U^2) (dn : ∂ U ≠ 0) :
    8*deg (T*∂ U) ≤ n+4*deg T := by
  obtain ⟨h,hh⟩ := low
  let V := U+h^2
  have d : ∂ V = ∂ U := by unfold V; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have vn : V≠0 := by
    intro z
    apply dn
    rw [←d,z]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have low : 2*deg V ≤ max 3 ((n-4*deg T)/4) := by
    have vv : V^2=(R+ν*T)/T+(ν+h^4) := by
      unfold V
      rw [add_pow_char _ _ 2,←pow_mul,add_div,eq,mul_div_cancel_right₀ _ tn]
      rw [add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
    have v2 := pow_ne_zero 2 vn
    have b : deg (V^2) ≤ max 3 ((n-4*deg T)/4) := by
      rw [vv] at v2 ⊢
      refine cap_add ?_ (fun _ => by omega) v2
      intro x
      have xn : R+ν*T ≠ 0 := fun z => x (by rw [z,zero_div])
      rw [spatialDegree_div xn tn]
      have lo := rd.resolve_left xn
      omega
    rw [spatialDegree_pow vn] at b
    exact b
  have d0 := rational_derivative_spatial_degree_le V (d ▸ dn)
  rw [d] at d0
  rw [spatialDegree_mul tn dn]
  omega

inductive Route where
  | product
  | quotient
  | even
  | fourth
  | root41
  | tilt41
  | logarithm

def Route.cap (t : Route) (n u rho : ℤ) : ℤ :=
  match t with
  | .product => n/2
  | .quotient => u
  | .even => n/4
  | .root41 => u+3
  | .tilt41 => n/4
  | .fourth => rho
  | _ => 0

def Route.point (t : Route) (G J W R T v : ℤ) : Prop :=
  match t with
  | .product => R+T-(R+T)%2 ≤ v
  | .quotient => (R+T)%2=0 ∧ G-G%2 ≤ v
  | .even => W%2=0 ∧ (R+T)%2=0 ∧ ∃ U : ℤ, 2*U=R-T ∧ T+U-U%2≤v
  | .fourth => W%2=0 ∧ (R+T)%2=0 ∧ (R-T)%4=0 ∧ v=R ∧ G%4=0 ∧ (W-2*R)%4=0
  | .root41 => W%2=0 ∧ (R-T)%4=0 ∧ G%2=0 ∧ G-G%4 ≤ v
  | .tilt41 => W%2=0 ∧ (R-T)%4=0 ∧ G%4=0 ∧
      ∃ ξ ψ : ℤ, 2*ξ=W-2*R ∧ 2*ψ=G+J-2*R ∧
        T-ψ%2≤v ∧ T+ξ-ξ%2-ψ≤v
  | .logarithm => G%2=0 ∧ W-W%2-J-G ≤ v ∧ -(J%2) ≤ v

theorem flat_order {v : E} (vn : v ≠ 0) (d : ∂ v = 0) (x : F) :
    ord x v % 2 = 0 := by
  by_contra b
  exact (rational_derivative_odd_order x vn (by omega)).1 d

/-- The locator has a high fourth-power part. After peeling it from
the square root of the first quotient, the derivative pays only the low degree. -/
private theorem derivative_root41 {g ν V : E} {u : ℤ}
    (gu : g+ν≠0 → deg (g+ν)≤u) (u0 : 0≤u)
    (low : ∃ h : E, deg (ν+h^4)<4) (ve : g=V^2) (dv : ∂ V≠0) :
    deg ((∂ V)^2)≤u+3 := by
  obtain ⟨h,hh⟩ := low
  let L := V+h^2
  have dl : ∂ L=∂ V := by unfold L; rw [rationalDerivative_add,rationalDerivative_square,add_zero]
  have ln : L≠0 := by
    intro z; apply dv; rw [←dl,z]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have form : L^2=(g+ν)+(ν+h^4) := by
    unfold L
    rw [add_pow_char _ _ 2,←pow_mul,←ve,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have cap : deg (L^2)≤u+3 := by
    have n := pow_ne_zero 2 ln
    rw [form] at n ⊢
    exact cap_add (fun z => by have := gu z; omega) (fun _ => by omega) n
  have bound := rational_derivative_spatial_degree_le L (dl ▸ dv)
  rw [dl] at bound
  rw [spatialDegree_pow ln] at cap
  rw [spatialDegree_pow dv]
  omega

private theorem fourth_split41 (R T ν g J r w : E) (n u : ℤ)
    (tn : T≠0) (gn : g≠0) (jn : J≠0) (wn : w≠0)
    (rn : R≠0) (r0 : r≠0) (ro : ∀ x : F,ord x r=ord x R)
    (eq : w = r^2+g*J) (low : ∃ h : E, deg (ν+h^4)<4)
    (gu : g+ν≠0 → deg (g+ν)≤u) (u0 : 0≤u)
    (td : 4*deg T≤n) (dg : ∂ g=0) (dw : ∂ w=0)
    (flat : ∀ x : F, (ord x R-ord x T)%4=0) :
    ∃ (t : Route) (v : E), v ≠ 0 ∧ deg v ≤ t.cap (n/2+2*deg T) u (deg R) ∧
      ∀ x : F, t.point (ord x g) (ord x J) (ord x w) (ord x R) (ord x T) (ord x v) := by
  obtain ⟨V,ve⟩ := (rational_derivative_eq_zero_iff_square _).mp dg
  have vn : V≠0 := fun z => gn (by rw [ve,z,zero_pow (by decide)])
  have ov (x : F) : ord x g=2*ord x V := by rw [ve,ord_pow x vn]; rfl
  by_cases dv : ∂ V=0
  · have go (x : F) : ord x g%4=0 := by
      have h := flat_order vn dv x; rw [ov]; omega
    obtain ⟨ζ,ze⟩ := (rational_derivative_eq_zero_iff_square _).mp dw
    have zn : ζ≠0 := fun z => wn (by rw [ze,z,zero_pow (by decide)])
    let ξ := ζ/r
    let ψ := ξ+1
    have xn : ξ≠0 := div_ne_zero zn r0
    have y2 : ψ^2=g*J/r^2 := by
      unfold ψ ξ
      rw [add_pow_char _ _ 2,div_pow,←ze,one_pow,eq,add_div,div_self (pow_ne_zero _ r0)]
      linear_combination CharTwo.two_eq_zero (R:=E)
    have yn : ψ≠0 := fun z => div_ne_zero (mul_ne_zero gn jn) (pow_ne_zero 2 r0)
      (by rw [←y2,z,zero_pow (by decide)])
    have ox (x : F) : 2*ord x ξ=ord x w-2*ord x R := by
      unfold ξ
      rw [ord_div x zn r0,ro,ze,ord_pow x zn]
      change 2*_=2*ord x ζ-2*ord x R
      ring
    have oy (x : F) : 2*ord x ψ=ord x g+ord x J-2*ord x R := by
      have o := congrArg (ord x) y2
      rw [ord_pow x yn,ord_div x (mul_ne_zero gn jn) (pow_ne_zero _ r0),
        ord_mul x gn jn,ord_pow x r0,ro] at o
      exact o
    by_cases dx : ∂ ξ=0
    · refine ⟨.fourth,R,rn,le_rfl,?_⟩
      intro x
      have xo := flat_order xn dx x
      have xl := ox x
      have rt := flat x
      refine ⟨flat_order wn dw x,by omega,rt,rfl,go x,by omega⟩
    · have dd : ∂ ψ=∂ ξ := by
        have d : ∂ (1:E)=0 := (rational_derivative_eq_zero_iff_square _).mpr ⟨1,by simp⟩
        unfold ψ; rw [rationalDerivative_add,d,add_zero]
      have dy : ∂ ψ≠0 := by rwa [dd]
      refine ⟨.tilt41,T*(∂ ψ/ψ),mul_ne_zero tn (div_ne_zero dy yn),?_,?_⟩
      · change _ ≤ (n/2+2*deg T)/4
        rw [spatialDegree_mul tn (div_ne_zero dy yn),spatialDegree_div dy yn]
        have := rational_derivative_spatial_degree_le _ dy
        omega
      intro x
      refine ⟨flat_order wn dw x,flat x,go x,ord x ξ,ord x ψ,ox x,oy x,?_⟩
      rw [ord_mul x tn (div_ne_zero dy yn),ord_div x dy yn]
      have l := rational_derivative_lower_order x yn dy
      have m := rational_derivative_lower_order x xn dx
      rw [dd] at l ⊢
      clear * - l m; omega
  · refine ⟨.root41,(∂ V)^2,pow_ne_zero _ dv,derivative_root41 gu u0 low ve dv,?_⟩
    intro x
    refine ⟨flat_order wn dw x,flat x,flat_order gn dg x,?_⟩
    rw [ord_pow x dv,ov]
    have o := rational_derivative_lower_order x vn dv
    change 2*ord x V-(2*ord x V)%4≤2*ord x (∂ V)
    clear * - o; omega

theorem geometry (R T ν g J r w : E) (n u : ℤ)
    (rn : R ≠ 0) (tn : T ≠ 0) (gn : g ≠ 0) (jn : J ≠ 0) (wn : w ≠ 0)
    (eq : w = r^2 + g*J)
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0) (dg : ∂ g ≠ 0 → deg (∂ g) ≤ u)
    (td : 4*deg T ≤ n) (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n)
    (low : ∃ h : E, deg (ν+h^4) < 4)
    (gu : g+ν≠0 → deg (g+ν)≤u) (u0 : 0≤u)
    (r0 : r≠0) (ro : ∀ x : F,ord x r=ord x R) :
    ∃ (t : Route) (v : E), v ≠ 0 ∧ deg v ≤ t.cap (n/2+2*deg T) u (deg R) ∧
      ∀ x : F, t.point (ord x g) (ord x J) (ord x w) (ord x R) (ord x T) (ord x v) := by
  by_cases p : ∂ (R*T) = 0
  · have even (x : F) : (ord x R + ord x T)%2=0 := by
      rw [←ord_mul x rn tn]
      exact flat_order (mul_ne_zero rn tn) p x
    by_cases z : ∂ g = 0
    · by_cases dw : ∂ w = 0
      · obtain ⟨U,ue⟩ := ratio_square_of_flat_product R T tn p
        have eqU := ue.symm
        have un : U≠0 := fun z => div_ne_zero rn tn (by rw [eqU,z,zero_pow (by decide)])
        have eo (x : F) : ord x R-ord x T=2*ord x U := by
          rw [←ord_div x rn tn,eqU,ord_pow x un]
          rfl
        by_cases du : ∂ U=0
        · refine fourth_split41 R T ν g J r w n u tn gn jn wn rn r0 ro eq low gu u0 td z dw ?_
          intro x
          have uu := flat_order un du x
          have e := eo x
          clear * - uu e; omega
        · have hb := square_degree39 R T ν U n tn td rd low eqU du
          refine ⟨.even,T*∂ U,mul_ne_zero tn du,?_,?_⟩
          · change _ ≤ (n/2+2*deg T)/4
            omega
          · intro x
            refine ⟨flat_order wn dw x,even x,ord x U,(eo x).symm,?_⟩
            rw [ord_mul x tn du]
            have h := rational_derivative_lower_order x un du
            clear * - h
            omega
      have d : ∂ w = g * ∂ J := by
        rw [eq,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul,
          z,zero_mul,zero_add]
      have dj : ∂ J ≠ 0 := fun h => dw (by rw [d,h,mul_zero])
      refine ⟨.logarithm,∂ J/J,div_ne_zero dj jn,?_,?_⟩
      · rw [spatialDegree_div dj jn]
        change _ ≤ (0:ℤ)
        have e := rational_derivative_spatial_degree_le _ dj
        omega
      · intro x
        have kw := rational_derivative_lower_order x wn dw
        rw [d,ord_mul x gn dj] at kw
        have kj := rational_derivative_lower_order x jn dj
        rw [ord_div x dj jn]
        exact ⟨flat_order gn z x,by omega,by omega⟩
    · exact ⟨.quotient,∂ g,z,dg z,fun x => ⟨even x,rational_derivative_lower_order x gn z⟩⟩
  · have cap := product_degree39 R T ν n tn dν td rd p
    refine ⟨.product,∂ (R*T),p,by change _ ≤ (n/2+2*deg T)/2; omega,?_⟩
    intro x
    have h := rational_derivative_lower_order x (mul_ne_zero rn tn) p
    rw [ord_mul x rn tn] at h
    exact h

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

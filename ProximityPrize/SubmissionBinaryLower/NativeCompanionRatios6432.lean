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

inductive Route where
  | product
  | quotientFlat
  | quotientLog
  | even
  | logarithm

def Route.cap (t : Route) (n u : ℤ) : ℤ :=
  match t with
  | .product => n/2
  | .quotientFlat => u
  | .quotientLog => u
  | _ => 0

def Route.point (t : Route) (G J W R T U Yaux v v₂ : ℤ) : Prop :=
  match t with
  | .product => R+T-(R+T)%2 ≤ v
  | .quotientFlat => (R+T)%2=0 ∧ G-G%2 ≤ v ∧ U%2=0 ∧ (Yaux%2=1 → W-W%2 ≤ Yaux-1)
  | .quotientLog => (R+T)%2=0 ∧ G-G%2 ≤ v ∧ -(U%2) ≤ v₂ ∧ min (W-W%2) (Yaux-Yaux%2)-U ≤ v₂
  | .even => W%2=0 ∧ (R+T)%2=0 ∧ G%2=0 ∧ J%2=0
  | .logarithm => G%2=0 ∧ W-W%2-J-G ≤ v ∧ -(J%2) ≤ v

theorem flat_order {v : E} (vn : v ≠ 0) (d : ∂ v = 0) (x : F) :
    ord x v % 2 = 0 := by
  by_contra b
  exact (rational_derivative_odd_order x vn (by omega)).1 d

private theorem ord_add_lower (x : F) {a b : E} (hn : a+b ≠ 0) {u v : ℤ}
    (au : a = 0 ∨ u ≤ ord x a) (bv : b = 0 ∨ v ≤ ord x b) :
    min u v ≤ ord x (a+b) := by
  by_cases az : a = 0
  · rw [az,zero_add] at hn ⊢
    exact (min_le_right u v).trans (bv.resolve_left hn)
  by_cases bz : b = 0
  · rw [bz,add_zero] at hn ⊢
    exact (min_le_left u v).trans (au.resolve_left hn)
  exact (min_le_min (au.resolve_left az) (bv.resolve_left bz)).trans (min_le_ord_add x az bz hn)

private theorem deriv_lower_or_zero (x : F) (v : E) (vn : v ≠ 0) :
    ∂ v = 0 ∨ ord x v - ord x v % 2 ≤ ord x (∂ v) := by
  by_cases flat : ∂ v = 0
  · exact Or.inl flat
  exact Or.inr (rational_derivative_lower_order x vn flat)

theorem geometry (R T ν g J r w u y : E) (n u_cap : ℤ)
    (rn : R ≠ 0) (tn : T ≠ 0) (gn : g ≠ 0) (jn : J ≠ 0) (wn : w ≠ 0)
    (un : u ≠ 0) (yn : y ≠ 0)
    (eq : w = r^2 + g*J) (wuy : w = r^2 + (u + y))
    (dν : ∂ ν ≠ 0 → deg (∂ ν) ≤ 0) (dg : ∂ g ≠ 0 → deg (∂ g) ≤ u_cap)
    (td : 4*deg T ≤ n) (rd : R+ν*T = 0 ∨ 4*deg (R+ν*T) ≤ n) :
    ∃ (t : Route) (v v₂ : E), v ≠ 0 ∧ v₂ ≠ 0 ∧ deg v ≤ t.cap n u_cap ∧ deg v₂ ≤ 0 ∧
      ∀ x : F, t.point (ord x g) (ord x J) (ord x w) (ord x R) (ord x T)
        (ord x u) (ord x y) (ord x v) (ord x v₂) := by
  by_cases p : ∂ (R*T) = 0
  · have even (x : F) : (ord x R + ord x T)%2=0 := by
      rw [←ord_mul x rn tn]
      exact flat_order (mul_ne_zero rn tn) p x
    by_cases z : ∂ g = 0
    · have d : ∂ w = g * ∂ J := by
        rw [eq,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul,
          z,zero_mul,zero_add]
      by_cases dw : ∂ w = 0
      · have dj : ∂ J = 0 := by
          rw [dw] at d
          exact (mul_eq_zero.mp d.symm).resolve_left gn
        exact ⟨.even,1,1,one_ne_zero,one_ne_zero,by simp [Route.cap,spatialDegree],
          by simp [spatialDegree],
          fun x => ⟨flat_order wn dw x,even x,flat_order gn z x,flat_order jn dj x⟩⟩
      have dj : ∂ J ≠ 0 := fun h => dw (by rw [d,h,mul_zero])
      refine ⟨.logarithm,∂ J/J,1,div_ne_zero dj jn,one_ne_zero,?_,by simp [spatialDegree],?_⟩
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
    · by_cases du : ∂ u = 0
      · have dw_eq : ∂ w = ∂ y := by
          rw [wuy,rationalDerivative_add,rationalDerivative_square,zero_add,
            rationalDerivative_add,du,zero_add]
        refine ⟨.quotientFlat,∂ g,1,z,one_ne_zero,dg z,by simp [spatialDegree],?_⟩
        intro x
        refine ⟨even x,rational_derivative_lower_order x gn z,flat_order un du x,?_⟩
        intro hy1
        obtain ⟨dy,oy⟩ := rational_derivative_odd_order x yn hy1
        have dw' : ∂ w ≠ 0 := by rwa [dw_eq]
        have lw := rational_derivative_lower_order x wn dw'
        rw [dw_eq,oy] at lw
        exact lw
      · refine ⟨.quotientLog,∂ g,∂ u/u,z,div_ne_zero du un,dg z,?_,?_⟩
        · rw [spatialDegree_div du un]
          have c := rational_derivative_spatial_degree_le _ du
          omega
        · intro x
          have hsum : ∂ w + ∂ y = ∂ u := by
            rw [wuy,rationalDerivative_add,rationalDerivative_square,zero_add,
              rationalDerivative_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
          have low := ord_add_lower x (show ∂ w + ∂ y ≠ 0 by rwa [hsum])
            (deriv_lower_or_zero x w wn) (deriv_lower_or_zero x y yn)
          rw [hsum] at low
          have self := rational_derivative_lower_order x un du
          rw [ord_div x du un]
          exact ⟨even x,rational_derivative_lower_order x gn z,by omega,sub_le_sub_right low (ord x u)⟩
  · have cap := product_degree R T ν n tn dν td rd p
    refine ⟨.product,∂ (R*T),1,p,one_ne_zero,by change _ ≤ n/2; omega,by simp [spatialDegree],?_⟩
    intro x
    have h := rational_derivative_lower_order x (mul_ne_zero rn tn) p
    rw [ord_mul x rn tn] at h
    exact h

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

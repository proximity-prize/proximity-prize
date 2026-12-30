import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelSpan
import ProximityPrize.SubmissionLower.P16HingeStack
import ProximityPrize.SubmissionLower.P16Slateord6_19
import ProximityPrize.SubmissionLower.P16BevelQuartic

section PackP16TiltCost7113
set_option linter.all false
set_option Elab.async false

section UnitTiltCost7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-!
# Physical dimension and slope discount for the fourth cap

Use g = b+c+d to group physical monomials. The three large volume
computations then require one sum of 63,001 explicitly priced rows each.
On the slope board the fourth cap preserves the effective price, so the
same line discount applies to the flat four-cap cost.
-/


/- Four-cap interpolation on the additional face x₂ + 2 x₃ ≤ T₀. -/
set_option maxHeartbeats 3500000
set_option autoImplicit false
namespace Pine71.Tickets.Fourth
variable {a b c s e f cap₀ k : ℕ}

/-- Use M discounts in total, spending two discounts for each triple
and one for each double. The last coordinate bounds C+2*D. -/
def capGain (a b c s e f cap₀ : ℕ) :=
  let m := min (2*cap₀) (cap₀+min e c)
  min (pairedGain a b c s e f) (min (a+m) (min (s+m) (s+(b+m)/2)))

private theorem choose_counts {m k a b c s u e f v : ℕ}
    (h₀ : 3*m ≤ 2*k) (h₁ : 2*m ≤ k+min e f)
    (h₂ : m ≤ f+min e f) (h₃ : m ≤ 2*v) (h₄ : m ≤ v+e) (h₅ : m ≤ v+c)
    (h₆ : k ≤ a+m) (h₇ : u ≤ m) (h₈ : 2*u ≤ m+b)
    (h₉ : u ≤ b+min e f) (h₁₀ : u ≤ b+c) (h₁₁ : k ≤ s+u) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ j+n ≤ v ∧ 2*j+n ≤ v+c ∧
      Reserve a b c s k j n l u := by
  let j := min (min e f) (m/2)
  have hj : j ≤ e ∧ 2*j ≤ m ∧ m ≤ j+f ∧ m ≤ j+v ∧ 2*m ≤ k+j ∧ u ≤ b+j := by
    unfold j
    omega
  let n := m-2*j
  have hp : m = 2*j+n := by unfold n;omega
  refine ⟨j,n,k-(2*m-j),u,hj.1,by omega,by omega,by omega,?_⟩
  constructor <;> omega

theorem select (hk : k = capGain a b c s e f cap₀) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ j+n ≤ cap₀ ∧ 2*j+n ≤ cap₀+c ∧
      Reserve a b c s k j n l u := by
  let v := min (2*cap₀) (cap₀+min e c)
  obtain ⟨A,hv₁,hv₂,hv₃⟩ :
      k ≤ pairedGain a b c s e f ∧ k ≤ a+v ∧ k ≤ s+v ∧ k ≤ s+(b+v)/2 := by
    rw [hk]
    simp only [capGain, v]
    exact ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
      (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))⟩
  obtain ⟨B,hp₁,hp₂,hp₃⟩ :
      k ≤ gain a b c s (min e f) ∧ k ≤ a+f+min e f ∧ k ≤ s+f+min e f ∧
       k ≤ (2*s+b+f+min e f)/2 := by
    unfold pairedGain at A
    simpa only [le_min_iff,and_assoc] using A
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := gain_fits a b c s (min e f)
  let u := k-s
  let m := max (k-a) (max u (2*u-b))
  have hM : m ≤ v := by
    apply max_le
    · omega
    apply max_le <;> unfold u <;> omega
  have hV : v ≤ 2*cap₀ ∧ v ≤ cap₀+e ∧ v ≤ cap₀+c :=
    ⟨min_le_left ..,(min_le_right ..).trans (Nat.add_le_add_left (min_le_left ..) _),
      (min_le_right ..).trans (Nat.add_le_add_left (min_le_right ..) _)⟩
  have he : m = k-a ∨ m = u ∨ m = 2*u-b := by
    rcases max_choice (k-a) (max u (2*u-b)) with h|h
    · exact Or.inl h
    right; unfold m; rw [h]; exact max_choice u (2*u-b)
  have hcap : 3*m ≤ 2*k ∧ 2*m ≤ k+min e f ∧ m ≤ f+min e f := by
    clear hM hV hv₁ hv₂ hv₃ hk A
    unfold u at he
    rcases he with h|h|h <;> omega
  have hlow : k-a ≤ m ∧ u ≤ m ∧ 2*u-b ≤ m :=
    ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  refine choose_counts (m:=m) (u:=u) hcap.1 hcap.2.1 hcap.2.2
    (hM.trans hV.1) (hM.trans hV.2.1) (hM.trans hV.2.2) ?_ hlow.2.1 ?_ ?_ ?_ ?_
  all_goals dsimp only [u] at * <;> omega

theorem spread {j n l u : ℕ} (h : Reserve a b c s k j n l u)
    (hx : j+n ≤ cap₀) (hX : 2*j+n ≤ cap₀+c) :
    ∃ r x y g z q, r ≤ n ∧ x+y+g+z+q=j ∧ r+2*x+y+2*q ≤ b ∧ g+q ≤ c ∧
    u ≤ r+2*x+y+g+2*q ∧ n+2*j ≤ cap₀+g+q := by
  obtain ⟨r,x,y,g,z,hr,he,hb,hg,hu⟩ := distribute h
  let d := n+2*j-(cap₀+g)
  let q₀ := min d x
  let y₀ := min (d-q₀) y
  let z₀ := d-q₀-y₀
  have hl : d ≤ x+y+z ∧ d+g ≤ c := by unfold d;omega
  have ha : q₀ ≤ x ∧ y₀ ≤ y ∧ z₀ ≤ z ∧ q₀+y₀+z₀=d := by unfold z₀ y₀ q₀;omega
  have hc : n+2*j ≤ cap₀+g+d := by unfold d;omega
  refine ⟨r,x-q₀,y-y₀,g+y₀+z₀,z-z₀,q₀,hr,?_⟩
  omega
end Pine71.Tickets.Fourth

section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable (J : Jet R)
inductive FourthNarrow (l r e H extraCap spend : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c+2*d) (hz : d ≤ H) (hp : c+d ≤ extraCap) (hq : c+2*d ≤ spend) : FourthNarrow l r e H extraCap spend (J.raw h a b c d)
  | zero : FourthNarrow l r e H extraCap spend 0
  | add {x y : R} : FourthNarrow l r e H extraCap spend x → FourthNarrow l r e H extraCap spend y → FourthNarrow l r e H extraCap spend (x+y)
  | sub {x y : R} : FourthNarrow l r e H extraCap spend x → FourthNarrow l r e H extraCap spend y → FourthNarrow l r e H extraCap spend (x-y)
variable {J} {l r e l' r' e' H H' extraCap extraCap' spend spend' : ℕ} {x y : R}
theorem FourthNarrow.mul (hx : J.FourthNarrow l r e H extraCap spend x) (hy : J.FourthNarrow l' r' e' H' extraCap' spend' y) :
    J.FourthNarrow (l+l') (r+r') (e+e') (H+H') (extraCap+extraCap') (spend+spend') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ h₉ h₁₀ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ h₈ h₀ h₁₁ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem FourthNarrow.expand (hx : J.FourthNarrow l r e H extraCap spend x) (hr : r ≤ r') (he : e' ≤ e) (hh : H ≤ H') (hp : extraCap ≤ extraCap') (hsp : spend ≤ spend') :
    J.FourthNarrow l r' e' H' extraCap' spend' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ h₉ h₁₀ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h)) (h₇.trans hh) (h₉.trans hp) (h₁₀.trans hsp)
def FourthTicket (J : Jet R) (a b c s k H extraCap spend : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.FourthNarrow (b+2*c) (b+2*c+s) (c+1) H (c+extraCap) (c+spend) (x-J.raw 0 a b c 0)
theorem FourthTicket.mul {p q v w f : ℕ} (hu : J.FourthTicket a b c s k H extraCap spend) (hv : J.FourthTicket p q v w f H' extraCap' spend') :
    J.FourthTicket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') (extraCap+extraCap') (spend+spend') := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.FourthNarrow (b+2*c) (b+2*c+s) c H (c+extraCap) (c+spend) (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq : J.FourthNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (v+spend') y := by
    have ht : J.FourthNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (v+spend') (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1, show c+v+(extraCap+extraCap') = c+extraCap+(v+extraCap') by omega,
    show c+v+(spend+spend') = c+spend+(v+spend') by omega]
  exact h₃
theorem FourthTicket.spare (hu : J.FourthTicket a b c s k H extraCap spend) (hs : s ≤ i) (hh : H ≤ H') (hp : extraCap ≤ extraCap') (hsp : spend ≤ spend') : J.FourthTicket a b c i k H' extraCap' spend' := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl hh (by omega) (by omega)⟩
end Jet
end Koala73.PinePivot16
end
end JetPrelude

/- SlimSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.fourth_one (hp : J.Hit) : J.FourthTicket 1 0 0 1 1 0 0 0 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_two (hp : J.Hit) : J.FourthTicket 1 0 0 2 2 0 1 1 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_three (hp : J.Hit) : J.FourthTicket 1 0 0 3 3 1 1 2 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_cross (hp : J.Hit) : J.FourthTicket 1 1 0 1 2 0 1 1 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_tall (hp : J.Hit) : J.FourthTicket 1 1 0 2 3 1 1 2 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_high (hp : J.Hit) : J.FourthTicket 1 0 1 2 3 1 1 1 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fourth_cubic (hp : J.Hit) : J.FourthTicket 1 2 0 1 3 1 1 2 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- Equal-weight remainders have strictly larger C+2*D. -/
theorem Hit.fourth_special (hp : J.Hit) : J.FourthTicket 1 2 1 1 3 1 1 1 := by
  let p := J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)
  let q := J.v*J.M+J.t*J.L*J.w
  have h₁ : J.t^(1+3) ∣ p := by
    unfold p
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  have h₂ : J.t^(1+2) ∣ q := by
    unfold q
    exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  refine ⟨p*J.w+J.u*J.z*q, dvd_add (dvd_mul_of_dvd_left h₁ _) ?_, ?_⟩
  · rw [show 1+3=1+(1+2) by rfl,pow_add,pow_one]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hp.first _) h₂
  rw [show p*J.w+J.u*J.z*q - J.raw 0 1 2 1 0 =
      0 - J.raw 1 0 3 1 0 + J.raw 1 1 1 2 0 + J.raw 1 1 1 2 0 - J.raw 0 2 0 2 0
      + J.raw 0 2 1 0 1 - J.raw 1 1 2 0 1 by
    unfold p q N M L raw
    ring]
  exact .sub (.add (.sub (.add (.add (.sub (.zero) (.base 1 0 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
end Jet
end Koala73.PinePivot16
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tickets.Fourth
open Koala73.PinePivot16 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z cap₀ : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

theorem plain (h : J.Hit) (a b c : ℕ) : J.FourthTicket a b c 0 0 0 0 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _

theorem multiple (ht : J.Hit) (h : J.FourthTicket 1 b c s k e f cap₀) (i : ℕ) :
    J.FourthTicket i (i*b) (i*c) (i*s) (i*k) (i*e) (i*f) (i*cap₀) := by
  induction i with
  | zero => simpa using plain ht 0 0 0
  | succ i ih =>
    simp only [Nat.succ_mul]
    exact ih.mul h

theorem pad {W : ℕ} (ht : J.Hit) (h : J.FourthTicket i j l t k r p W)
    (ha : i ≤ a) (hb : j ≤ b) (hc : l ≤ c) (hs : t ≤ s) (he : r ≤ e) (hf : p ≤ f) (hX : W ≤ cap₀) :
    J.FourthTicket a b c s k e f cap₀ := by
  have hm := h.mul (plain ht (a-i) (b-j) (c-l))
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
    Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
  exact hm.spare hs he hf hX

theorem allocate (ht : J.Hit) (he : k = capGain a b c s e f cap₀) :
    J.FourthTicket a b c s k e f cap₀ := by
  obtain ⟨j,n,l,u,hj,hf,hX,hc,hp⟩ := select he
  obtain ⟨r,x,y,g,z,q,hr,hjv,hb,hg,hu,hc'⟩ := spread hp hX hc
  obtain ⟨hval,ha,hk,hs,_⟩ := hp
  have h₁ := (multiple ht ht.fourth_one l).mul (multiple ht ht.fourth_two (n-r))
  have h₂ := (multiple ht ht.fourth_cross r).mul (multiple ht ht.fourth_cubic x)
  have h₃ := (multiple ht ht.fourth_tall y).mul (multiple ht ht.fourth_high g)
  have h₄ := (multiple ht ht.fourth_three z).mul (multiple ht ht.fourth_special q)
  have hm := (h₁.mul h₂).mul (h₃.mul h₄)
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hm
  rw [show l+(n-r)*2+(r*2+x*3)+(y*3+g*3+(z*3+q*3))=k by omega] at hm
  exact pad ht hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Pine71.Tickets.Fourth
end
end
section
/-! Eliminate the later rows in derivative-index order, breaking ties by C+2*D. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tickets.Fourth
open Koala73.PinePivot16 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z cap₀ : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

variable {F : Type*} [Field F] [Algebra F R] {S : Submodule F R}

def saved (w l p cap₀ a b c d : ℕ) :=
  a+capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (cap₀-(c+2*d))

def fee (w l p cap₀ m a b c d : ℕ) := m-saved w l p cap₀ a b c d

theorem narrow_mem {v : R} (h : J.FourthNarrow i w j l p cap₀ v)
    (hs : ∀ h a b c d, i ≤ b+2*c+3*d → b+2*c+3*d ≤ w →
      (i = b+2*c+3*d → j ≤ c+2*d) → d ≤ l → c+d ≤ p → c+2*d ≤ cap₀ → J.raw h a b c d ∈ S) : v ∈ S := by
  induction h with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ h₄ h₅ h₆ => exact hs h a b c d h₁ h₂ h₃ h₄ h₅ h₆

theorem exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) (hcap : c+2*d ≤ cap₀)
    (hh : fee w l p cap₀ m a b c d ≤ h)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ w →
      (b+2*c+3*d = b'+2*c'+3*d' → c+2*d < c'+2*d') → d' ≤ l → c'+d' ≤ p → c'+2*d' ≤ cap₀ → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let s := w-(b+2*c+3*d)
  obtain ⟨v,hv,he⟩ := allocate hp (show capGain a b c s (l-d) (p-(c+d)) (cap₀-(c+2*d)) = _ from rfl)
  have ht : J.FourthNarrow (3*d) (3*d) (2*d) d d (2*d) (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
  have hm := he.mul ht
  rw [sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
  have hx : v*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+capGain a b c s (l-d) (p-(c+d)) (cap₀-(c+2*d))+h := by
      unfold fee saved at hh
      unfold s
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,Jet.raw]
    exact mul_dvd_mul hv (by simp)
  have hn := narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ =>
    hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) (by omega) (by omega) (by omega) (by omega))
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn

theorem reduce (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ p → c+2*d ≤ cap₀ → h < fee w l p cap₀ m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) (hcap : c+2*d ≤ cap₀) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → d ≤ l → c+d ≤ p → c+2*d ≤ cap₀ → w-(b+2*c+3*d)< i → w-(c+2*d)<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hd hc hcap (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ hct hcp h₃ h₄
      by_cases hh : h < fee w l p cap₀ m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hct hcp hh
      apply exchange hp h₁ h₂ hct hcp (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ h₈ hct2 hcp2 (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ h₈ hct2 hcp2 (by omega) (by omega)

end Pine71.Tickets.Fourth
end
end
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ R₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



def tiles (a w l q₀ R₀ L : ℕ) := (Hinge.pool a w l q₀).filter fun x => x 2+2*x 3 ≤ R₀ ∧ Finsupp.weight slope x ≤ L

theorem tile : x ∈ tiles n w l q₀ R₀ L ↔ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧
    x 2+x 3 ≤ q₀ ∧ x 2+2*x 3 ≤ R₀ ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Hinge.inside,slope_eq]
  tauto

def charge (w l q₀ R₀ L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  Tickets.Fourth.fee w l q₀ R₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w l q₀ R₀ L m : ℕ) := ∑ x ∈ tiles n w l q₀ R₀ L,charge w l q₀ R₀ L m x
def keys (n w l q₀ R₀ L m : ℕ) := (tiles n w l q₀ R₀ L).sigma (fun x => range (charge w l q₀ R₀ L m x))
theorem keys_card (m : ℕ) : (keys n w l q₀ R₀ L m).card = bill n w l q₀ R₀ L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w l q₀ R₀ L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w l q₀ R₀ L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w l q₀ R₀ L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w l q₀ R₀ L m) ≤ bill n w l q₀ R₀ L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w l q₀ R₀ L) (hi : i < charge w l q₀ R₀ L m x) (α : k) :
    col α m x i ∈ targets α n w l q₀ R₀ L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w l q₀ R₀ L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w l q₀ R₀ L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w l q₀ R₀ L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ q₀ → c+2*d ≤ R₀ →
      h < Tickets.Fourth.fee w l q₀ R₀ (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hr hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w l q₀ R₀ L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hd,hc,hr,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Fourth.fee w l q₀ R₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Fourth.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc hr
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w l q₀ R₀ L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w l q₀ R₀ L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc hr htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d ≤ q₀) (hr : c+2*d ≤ R₀) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w l q₀ R₀ L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hd hc hr
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w l q₀ R₀ L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w l q₀ R₀ L m := by
  obtain ⟨ha,hw,hl,hc,hr,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc hr htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring



/-- Pay the fourth cap and the slope on the same monomial. -/
def volume (a w z q₀ R₀ L d n : ℕ) :=
  ∑ x ∈ tiles a w z q₀ R₀ L, (n-d*x.degree)

end Pine71.Bevel.Tilt
end
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L g i j k n d : ℕ}

def last0 (a L g : ℕ) := min (a-g) (L-2*g)
def last3 (z h s : ℕ) := min z (min h (s/2))
def last2 (h s j : ℕ) := min (h-j) (s-2*j)
abbrev Indices := Σ _g : ℕ,Σ _j : ℕ,Σ _i : ℕ,ℕ
def indexBox (a w z p R L : ℕ) : Finset Indices :=
  (range (w+1)).sigma fun g =>
    (range (last3 z (min g p) (min R (w-g))+1)).sigma fun j =>
      (range (last2 (min g p) (min R (w-g)) j+1)).sigma fun _i => range (last0 a L g+1)
def pointOf (x : Indices) := vec x.2.2.2 (x.1-x.2.2.1-x.2.1) x.2.2.1 x.2.1
def indexOf (x : Shape) : Indices := ⟨x 1+x 2+x 3,x 3,x 2,x 0⟩

theorem volume_box (ha : w ≤ a) (hl : 2*w ≤ L) :
    volume a w z p R L d n =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),(n-d*(k+g)) := by
  have e : volume a w z p R L d n =
      ∑ x ∈ indexBox a w z p R L,(n-d*(x.2.2.2+x.1)) := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [tile,ord_eq,deg_eq]
      change k+(g-i-j)+i+j ≤ a ∧ (g-i-j)+2*i+3*j ≤ w ∧ j ≤ z ∧ i+j ≤ p ∧
        i+2*j ≤ R ∧ k+(g-i-j)+i+j+((g-i-j)+i+j) ≤ L
      omega
    · intro x hx
      ext i
      fin_cases i
      · rfl
      · change x 1+x 2+x 3-x 2-x 3 = x 1
        omega
      · rfl
      · rfl
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      change (⟨g-i-j+i+j,j,i,k⟩ : Indices) = _
      rw [show g-i-j+i+j = g by omega]
    intro x hx
    rw [deg_eq]
    change n-d*(x 0+x 1+x 2+x 3) = n-d*(x 0+(x 1+x 2+x 3))
    simp only [add_assoc]
  rw [e]
  simp only [indexBox,sum_sigma]

def multiplicity (z h s : ℕ) :=
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  (2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1))/2

theorem coefficient (z h s : ℕ) :
    ∑ j ∈ range (last3 z h s+1),(last2 h s j+1) = multiplicity z h s := by
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := last2 h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have piece (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v last2 r l last3 at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl piece
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p
  have q := sum_range_id_mul_two r
  have bal : 2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) = 2*l*(l+1)+2*m := by
    have y := Nat.sub_add_cancel hr
    have w := congrArg (fun x => (s+1)*x) y
    unfold m
    zify at e p q w ⊢
    linear_combination -2*e + 2*p - q + 2*w
  change m = (2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1))/2
  rw [bal, Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R L g i j k n d e : ℕ}

def weight (n d g e : ℕ) := (e+1)*(n-d*g) - d*((e+1)*e/2)
theorem triangle (he : d*(e+g) ≤ n) :
    ∑ k ∈ range (e+1),(n-d*(k+g)) = weight n d g e := by
  have eq : (∑ k ∈ range (e+1),(n-d*(k+g))) + d*(∑ k ∈ range (e+1),k) =
      ∑ _k ∈ range (e+1),(n-d*g) := by
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := le_trans (Nat.mul_le_mul_left d (Nat.add_le_add_right
      (Nat.le_of_lt_succ (mem_range.mp hk)) g)) he
    rw [mul_add] at h ⊢
    omega
  have t := sum_range_id_mul_two (e+1)
  rw [Nat.add_sub_cancel] at t
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at eq
  rw [weight,←t,Nat.mul_div_cancel _ (by decide),←eq,Nat.add_sub_cancel]

def massAt (a w z p R L d n g : ℕ) :=
  multiplicity z (min g p) (min R (w-g)) * weight n d g (last0 a L g)

theorem mass (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ n) :
    volume a w z p R L d n = ∑ g ∈ range (w+1), massAt a w z p R L d n g := by
  rw [volume_box ha hl]
  refine sum_congr rfl fun g hg => ?_
  have hw := mem_range.mp hg
  have ok : d*(last0 a L g+g) ≤ n :=
    (Nat.mul_le_mul_left d (show last0 a L g+g ≤ a by unfold last0; omega)).trans hn
  simp only [triangle ok,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_mul,coefficient]
  rfl
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
def tally (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally f s k + f (s+k)

def rectangle (f : ℕ → ℕ) (w c : ℕ) :=
  tally (fun i => tally f (i*c) c) 0 (w/c) + tally f (w/c*c) (w%c)

theorem tally_eq (f : ℕ → ℕ) (s k : ℕ) :
    tally f s k = ∑ i ∈ range k,f (s+i) := by
  induction k with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

theorem rectangle_eq (f : ℕ → ℕ) (w c : ℕ) :
    rectangle f w c = ∑ i ∈ range w,f i := by
  have aux (k : ℕ) : tally (fun i => tally f (i*c) c) 0 k = ∑ i ∈ range (k*c),f i := by
    induction k with
    | zero => simp [tally]
    | succ k ih => rw [tally,ih,zero_add,Nat.succ_mul,sum_range_add,tally_eq]
  rw [rectangle,aux,tally_eq,←sum_range_add,Nat.div_add_mod' w c]

end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t Y₀ : ℕ} {x : Shape}

structure Guards (a w z p R Y₀ m : ℕ) : Prop extends Fits a w z p Y₀ m where
  cap : Y₀ ≤ R
  thirdCap : z ≤ R
  two : m+w+2*Y₀ ≤ a+3*R
  pairCap : m+w+Y₀+2*z ≤ a+3*R

theorem fourth_same {A B C D T J U : ℕ}
    (h : Guards a w z p R Y₀ m)
    (hJ : J = C+2*D) (hS : B+2*C+3*D+s=w)
    (hj : J < Y₀) (ht : T = min A s)
    (hm : 0 < U → U+s+2*J+a ≤ m+w+Y₀) :
    U-Tickets.Fourth.capGain A B C s (z-D) (p-(C+D)) (R-J) =
      U-Tickets.pairedGain A B C s (z-D) (p-(C+D)) := by
  rcases Nat.eq_zero_or_pos U with hU|hU
  · simp [hU]
  have ha := h.first
  have hc := h.cap
  have hz := h.thirdCap
  have hp := h.pairCap
  have h₃ := h.third
  have h₂ := h.two
  specialize hm hU
  let V := min U (Tickets.pairedGain A B C s (z-D) (p-(C+D)))
  have hv : V ≤ U := min_le_left ..
  have hh : V ≤ Tickets.gain A B C s (min (z-D) (p-(C+D))) :=
    (min_le_right ..).trans (min_le_left ..)
  have hi : V ≤ 3*T ∧ V ≤ 2*T+(z-D) := by
    have h₁ : V ≤ min (3*A) (2*A+min (z-D) (p-(C+D))) := hh.trans (min_le_left ..)
    have h₂ : V ≤ min (3*s) (2*s+min (z-D) (p-(C+D))) :=
      hh.trans ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
    omega
  have h₄ : V ≤ T+2*(R-J) := by omega
  have h₅ : V ≤ T+(R-J)+min (z-D) C := by omega
  let M := min (2*(R-J)) ((R-J)+min (z-D) C)
  have h₆ : 2*V ≤ 2*s+B+M := by unfold M; omega
  have h₇ : V ≤ min (A+M) (min (s+M) (s+(B+M)/2)) := by unfold M at *; omega
  change U-min _ (min (A+M) (min (s+M) (s+(B+M)/2))) = _
  unfold V at h₇
  omega
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t Y₀ : ℕ} {x : Shape}


def released (w z p R m : ℕ) (x : Shape) :=
  Tickets.Fourth.fee w z p R m (x 0) (x 1) (x 2) (x 3)

def physical (a w z p R : ℕ) := (Hinge.pool a w z p).filter fun x => x 2+2*x 3 ≤ R
def flat (a w z p R m : ℕ) := ∑ x ∈ physical a w z p R,released w z p R m x

def paid (a w z p R Y₀ m : ℕ) (x : Shape) :=
  if x ∈ tiles a w z p R (a+w-Y₀) then charge w z p R (a+w-Y₀) m x else 0

theorem tall_gain (ha : s ≤ a) :
    Tickets.Fourth.capGain a b c s e f R = Tickets.Fourth.capGain s b c s e f R := by
  unfold Tickets.Fourth.capGain
  dsimp only
  rw [gain_tall ha]
  omega

theorem flat_board (h : Guards a w z p R Y₀ m) :
    (board w Y₀).image (display a w) ⊆ physical a w z p R := by
  intro x hx
  refine mem_filter.mpr ⟨board_inside h.toFit hx,?_⟩
  obtain ⟨⟨i,j,d,s⟩,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj,hd,hs⟩ := board_iff.mp hv
  have := h.cap
  change j-2*d+2*d ≤ R
  omega

theorem slope_kept (h : Guards a w z p R Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    point a w i j d s ∈ tiles a w z p R (a+w-Y₀) ↔ Y₀-i-j ≤ s := by
  have hc : point a w i j d s 2+2*point a w i j d s 3 ≤ R := by
    change j-2*d+2*d ≤ R
    have := h.cap
    omega
  rw [←kept_iff h.toFit hi hj hd hs,tiles,Bevel.tiles,mem_filter,mem_filter,and_iff_right hc]
theorem off_board (h : Fit a w z p Y₀) (hx₀ : x ∈ physical a w z p R)
    (hn : x ∉ (board w Y₀).image (display a w)) :
    released w z p R m x = paid a w z p R Y₀ m x := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hx₀
  have he : Y₀ ≤ a-x.degree+(x 2+2*x 3) := le_of_not_gt (fun hh => hn (covered h hx hh))
  obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
  have h₁ := h.tall
  have h₂ := h.narrow
  have hh := deg_eq x
  rw [ord_eq] at hw
  have ht : x ∈ tiles a w z p R (a+w-Y₀) := by
    rw [tiles,mem_filter,slope_eq]
    exact ⟨hx,hc,by omega⟩
  by_cases ho : offset (a+w-Y₀) x.degree = 0
  · simp only [paid,if_pos ht,charge,released,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset (a+w-Y₀) x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [paid,if_pos ht,released,charge]
  dsimp only [Tickets.Fourth.fee,Tickets.Fourth.saved]
  rw [tall_gain (show v ≤ x 0 by omega),tall_gain hv]
  generalize Tickets.Fourth.capGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega

theorem on_row (h : Guards a w z p R Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Fourth.fee w z p R (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.first
  have h₁ := h.second
  have h₂ := h.last
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Fourth.fee,Tickets.Fourth.saved,hs',←Nat.sub_sub]
  rw [show j-2*d+2*d = j by omega]
  rw [fourth_same (T:=q) h (by omega) hm (by omega) ht'.symm (by omega)]
  rw [edge_exact (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) (by omega) (by omega)]
  unfold height
  omega

theorem release_eq (h : Guards a w z p R Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    released w z p R m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Guards a w z p R Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p R Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,slope_kept h hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl


theorem point_sum (h : Guards a w z p R Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), released w z p R m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p R Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.first
  have hw := h.narrow
  have he := row_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (by omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Guards a w z p R Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), released w z p R m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p R Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Guards a w z p R Y₀ m) :
    (∑ x ∈ physical a w z p R,released w z p R m x) =
      bill a w z p R (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p R (a+w-Y₀) ⊆ physical a w z p R := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hp : ∑ x ∈ physical a w z p R,paid a w z p R Y₀ m x = bill a w z p R (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p R Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := flat_board h
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p R Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

theorem discount (h : Guards a w z p R Y₀ m) :
    bill a w z p R (a+w-Y₀) m + baseLine a w Y₀ m ≤ flat a w z p R m := by
  rw [flat,charge_sum h,split_gain]
  omega
end Pine71.Bevel.Tilt
end


noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t Y₀ B C : ℕ}

theorem no_tail (hc : m+w ≤ a+p+1) : Hinge.correction a w p m = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  refine sum_eq_zero fun d hd => ?_
  rw [mem_range] at hd
  rw [Hinge.tailLoss]
  refine sum_eq_zero fun t ht => ?_
  rw [Hinge.loss,Nat.sub_eq_zero_of_le (by omega),range_zero,sum_empty]

def cut (a w z p R m C : ℕ) : Prop := flat a w z p R m + C ≤ Hinge.bill a w z p m

theorem cost_bound (guard : Guards a w z p R Y₀ m) (hp : Hinge.allowed a w z p m = true)
    (hc : m+w ≤ a+p+1) (hd : cut a w z p R m C)
    (hn : Hinge.value a w z p m ≤ 12*((B+C+fastLine a w Y₀ m:ℕ):ℤ)) :
    bill a w z p R (a+w-Y₀) m ≤ B := by
  have h := Hinge.bill_value (Hinge.allowed_scope hp)
  rw [no_tail hc] at h
  rw [fastLine_eq] at hn
  have h₁ := discount guard
  unfold cut at hd
  omega
end Pine71.Bevel.Tilt
end


noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R L m i j d s q e b c f t Y₀ B C : ℕ}

/-- Twice the credit on a removed triple. Write its exponents as
(b,i+R+1-2d,d), with D=R+1-d. -/
def credit2 (m D i b : ℤ) :=
  m*(m+1)-2*m*(D+i+b)+2*(D^2+i^2+b^2+D*i+D*b+i*b)

def line6 (m D i k : ℤ) :=
  (k+1)*(3*m*(m+1)+6*(D^2+i^2+D*i-m*(D+i))+3*(D+i-m)*k+k*(2*k+1))

theorem sum_b (m D i : ℤ) (n : ℕ) :
    3*(∑ b ∈ range n,credit2 m D i b) = line6 m D i (n-1) := by
  induction n with
  | zero => simp [line6]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold credit2 line6
    push_cast
    ring

def slab36 (m D x n : ℤ) :=
  let A := 3*m*(m+1)+6*(D^2-m*D)+3*(D-m)*x+x*(2*x+1)
  n*(6*(x+1)*A-3*(2*A+(x+1)*(5*x+2))*(n-1)+
    (18*x+12)*(n-1)*(2*n-1)-24*n*(n-1)^2)

theorem sum_i (m D x : ℤ) (n : ℕ) :
    6*(∑ i ∈ range n,line6 m D i (x-2*i)) = slab36 m D x n := by
  induction n with
  | zero => simp [slab36]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold line6 slab36
    push_cast
    ring

def plane2 (m D x v : ℕ) := ∑ i ∈ range (min (x/2) v+1),
  ∑ b ∈ range (x-2*i+1),credit2 m D i b

theorem plane_sum (m D x v : ℕ) :
    18*plane2 m D x v = slab36 m D x (min (x/2) v+1 : ℕ) := by
  rw [plane2,show (18:ℤ) = 6*3 by decide,mul_assoc,←sum_i,mul_sum _ _ (3:ℤ)]
  refine congrArg (fun z : ℤ => 6*z) (sum_congr rfl fun i hi => ?_)
  rw [mem_range] at hi
  rw [sum_b]
  have e : (↑(x-2*i+1):ℤ)-1 = ↑x-2*i := by omega
  rw [e]

def loss2 (m G B Z₁ : ℕ) := ∑ j ∈ range (min B Z₁+1),plane2 m (G+j) (B-j) (Z₁-j)

def total36 (m G B Z₁ : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => total36 m G B Z₁ j + slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₁-j)+1 : ℕ)

theorem total_eq (m G B Z₁ n : ℕ) :
    total36 m G B Z₁ n = 18*∑ j ∈ range n,plane2 m (G+j) (B-j) (Z₁-j) := by
  induction n with
  | zero => simp [total36]
  | succ n ih => rw [total36,ih,sum_range_succ,mul_add,plane_sum]

def rebate2 (w z p R m : ℕ) :=
  loss2 m (R+1-z) (w+z-(2*R+2)) (p+z-(R+1))

def packed36 (w z p R m : ℕ) :=
  let B := w+z-(2*R+2)
  let Z₁ := p+z-(R+1)
  total36 m (R+1-z) B Z₁ (min B Z₁+1)

theorem packed_eq (w z p R m : ℕ) : packed36 w z p R m = 18*rebate2 w z p R m := by
  unfold packed36 rebate2 loss2
  exact total_eq ..

end Pine71.Bevel.Tilt
end
end
end UnitTiltCost7113

section UnitTiltRim7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-!
# Exact fourth-cap correction

Each unit of gain removes one coefficient from the base cost. Index the
units by k from 1 to the smaller of the gain and the base cost. Lowering
the fourth cap discards some monomials and also some units of gain.

The units that disappear are enumerated by removed triples (B,C,D).
Those of level q=0 form the lower bands. For q positive, put
t = min(c,z-d,⌊q/2⌋) and δ = min(z-d,⌊q/2⌋)-t. The new exponent D is d+δ,
and C+2D equals c+2d+q-t, the first fourth cap allowing the unit. The
remaining choices form two sides of a rectangle with their shared
corner counted once. The maps walk and retrace certify these counts.

Finally move the overlapping layers by (b,c,d) ↦ (b-r,c-r,d+r).
A reflection in the first coordinate cancels the linear remainder.
This gives the integer rebate used in all three interpolation profiles.
-/

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t k h x : ℕ}

def levelQ (w i b c d k : ℕ) :=
  max (k-i) (k+(k-(w-(2*c+3*d)))-(w-(b+2*c+3*d)))

def depthT (z c d q : ℕ) := min c (min (z-d) (q/2))

theorem old_gain (hw : b+2*c+3*d ≤ w) (he : z ≥ d) (hp : c+d ≤ p)
    (hq : q = levelQ w i b c d k) :
    k ≤ Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) ↔
      3*q ≤ 2*k ∧ 2*q ≤ k+min (z-d) (p-(c+d)) ∧
      q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) := by
  unfold levelQ at hq
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  simp only [le_min_iff,Nat.le_div_iff_mul_le (by decide : 0 < 4),Nat.le_div_iff_mul_le
    (by decide : 0 < 3),Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have hs : w-(2*c+3*d) = w-(b+2*c+3*d)+b := by omega
  rw [hs] at hq ⊢
  generalize w-(b+2*c+3*d) = v at hq ⊢
  generalize min (z-d) (p-(c+d)) = r
  generalize p-(c+d) = u
  clear hw he hp
  constructor
  · intro h
    repeat' apply And.intro
    all_goals omega
  intro h
  repeat' apply And.intro
  all_goals omega

theorem new_gain (hw : b+2*c+3*d ≤ w) (hq : q = levelQ w i b c d k)
    (ho : k ≤ Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) :
    c+2*d ≤ R ∧ k ≤ Tickets.Fourth.capGain i b c (w-(b+2*c+3*d))
      (z-d) (p-(c+d)) (R-(c+2*d)) ↔ c+2*d+q-depthT z c d q ≤ R := by
  have hs : w-(2*c+3*d) = w-(b+2*c+3*d)+b := by omega
  unfold levelQ at hq
  rw [hs] at hq
  unfold Tickets.Fourth.capGain depthT
  dsimp only
  rw [le_min_iff,and_iff_right ho]
  generalize w-(b+2*c+3*d) = v at hq ⊢
  generalize z-d = e
  clear hw ho
  omega
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t k h : ℕ} {x : Shape}
structure Rim (a w z p R m : ℕ) : Prop where
  room : m+w ≤ a+R
  broad : 2*w ≤ m+R
  first : 2*z ≤ R
  second : p ≤ R
  third : 3*z ≤ w
  top : R+1 ≤ p+z
  side : 2*R+2 ≤ w+z

abbrev Triple := ℕ × ℕ × ℕ
def dropped (w z p R : ℕ) : Finset Triple :=
  (range (w+1) ×ˢ range (w+1) ×ˢ range (w+1)).filter fun ⟨b,c,d⟩ =>
    b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ R < c+2*d

theorem mem_drop : (b,c,d) ∈ dropped w z p R ↔
    b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ R < c+2*d := by
  simp only [dropped,mem_filter,mem_product,mem_range]
  omega

def useOld (w z p m : ℕ) (x : Shape) :=
  min (m-x 0) (Tickets.pairedGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3)))
def useNew (w z p R m : ℕ) (x : Shape) :=
  if x 2+2*x 3 ≤ R then
    min (m-x 0) (Tickets.Fourth.capGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3))
      (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3))) else 0

abbrev Token := Σ _x : Shape,ℕ
def vanished (a w z p R m : ℕ) : Finset Token :=
  (Hinge.pool a w z p).sigma fun x =>
    Ico (useNew w z p R m x) (useOld w z p m x)

theorem vanish_mem : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m ↔
    i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ i+(k+1) ≤ m ∧
    let q := levelQ w i b c d (k+1)
    3*q ≤ 2*(k+1) ∧ 2*q ≤ k+1+min (z-d) (p-(c+d)) ∧
    q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k+1 ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) ∧
    R < c+2*d+q-depthT z c d q := by
  rw [vanished,mem_sigma,Hinge.inside,mem_Ico,deg_eq,ord_eq]
  change (_ ∧ _ ∧ _ ∧ _) ∧ _ ↔ _
  simp only [useNew,useOld]
  change (i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧
    (if c+2*d ≤ R then min (m-i) (Tickets.Fourth.capGain i b c (w-(b+2*c+3*d))
      (z-d) (p-(c+d)) (R-(c+2*d))) else 0) ≤ k ∧
      k < min (m-i) (Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) ↔ _
  rw [lt_min_iff,Nat.lt_iff_add_one_le (m:=k) (n:=Tickets.pairedGain ..)]
  constructor
  · rintro ⟨⟨ha,hw,hz,hp⟩,hn,hm,hk⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (old_gain hw hz hp rfl).mp hk
    refine ⟨ha,hw,hz,hp,by omega,h₁,h₂,h₃,h₄,lt_of_not_ge fun hg => ?_⟩
    obtain ⟨hc,hd⟩ := (new_gain hw rfl hk).mpr hg
    rw [if_pos hc] at hn
    omega
  rintro ⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hh⟩
  have hk := (old_gain hw hz hp rfl).mpr ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨ha,hw,hz,hp⟩,?_,by omega,hk⟩
  split
  next hc =>
    by_contra! hd
    exact hh.not_ge ((new_gain hw rfl hk).mp ⟨hc,by omega⟩)
  exact Nat.zero_le _

theorem vec_id (x : Shape) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext r
  fin_cases r <;> rfl
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r : ℕ}

def tooth (z C D v : ℕ) := min (z-D) (min v C/2)
def slots (m w z B C D v : ℕ) :=
  m+1+3*B+min (tooth z C D v) B-(2*(w-(2*C+3*D))+2*v)

theorem turn_forward (ht : t = min c (min (z-d) (q/2)))
    (hj : δ = min (z-d) (q/2)-t) (hz : d ≤ z)
    (hc : C = c+q-t-2*δ) (hd : D = d+δ) (hv : v = q-δ) :
    δ = v-C ∧ t = tooth z C D v ∧ q = v+δ ∧
    c+q = C+t+2*δ ∧ D ≤ z ∧ v ≤ C+D ∧ (0 < q → 1 ≤ v) := by
  unfold tooth
  repeat' apply And.intro
  all_goals omega

theorem turn_back (ht : t = tooth z C D v) (hj : δ = v-C) (hz : D ≤ z)
    (hv : v ≤ C+D) (hc : c = C+2*δ+t-(v+δ)) (hd : d = D-δ) :
    t = min c (min (z-d) ((v+δ)/2)) ∧ δ = min (z-d) ((v+δ)/2)-t ∧
    c+(v+δ) = C+t+2*δ ∧ D = d+δ ∧ d ≤ z := by
  unfold tooth at ht
  repeat' apply And.intro
  all_goals omega

theorem face_forward (hw : b+2*c+3*d ≤ w) (hk : 1 ≤ k)
    (hq : q = levelQ w i b c d k)
    (h₁ : 3*q ≤ 2*k) (h₂ : 2*q ≤ k+min (z-d) (p-(c+d)))
    (h₃ : q ≤ p-(c+d)+min (z-d) (p-(c+d)))
    (h₄ : k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))))
    (hp : c+d ≤ p) (ht : t = min c (min (z-d) (q/2)))
    (hj : δ = min (z-d) (q/2)-t)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ)
    (hb : B = w-(2*c+3*d)+t-k) :
    B+2*C+3*D ≤ w ∧ C+D ≤ p ∧ k+B = w-(2*c+3*d)+t := by
  have hh : k ≤ w-(2*c+3*d)+t := by
    unfold levelQ at hq
    omega
  have h₅ : 2*q ≤ k+t+δ := by omega
  have h₆ : q ≤ p-(c+d)+t+δ := by omega
  omega

theorem face_back (hw : B+2*C+3*D ≤ w) (hp : C+D ≤ p)
    (ht : t = min c (min (z-d) (q/2))) (hj : δ = min (z-d) (q/2)-t)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ)
    (hk : k = w-(2*c+3*d)+t-B) (hx : 1 ≤ q) :
    2*c+3*d ≤ w ∧ c+d ≤ p ∧ 1 ≤ k ∧ k+B = w-(2*c+3*d)+t ∧
    3*q ≤ 2*k ∧ 2*q ≤ k+min (z-d) (p-(c+d)) ∧
    q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) := by
  have ha : 2*t+2*δ ≤ q := by omega
  have hb : 2*q ≤ k+t+δ := by omega
  have hh : q ≤ p-(c+d)+t+δ := by omega
  repeat' apply And.intro
  all_goals omega
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def width (w c d k q : ℕ) :=
  let L := w-(2*c+3*d)
  L-(k-q+(k-L))

theorem corner_width (hw : b+2*c+3*d ≤ w) (hi : i+k ≤ m)
    (hq : q = levelQ w i b c d k) (hk : q ≤ k) (hv : 0 < q)
    (hf : F = width w c d k q) (ha : A = k-q) (hr : r = b+i-A) :
    r ≤ F+m-k-A ∧ b = min r F ∧ i = A+(r-min r F) := by
  unfold levelQ at hq
  unfold width at hf
  dsimp only at hf
  omega

theorem corner_slot (h₁ : m+w ≤ a+R) (h₂ : 2*w ≤ m+R)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ) (hy : R < C+2*D)
    (hw : B+2*C+3*D ≤ w) (hk : k+B = w-(2*c+3*d)+t)
    (ht : t ≤ c) (hj : 2*t+2*δ ≤ q) (hv : q = v+δ)
    (hf : F = width w c d k q) (ha : A = k-q) :
    2*c+3*d ≤ w ∧ q ≤ k ∧ 2*k ≤ m+q ∧ F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d) ∧
    m-k+F+c+d ≤ a ∧
    F+m-k-A+1+2*(w-(2*C+3*D))+2*v = m+1+3*B+min t B := by
  have h : 2*c+3*d ≤ w := by omega
  have h₃ : 2*q ≤ k+t+δ := by omega
  have h₄ : 2*k ≤ m+q := by omega
  unfold width at hf
  dsimp only at hf
  have h₅ : F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d) := by omega
  exact ⟨h,by omega,h₄,h₅,by omega,by omega⟩

theorem recover_slot (hw : 2*c+3*d ≤ w) (hk : q ≤ k) (hm : 2*k ≤ m+q)
    (hf : F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d))
    (ha : A = k-q) (hg : m-k+F+c+d ≤ a) (hr : r ≤ F+m-k-A)
    (hb : b = min r F) (hi : i = A+(r-min r F)) :
    q = levelQ w i b c d k ∧ i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧
    i+k ≤ m ∧ r = b+i-A := by
  unfold levelQ
  omega
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

abbrev Layer := Σ _u : Triple, Σ _v : ℕ,ℕ
def high (w : ℕ) (u : Token) :=
  0 < levelQ w (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1)
def bands (w z p R m : ℕ) : Finset Layer :=
  (dropped w z p R).sigma fun ⟨B,C,D⟩ =>
    (Icc 1 (C+D)).sigma fun v => range (slots m w z B C D v)
def walk (w z i b c d k : ℕ) : Layer :=
  let q := levelQ w i b c d k
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  ⟨(w-(2*c+3*d)+t-k,c+q-t-2*δ,d+δ),q-δ,b+i-(k-q)⟩
def retrace (w z B C D v r : ℕ) : Token :=
  let δ := v-C
  let q := v+δ
  let t := tooth z C D v
  let c := C+2*δ+t-q
  let d := D-δ
  let k := w-(2*c+3*d)+t-B
  let F := width w c d k q
  ⟨vec (k-q+(r-min r F)) (min r F) c d,k-1⟩

theorem walk_to (h : Rim a w z p R m)
    (hx : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m)
    (hq : 0 < levelQ w i b c d (k+1)) :
    let y := walk w z i b c d (k+1)
    y ∈ bands w z p R m ∧
      retrace w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2 = ⟨vec i b c d,k⟩ := by
  obtain ⟨_,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩ := vanish_mem.mp hx
  let q := levelQ w i b c d (k+1)
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  let B := w-(2*c+3*d)+t-(k+1)
  let C := c+q-t-2*δ
  let D := d+δ
  let v := q-δ
  let r := b+i-(k+1-q)
  have ht : t = min c (min (z-d) (q/2)) := rfl
  have hj : δ = min (z-d) (q/2)-t := rfl
  obtain ⟨jv,tv,qv,cc,dd,vv,pos⟩ := turn_forward (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
  obtain ⟨ww,pp,kk⟩ := face_forward (B:=B) hw (by omega : 1 ≤ k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
  change R < c+2*d+q-t at hy
  have y : R < C+2*D := by unfold D; omega
  have hd : D = d+δ := rfl
  obtain ⟨_,qk,_,_,_,price⟩ := corner_slot h.room h.broad cc hd y ww kk
    (by omega) (by omega) qv rfl rfl
  obtain ⟨sr,br,ir⟩ := corner_width (r:=r) hw hm (show q = _ from rfl) qk hq rfl rfl rfl
  change (⟨(B,C,D),v,r⟩ : Layer) ∈ bands w z p R m ∧ retrace w z B C D v r = _
  constructor
  · rw [bands,mem_sigma,mem_drop]
    refine ⟨⟨ww,dd,pp,y⟩,?_⟩
    change (⟨v,r⟩ : Σ _ : ℕ,ℕ) ∈ (Icc 1 (C+D)).sigma _
    rw [mem_sigma,mem_Icc,mem_range,slots,←tv]
    dsimp only
    exact ⟨⟨pos hq,vv⟩,by omega⟩
  have ci : C+2*δ+t-q=c := by omega
  have di : D-δ=d := by omega
  have ki : w-(2*c+3*d)+t-B=k+1 := by omega
  unfold retrace
  dsimp only
  rw [←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

theorem trace_to (h : Rim a w z p R m)
    (hx : (⟨(B,C,D),v,r⟩ : Layer) ∈ bands w z p R m) :
    let u := retrace w z B C D v r
    u ∈ (vanished a w z p R m).filter (high w) ∧
      walk w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1) = ⟨(B,C,D),v,r⟩ := by
  simp only [bands,mem_sigma,mem_drop,mem_Icc,mem_range] at hx
  obtain ⟨⟨hw,hz,hp,hy⟩,⟨vp,vn⟩,hr⟩ := hx
  let δ := v-C
  let q := v+δ
  let t := tooth z C D v
  let c := C+2*δ+t-q
  let d := D-δ
  let k := w-(2*c+3*d)+t-B
  let F := width w c d k q
  let b := min r F
  let i := k-q+(r-b)
  have qv : q = v+δ := rfl
  have qp : 1 ≤ q := by omega
  obtain ⟨ht,hj,hc,hd,hz'⟩ := turn_back (t:=t) (δ:=δ) (c:=c) (d:=d) rfl rfl hz vn rfl rfl
  obtain ⟨_,pp,kk,ke,h₁,h₂,h₃,h₄⟩ := face_back (k:=k) hw hp ht hj hc hd rfl qp
  obtain ⟨ww,qk,hk,hf,hg,price⟩ := corner_slot (F:=F) h.room h.broad hc hd hy hw ke
    (by omega) (by omega) qv rfl rfl
  have bound : r ≤ F+m-k-(k-q) := by
    unfold slots at hr
    change m+1+3*B+min t B-(2*(w-(2*C+3*D))+2*v) > r at hr
    omega
  obtain ⟨eq,ha,wb,hm,ri⟩ := recover_slot (b:=b) (i:=i) ww qk hk hf rfl hg bound rfl rfl
  change (⟨vec i b c d,k-1⟩ : Token) ∈ (vanished a w z p R m).filter (high w) ∧
    walk w z i b c d (k-1+1) = _
  rw [mem_filter,vanish_mem]
  change (_ ∧ 0 < levelQ w i b c d (k-1+1)) ∧ _
  rw [Nat.sub_add_cancel kk,←eq]
  constructor
  · exact ⟨⟨ha,wb,hz',pp,hm,h₁,h₂,h₃,h₄,by
      rw [show depthT z c d (v+δ) = t from ht.symm]
      omega⟩,qp⟩
  have tv : depthT z c d q = t := ht.symm
  have jv : min (z-d) (q/2)-t = δ := hj.symm
  have vq : q-δ=v := by omega
  have ci : c+q-t-2*δ=C := by omega
  have bi : w-(2*c+3*d)+t-k=B := by omega
  unfold walk
  dsimp only
  rw [←eq,tv,jv,vq,ci,bi,←hd,←ri]

theorem high_card (h : Rim a w z p R m) :
    #((vanished a w z p R m).filter (high w)) = #(bands w z p R m) := by
  refine card_bij' (fun u _ => walk w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1))
    (fun y _ => retrace w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    exact (walk_to h (by rw [vec_id];exact hx) hq).1
  · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
    exact (trace_to h hy).1
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    have he := (walk_to (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k)
      h (by rw [vec_id];exact hx) hq).2
    rw [vec_id] at he
    exact he
  · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
    exact (trace_to h hy).2
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def lowerBands (w z p R m : ℕ) : Finset Layer :=
  (dropped w z p R).sigma fun x =>
    (range x.1).sigma fun k => Icc (k+1) (m-(k+1))

theorem low_card (h : Rim a w z p R m) :
    #((vanished a w z p R m).filter (fun u => ¬high w u)) = #(lowerBands w z p R m) := by
  have ha := h.room
  refine card_bij' (fun u _ => ⟨(w-(u.1 1+2*u.1 2+3*u.1 3),u.1 2,u.1 3),u.2,u.1 0⟩)
    (fun y _ => ⟨vec y.2.2 (w-(y.1.1+2*y.1.2.1+3*y.1.2.2)) y.1.2.1 y.1.2.2,y.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    obtain ⟨_,hw,hz,hp,hm,_,_,_,_,hy⟩ := vanish_mem.mp
      (show (⟨vec (x 0) (x 1) (x 2) (x 3),k⟩ : Token) ∈ vanished a w z p R m by
        rw [vec_id];exact hx)
    change ¬ 0 < levelQ w (x 0) (x 1) (x 2) (x 3) (k+1) at hq
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop]
    unfold depthT levelQ at *
    omega
  · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop] at hy
    have he : levelQ w i (w-(B+2*C+3*D)) C D (k+1) = 0 := by unfold levelQ;omega
    rw [mem_filter,vanish_mem]
    change (_ ∧ ¬0 < levelQ w i (w-(B+2*C+3*D)) C D (k+1))
    rw [he]
    simp only [depthT]
    omega
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,_⟩ := mem_filter.mp hu
    have hw := (Hinge.inside.mp (mem_sigma.mp hx).1).2.1
    rw [ord_eq] at hw
    dsimp only at hw
    change (⟨vec (x 0) (w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)) (x 2) (x 3),k⟩ : Token) = _
    rw [show w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)=x 1 by omega,vec_id]
  · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop] at hy
    change (⟨(w-(w-(B+2*C+3*D)+2*C+3*D),C,D),k,i⟩ : Layer) = _
    rw [show w-(w-(B+2*C+3*D)+2*C+3*D)=B by omega]
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}
def forgotten (a w z p R : ℕ) := (Hinge.pool a w z p).filter fun x => R < x 2+2*x 3

theorem base (h : Rim a w z p R m) :
    (∑ x ∈ forgotten a w z p R,(m-x 0)) = #(dropped w z p R) * Hinge.tri m := by
  let s := (dropped w z p R).sigma fun y => range (a+1-(y.1+y.2.1+y.2.2))
  have e : (∑ x ∈ forgotten a w z p R,(m-x 0)) = ∑ y ∈ s,(m-y.2) := by
    refine sum_bij' (fun x _ => ⟨(x 1,x 2,x 3),x 0⟩)
      (fun y _ => vec y.2 y.1.1 y.1.2.1 y.1.2.2) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq] at hx
      simp only [s,mem_sigma,mem_range,mem_drop]
      omega
    · rintro ⟨⟨b,c,d⟩,i⟩ hy
      simp only [s,mem_sigma,mem_range,mem_drop] at hy
      rw [forgotten,mem_filter,Hinge.inside,ord_eq,deg_eq]
      change (i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧ R < c+2*d
      omega
    · intro x _
      exact vec_id x
    · rintro ⟨⟨b,c,d⟩,i⟩ _
      rfl
    · intro x _
      rfl
  rw [e]
  unfold s
  rw [sum_sigma,←smul_eq_mul,←sum_const]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  have hh := h.room
  rw [mem_drop] at hy
  rw [Hinge.tri_eq,Hinge.triangle]
  symm
  exact sum_subset (range_mono (by dsimp only;omega)) fun i _ hi => by rw [mem_range] at hi;omega

theorem per_point (x : Shape) :
    Hinge.charge w z p m x + #(Ico (useNew w z p R m x) (useOld w z p m x)) =
    (if x 2+2*x 3 ≤ R then released w z p R m x else 0) +
    (if R < x 2+2*x 3 then m-x 0 else 0) := by
  rw [Nat.card_Ico,Hinge.charge,Tickets.Joint.fee,Tickets.Joint.saved,useNew,useOld,
    released,Tickets.Fourth.fee,Tickets.Fourth.saved,Tickets.Fourth.capGain]
  generalize Tickets.pairedGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3)) = u
  let g := min (2*(R-(x 2+2*x 3))) ((R-(x 2+2*x 3))+min (z-x 3) (x 2))
  generalize min (x 0+g) (min ((w-(x 1+2*x 2+3*x 3))+g) ((w-(x 1+2*x 2+3*x 3))+(x 1+g)/2)) = v
  split <;> split <;> omega

theorem delta (h : Rim a w z p R m) :
    Hinge.bill a w z p m + #(vanished a w z p R m) =
    flat a w z p R m + #(dropped w z p R)*Hinge.tri m := by
  rw [Hinge.bill_eq h.third,vanished,card_sigma,←sum_add_distrib,←base h,flat,physical,
    forgotten,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun x _ => per_point x
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

theorem ladder (h : 2*b ≤ m) :
    ∑ i ∈ range b,(m+1-2*(i+1)) = b*(m-b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih (by omega)]
    zify [show b ≤ m by omega,show b+1 ≤ m by omega,show 2*(b+1) ≤ m+1 by omega]
    ring

theorem ladder' (h : 2*b ≤ m) :
    ∑ i ∈ Icc 1 b,(m+1-2*i) = b*(m-b) := by
  have he : Icc 1 b = Ico 1 (b+1) := by ext x;simp only [mem_Icc,mem_Ico];omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel,←ladder h]
  exact sum_congr rfl fun i _ => by rw [add_comm 1 i]

def plus (z b c d : ℕ) := ∑ v ∈ Icc 1 (c+d),min (tooth z c d v) b

theorem levels (h : Rim a w z p R m) (hb : (b,c,d) ∈ dropped w z p R) :
    (∑ v ∈ Icc 1 (c+d), slots m w z b c d v) =
      (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d)) + plus z b c d := by
  have hh := h.broad
  rw [mem_drop] at hb
  have hl : 2*(c+d) ≤ m+3*b-2*(w-(2*c+3*d)) := by omega
  rw [←ladder' hl,plus,←sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_Icc] at hv
  unfold slots
  omega

theorem lows (h : Rim a w z p R m) (hb : (b,c,d) ∈ dropped w z p R) :
    (∑ k ∈ range b,#(Icc (k+1) (m-(k+1)))) = b*(m-b) := by
  have hh := h.broad
  rw [mem_drop] at hb
  rw [←ladder (by omega : 2*b ≤ m)]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [Nat.card_Icc]
  omega

def excessIndex (R c d : ℕ) := c+2*d-(R+1)

def extra (w z p R : ℕ) : Finset Layer := (dropped w z p R).sigma fun ⟨b,c,d⟩ =>
  (Icc 1 (c+d)).sigma fun v => Icc 1 (min (tooth z c d v) b)
def moved (w z p R : ℕ) : Finset Layer := (dropped w z p R).sigma fun ⟨_,c,d⟩ =>
  (Icc 1 (excessIndex R c d)).sigma fun r => Icc (2*r) (c+d)

theorem extra_card (h : Rim a w z p R m) :
    #(extra w z p R) = #(moved w z p R) := by
  have h₁ := h.first
  have h₂ := h.second
  refine card_bij'
    (fun y _ => ⟨(y.1.1-y.2.2,y.1.2.1-y.2.2,y.1.2.2+y.2.2),y.2.2,y.2.1⟩)
    (fun y _ => ⟨(y.1.1+y.2.1,y.1.2.1+y.2.1,y.1.2.2-y.2.1),y.2.2,y.2.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
    simp only [extra,moved,mem_sigma,mem_Icc,mem_drop,tooth,excessIndex] at hy ⊢
    omega
  · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
    simp only [extra,moved,mem_sigma,mem_Icc,mem_drop,tooth,excessIndex] at hy ⊢
    omega
  · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
    simp only [extra,mem_sigma,mem_Icc,mem_drop,tooth] at hy
    change (⟨(b-r+r,c-r+r,d+r-r),v,r⟩ : Layer) = _
    rw [Nat.sub_add_cancel (by omega : r ≤ b),Nat.sub_add_cancel (by omega : r ≤ c),
      Nat.add_sub_cancel]
  · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
    simp only [moved,mem_sigma,mem_Icc,mem_drop,excessIndex] at hy
    change (⟨(b+r-r,c+r-r,d-r+r),r,v⟩ : Layer) = _
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.sub_add_cancel (by omega : r ≤ d)]

theorem plus_sum (h : Rim a w z p R m) :
    (∑ y ∈ dropped w z p R,plus z y.1 y.2.1 y.2.2) =
    ∑ y ∈ dropped w z p R,excessIndex R y.2.1 y.2.2 * ((y.2.1+y.2.2)-excessIndex R y.2.1 y.2.2) := by
  have h₁ := h.first
  have h₂ := h.second
  trans #(extra w z p R)
  · rw [extra,card_sigma]
    refine sum_congr rfl ?_
    rintro ⟨b,c,d⟩ hy
    simp only [card_sigma,Nat.card_Icc,Nat.add_sub_cancel,plus]
  rw [extra_card h,moved,card_sigma]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  rw [mem_drop] at hy
  simp only [card_sigma,Nat.card_Icc]
  exact ladder' (by unfold excessIndex;omega)
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def countAt (w R m b c d : ℕ) :=
  (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d)) +
  excessIndex R c d * (c+d-excessIndex R c d) + b*(m-b)

theorem vanished_eq (h : Rim a w z p R m) :
    #(vanished a w z p R m) =
      ∑ y ∈ dropped w z p R,countAt w R m y.1 y.2.1 y.2.2 := by
  rw [←card_filter_add_card_filter_not (high w),high_card h,low_card h,bands,lowerBands,
    card_sigma,card_sigma]
  simp only [countAt,sum_add_distrib]
  rw [←plus_sum h]
  congr 1
  · rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,d⟩ hy
    simp only [card_sigma,card_range]
    exact levels h hy
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  rw [card_sigma]
  exact lows h hy

def flipWeight (b c d : ℕ) : ℤ := 4*((c:ℤ)+d)*b
def flip (w : ℕ) (y : Triple) : Triple := (w-(y.1+2*y.2.1+3*y.2.2),y.2)

theorem reflected (w z p R : ℕ) :
    (∑ y ∈ dropped w z p R,flipWeight (flip w y).1 y.2.1 y.2.2) =
    ∑ y ∈ dropped w z p R,flipWeight y.1 y.2.1 y.2.2 := by
  have hf (y : Triple) (hy : y ∈ dropped w z p R) : flip w y ∈ dropped w z p R := by
    rcases y with ⟨b,c,d⟩
    simp only [flip,mem_drop,Prod.mk.injEq] at hy ⊢
    omega
  have hinv (y : Triple) (hy : y ∈ dropped w z p R) : flip w (flip w y) = y := by
    rcases y with ⟨b,c,d⟩
    rw [mem_drop] at hy
    change (w-(w-(b+2*c+3*d)+2*c+3*d),c,d) = _
    rw [show w-(w-(b+2*c+3*d)+2*c+3*d)=b by omega]
  exact sum_bij' (fun y _ => flip w y) (fun y _ => flip w y) hf hf hinv hinv (fun _ _ => rfl)

def lostPrice (m R b c d : ℕ) :=
  credit2 m (R+1-d:ℕ) (excessIndex R c d) b

theorem balance_at (h : Rim a w z p R m) (hy : (b,c,d) ∈ dropped w z p R) :
    2*(countAt w R m b c d:ℤ)+lostPrice m R b c d+flipWeight (w-(b+2*c+3*d)) c d =
      2*(Hinge.tri m:ℤ)+flipWeight b c d := by
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.broad
  rw [mem_drop] at hy
  have he : 2*(Hinge.tri m:ℤ) = (m:ℤ)*(m+1) := by
    rw [Hinge.tri_eq]
    exact_mod_cast Hinge.triangle_twice m
  rw [he]
  unfold countAt lostPrice flipWeight credit2 excessIndex
  push_cast [Nat.cast_sub (by omega : b ≤ m),Nat.cast_sub (by omega : d ≤ R+1),
    Nat.cast_sub (by omega : 2*c+3*d ≤ w),Nat.cast_sub (by omega : b+2*c+3*d ≤ w),
    Nat.cast_sub (by omega : R+1 ≤ c+2*d),Nat.cast_sub (by omega : c+2*d-(R+1) ≤ c+d),
    Nat.cast_sub (by omega : 2*(w-(2*c+3*d)) ≤ m+3*b),
    Nat.cast_sub (by omega : c+d ≤ m+3*b-2*(w-(2*c+3*d)))]
  ring

theorem balance (h : Rim a w z p R m) :
    2*(#(vanished a w z p R m):ℤ) +
      (∑ y ∈ dropped w z p R,lostPrice m R y.1 y.2.1 y.2.2) =
    2*((#(dropped w z p R)*Hinge.tri m:ℕ):ℤ) := by
  apply add_right_cancel (b:=(∑ y ∈ dropped w z p R,flipWeight y.1 y.2.1 y.2.2))
  rw [vanished_eq h,Nat.cast_sum,mul_sum,←sum_add_distrib]
  conv_lhs => rw [←reflected]
  rw [←sum_add_distrib]
  have he : 2*((#(dropped w z p R)*Hinge.tri m:ℕ):ℤ) =
      ∑ _y ∈ dropped w z p R,2*(Hinge.tri m:ℤ) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
    ring
  rw [he,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  exact balance_at h hy
end Pine71.Bevel.Tilt
end

noncomputable section
namespace Pine71.Bevel.Tilt
open Finset
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

abbrev RootIndex := Σ _j : ℕ,Σ _i : ℕ,ℕ
def corner (B H : ℕ) : Finset RootIndex :=
  (range (min B H+1)).sigma fun j =>
    (range (min ((B-j)/2) (H-j)+1)).sigma fun i => range ((B-j)-2*i+1)

theorem reindex (h : Rim a w z p R m) :
    (∑ y ∈ dropped w z p R,lostPrice m R y.1 y.2.1 y.2.2) = rebate2 w z p R m := by
  let B := w+z-(2*R+2)
  let H := p+z-(R+1)
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.top
  have h₄ := h.side
  trans ∑ y ∈ corner B H,credit2 m (R+1-z+y.1:ℕ) y.2.1 y.2.2
  · refine sum_bij'
      (fun x _ => ⟨z-x.2.2,excessIndex R x.2.1 x.2.2,x.1⟩)
      (fun y _ => (y.2.2,R+1+y.2.1-2*(z-y.1),z-y.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨b,c,d⟩ hy
      simp only [corner,mem_drop,mem_sigma,mem_range,excessIndex,B,H] at hy ⊢
      omega
    · rintro ⟨j,i,b⟩ hy
      simp only [corner,mem_drop,mem_sigma,mem_range,B,H] at hy ⊢
      omega
    · rintro ⟨b,c,d⟩ hy
      rw [mem_drop] at hy
      change (b,R+1+excessIndex R c d-2*(z-(z-d)),z-(z-d)) = _
      rw [show z-(z-d)=d by omega,show R+1+excessIndex R c d-2*d=c by unfold excessIndex;omega]
    · rintro ⟨j,i,b⟩ hy
      simp only [corner,mem_sigma,mem_range,B,H] at hy
      change (⟨z-(z-j),excessIndex R (R+1+i-2*(z-j)) (z-j),b⟩ : RootIndex) = _
      rw [show z-(z-j)=j by omega,show excessIndex R (R+1+i-2*(z-j)) (z-j)=i by unfold excessIndex;omega]
    · rintro ⟨b,c,d⟩ hy
      rw [mem_drop] at hy
      change credit2 m (R+1-d:ℕ) (excessIndex R c d) b = credit2 m (R+1-z+(z-d):ℕ) _ _
      rw [show R+1-z+(z-d)=R+1-d by omega]
  simp only [corner,sum_sigma,rebate2,loss2,plane2,B,H]

theorem rebate (h : Rim a w z p R m) (n : packed36 w z p R m = 36*(C:ℤ)) :
    cut a w z p R m C := by
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [packed_eq] at n
  have h₂ := delta h
  unfold cut
  omega
end Pine71.Bevel.Tilt
end
end UnitTiltRim7113
end PackP16TiltCost7113

section PackP16TiltRank7113
set_option linter.all false
set_option Elab.async false

section UnitTiltRank7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Bevel.Tilt
open Pine71.Contact Koala73.Geometry.HalyardP16 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D l k q t δ v r A F : ℕ}

/-- Charge each lost unit against one of the last three exponents of an
omitted monomial. The first b positions carry the zero levels, and the
remaining c+d positions carry the positive levels. -/
def roomFor (a w z p R : ℕ) :=
  (forgotten a w z p R).sigma fun x => range (x 1+x 2+x 3)

def place (w z : ℕ) (u : Token) : Token :=
  let x := u.1
  let k := u.2+1
  if levelQ w (x 0) (x 1) (x 2) (x 3) k = 0 then
    ⟨vec (x 0-k) (x 1+k) (x 2) (x 3),u.2⟩
  else
    let y := walk w z (x 0) (x 1) (x 2) (x 3) k
    let C := y.1.2.1
    let D := y.1.2.2
    let b := w-(2*C+3*D)-y.1.1
    ⟨vec y.2.2 b C D,b+(y.2.1-1)⟩

def takeBack (w z : ℕ) (u : Token) : Token :=
  let x := u.1
  if u.2 < x 1 then
    ⟨vec (x 0+(u.2+1)) (x 1-(u.2+1)) (x 2) (x 3),u.2⟩
  else retrace w z (w-(2*x 2+3*x 3)-x 1) (x 2) (x 3) (u.2-x 1+1) (x 0)

theorem placed_vec (hx : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m) :
    let u := (⟨vec i b c d,k⟩ : Token)
    place w z u ∈ roomFor a w z p R ∧ takeBack w z (place w z u) = u := by
  dsimp only
  by_cases h0 : levelQ w i b c d (k+1) = 0
  · obtain ⟨ha,hw,hz,hp,_,_,_,_,_,hy⟩ := vanish_mem.mp hx
    unfold place
    change (if levelQ w i b c d (k+1) = 0 then _ else _) ∈ _ ∧ _
    simp only [show levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1) = 0 from h0, h0, if_true]
    change (⟨vec (i-(k+1)) (b+(k+1)) c d,k⟩ : Token) ∈ roomFor a w z p R ∧ _
    rw [roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
    change (((i-(k+1)+(b+(k+1))+c+d ≤ a ∧ b+(k+1)+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧
      R < c+2*d) ∧ k < b+(k+1)+c+d) ∧ _
    change R < c+2*d+levelQ w i b c d (k+1)-depthT z c d (levelQ w i b c d (k+1)) at hy
    rw [h0] at hy
    unfold depthT at hy
    unfold levelQ at h0
    refine ⟨by omega,?_⟩
    change (if k < b+(k+1) then (⟨vec (i-(k+1)+(k+1)) (b+(k+1)-(k+1)) c d,k⟩ : Token) else _) = _
    rw [if_pos (by omega),Nat.sub_add_cancel (by omega),Nat.add_sub_cancel]
  have hq : 0 < levelQ w i b c d (k+1) := Nat.pos_of_ne_zero h0
  obtain ⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩ := vanish_mem.mp hx
  let q := levelQ w i b c d (k+1)
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  let B := w-(2*c+3*d)+t-(k+1)
  let C := c+q-t-2*δ
  let D := d+δ
  let v := q-δ
  let r := b+i-(k+1-q)
  have ht : t = min c (min (z-d) (q/2)) := rfl
  have hj : δ = min (z-d) (q/2)-t := rfl
  obtain ⟨jv,tv,qv,cc,dd,vv,pos⟩ := turn_forward (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
  obtain ⟨ww,pp,kk⟩ := face_forward (B:=B) hw (by omega : 1 ≤ k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
  change R < c+2*d+q-t at hy
  have y : R < C+2*D := by unfold D; omega
  have hd : D = d+δ := rfl

  have qk : q ≤ k+1 := by change 3*q ≤ 2*(k+1) at h₁; omega
  obtain ⟨sr,br,ir⟩ := corner_width (r:=r) hw hm (show q = _ from rfl) qk hq rfl rfl rfl
  let b' := w-(2*C+3*D)-B
  have pv := pos hq
  have rev : w-(2*C+3*D)-b'=B := by unfold b';omega
  have degree : r+b'+C+D ≤ a := by
    have hh : k+1-q ≤ i := by unfold q levelQ;omega
    unfold b' r
    omega
  have e : place w z ⟨vec i b c d,k⟩ = ⟨vec r b' C D,b'+(v-1)⟩ := by
    unfold place
    dsimp only
    rw [if_neg (show ¬levelQ w (vec i b c d 0) (vec i b c d 1) (vec i b c d 2) (vec i b c d 3) (k+1) = 0 from h0)]
    rfl
  rw [e]
  constructor
  · rw [roomFor,mem_sigma,forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq,mem_range]
    change ((r+b'+C+D ≤ a ∧ b'+2*C+3*D ≤ w ∧ D ≤ z ∧ C+D ≤ p) ∧
      R < C+2*D) ∧ b'+(v-1) < b'+C+D
    exact ⟨⟨⟨degree,by unfold b';omega,dd,pp⟩,y⟩,by omega⟩
  change (if b'+(v-1) < b' then _ else retrace w z (w-(2*C+3*D)-b') C D (b'+(v-1)-b'+1) r) = _
  rw [if_neg (by omega),rev,show b'+(v-1)-b'+1=v by omega]
  have ci : C+2*δ+t-q=c := by omega
  have di : D-δ=d := by omega
  have ki : w-(2*c+3*d)+t-B=k+1 := by omega
  unfold retrace
  dsimp only
  rw [←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]

theorem placed {u : Token} (hx : u ∈ vanished a w z p R m) :
    place w z u ∈ roomFor a w z p R ∧ takeBack w z (place w z u) = u := by
  rcases u with ⟨x,k⟩
  have hh := placed_vec (a:=a) (w:=w) (z:=z) (p:=p) (R:=R) (m:=m)
    (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k) (by rw [vec_id];exact hx)
  rwa [vec_id] at hh

theorem lost_le (a w z p R m : ℕ) :
    #(vanished a w z p R m) ≤ ∑ x ∈ forgotten a w z p R,(x 1+x 2+x 3) := by
  have aux : #(vanished a w z p R m) ≤ #(roomFor a w z p R) := by
    refine card_le_card_of_injOn (place w z) (fun x hx => (placed hx).1) ?_
    intro x hx y hy e
    exact (placed hx).2.symm.trans ((congrArg (takeBack w z) e).trans (placed hy).2)
  simpa only [roomFor,card_sigma,card_range] using aux

def capacity (a w z p R n : ℕ) :=
  ∑ x ∈ physical a w z p R,(n-x.degree)

theorem ceiling {n : ℕ} (h : DoubleCut.BalancedC a w z p n) (R : ℕ) :
    flat a w z p R n ≤ capacity a w z p R n := by
  have split : DoubleCut.amount a w z p n + #(vanished a w z p R n) =
      flat a w z p R n + ∑ x ∈ forgotten a w z p R,(n-x 0) := by
    rw [DoubleCut.amount,vanished,card_sigma,←sum_add_distrib,flat,physical,forgotten,
      sum_filter,sum_filter,←sum_add_distrib]
    exact sum_congr rfl fun x _ => per_point x
  have h₁ : Hinge.space a w z p 1 n = capacity a w z p R n +
      ∑ x ∈ forgotten a w z p R,(n-x.degree) := by
    rw [Hinge.space,capacity,physical,forgotten,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [one_mul];split_ifs <;>omega
  have h₂ : (∑ x ∈ forgotten a w z p R,(n-x 0)) =
      (∑ x ∈ forgotten a w z p R,(n-x.degree)) +
      ∑ x ∈ forgotten a w z p R,(x 1+x 2+x 3) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hd := (Hinge.inside.mp (mem_filter.mp hx).1).1
    have hh := h.1
    rw [deg_eq] at hd ⊢
    omega
  have hm := lost_le a w z p R n
  have hn := h.2
  omega

open MvPolynomial Module Koala73.PinePivot16
open Layers Raw Census
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {n L q₀ : ℕ}
  {F G : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
def tag4 (i : Coord) := i.val-1

theorem tag4_eq (x : Shape) : Finsupp.weight tag4 x = x 2+2*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [smul_eq_mul,tag4,Fin.sum_univ_succ]
  omega

def cell (k : Type) [Field k] (a w z q₀ R : ℕ) : Submodule k (Form k) :=
  (restrictSupport (Polynomial k) (↑(physical a w z q₀ R) : Set Shape)).restrictScalars k

theorem member : F ∈ cell k a w z q₀ R ↔ ∀ x ∈ F.support,x ∈ physical a w z q₀ R :=
  mem_restrictSupport_iff (Polynomial k)

theorem caps : F ∈ cell k a w z q₀ R ↔ F ∈ DoubleCut.cell k a w z q₀ ∧ WeightCap tag4 R F := by
  rw [member,DoubleCut.member]
  constructor
  · intro hf
    exact ⟨fun x hx => (mem_filter.mp (hf x hx)).1,fun x hx => by
      rw [tag4_eq];exact (mem_filter.mp (hf x hx)).2⟩
  · rintro ⟨hf,hg⟩
    exact fun x hx => mem_filter.mpr ⟨hf x hx,by rw [←tag4_eq];exact hg x hx⟩

theorem stable_cap {g : Form k →ₐ[Polynomial k] Form k}
    (hg : Contact.Stable g) (hF : F ∈ cell k a w z q₀ R) : g F ∈ cell k a w z q₀ R := by
  rw [caps] at hF ⊢
  refine ⟨DoubleCut.stable_cap hg hF.1,hF.2.substitute g.toRingHom (fun c => ?_) (fun i => ?_)⟩
  · exact (show g (cc c) = cc c from algHom_C ..).symm ▸ WeightCap.const c
  · intro x hx
    obtain ⟨hd,hw,_⟩ := entry.mp (mem_box.mp (hg i) x hx)
    rw [tag4_eq,tag4]
    rw [ord_eq] at hw
    rw [deg_eq] at hd
    omega

theorem normal_cap (α β : k) (s₀ : Scales k) (hF : F ∈ cell k a w z q₀ R) :
    normalized α β s₀ F ∈ cell k a w z q₀ R :=
  stable_cap (g:=dilation α 0) (dilation_stable α 0)
    (stable_cap (g:=recover β s₀.A s₀.B) (recover_stable β s₀.A s₀.B) hF)

theorem series_cap {g : Shape → ℕ} (hf : F ∈ seriesSpace k (physical a w z q₀ R) g) :
    F ∈ cell k a w z q₀ R :=
  member.mpr fun x hx => (series_mem.mp hf x hx).1

theorem relax {g : Shape → ℕ} (hf : F ∈ seriesSpace k (physical a w z q₀ R) g) :
    F ∈ seriesSpace k (Contact.entries a w w) g :=
  DoubleCut.relax (series_mem.mpr fun x hx =>
    ⟨DoubleCut.member.mp (caps.mp (series_cap hf)).1 _ hx,(series_mem.mp hf _ hx).2⟩)

def area (α β : k) (a w z q₀ R L m : ℕ) : Submodule k (Image α m) :=
  ((Bevel.frame k a w z q₀ L) ⊓ cell k a w z q₀ R).map (channel α β m)

theorem area_le (α β : k) (a w z q₀ R L m : ℕ) :
    area α β a w z q₀ R L m ≤ targets α a w z q₀ R L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  refine Submodule.sum_mem _ fun x hx => mono_tile α β m ?_ _
  obtain ⟨ha,hw,hz,hp,hl⟩ := Bevel.tile.mp (Bevel.member.mp hF.1 x hx)
  exact tile.mpr ⟨ha,hw,hz,hp,(mem_filter.mp (member.mp hF.2 x hx)).2,hl⟩

instance area_finite : Module.Finite k (area α β a w z q₀ R L m) :=
  Module.Finite.of_injective (Submodule.inclusion (area_le ..))
    (Submodule.inclusion_injective _)

theorem area_eq [CharP k 2130706433] (α β : k) (a w z q₀ R L m : ℕ) :
    area α β a w z q₀ R L m = targets α a w z q₀ R L m := by
  apply le_antisymm (area_le ..)
  obtain ⟨s₀⟩ := scales_exist k
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨hx,_⟩ := mem_sigma.mp j.property
  obtain ⟨ha,hw,hz,hp,hr,hl⟩ := tile.mp hx
  refine ⟨liftJet β s₀ (monomial j.val.1 (localX α ^ j.val.2)),⟨?_,?_⟩,
    congrArg (project α m) (lift_form α β s₀ j.val.1 j.val.2)⟩
  · apply Bevel.stable_cap (lift_stable β s₀)
    exact Bevel.member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸
      Bevel.tile.mpr ⟨ha,hw,hz,hp,hl⟩
  · apply stable_cap (lift_stable β s₀)
    exact member.mpr fun y hy => (mem_singleton.mp (support_monomial_subset hy)).symm ▸
      mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hz,hp⟩,hr⟩

theorem wide (hf : F ∈ cell k a w z q₀ R) : F ∈ Bevel.frame k a w z q₀ (2*a) := by
  apply Bevel.member.mpr
  intro x hx
  obtain ⟨ha,hw,hz,hp⟩ := Hinge.inside.mp (mem_filter.mp (member.mp hf x hx)).1
  refine Bevel.tile.mpr ⟨ha,hw,hz,hp,?_⟩
  rw [deg_eq] at ha ⊢
  omega

abbrev PairedC (k : Type) [Field k] (a w z q₀ R m : ℕ) :=
  seriesSpace k (physical a w z q₀ R) ord × seriesSpace k (physical a w z q₀ R) (rest m)

def registerC (α β : k) (s₀ : Scales k) (a w z q₀ R m : ℕ) :
    PairedC k a w z q₀ R m →ₗ[k] Form k where
  toFun v := v.1.val+normalized α β s₀ v.2.val
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,inner_smul,
      map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]

theorem register_applyC (α β : k) (s₀ : Scales k) (v : PairedC k a w z q₀ R m) :
    registerC α β s₀ a w z q₀ R m v = v.1.val+normalized α β s₀ v.2.val := rfl

theorem paired_dimC (k : Type) [Field k] (z q₀ R : ℕ) (hm : a+2*w ≤ m) :
    finrank k (PairedC k a w z q₀ R m) = capacity a w z q₀ R m := by
  letI : Module.Free k (seriesSpace k (physical a w z q₀ R) ord) := Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) ord)
  letI : Module.Free k (seriesSpace k (physical a w z q₀ R) (rest m)) := Module.Free.of_divisionRing k (seriesSpace k (physical a w z q₀ R) (rest m))
  unfold PairedC
  rw [Module.finrank_prod,series_dim,series_dim,←sum_add_distrib,capacity]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hd,hi,_⟩ := Hinge.inside.mp (mem_filter.mp hx).1
  unfold Contact.rest
  omega

theorem high_lowerC [CharP k 2130706433] (α β : k) (z q₀ R : ℕ) (hm : a+2*w ≤ m) :
    capacity a w z q₀ R m ≤ finrank k (area α β a w z q₀ R (2*a) m) := by
  obtain ⟨s₀⟩ := scales_exist k
  let f := (channel α β m).comp (registerC α β s₀ a w z q₀ R m)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₁ : registerC α β s₀ a w z q₀ R m v ∈ LinearMap.ker (channel α β m) :=
      LinearMap.mem_ker.mpr h
    obtain ⟨he,hg⟩ := pair_unique s₀ hm (relax v.1.property) (relax v.2.property) (channel_ker.mp h₁)
    exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
  have hs : LinearMap.range f ≤ area α β a w z q₀ R (2*a) m := by
    rintro _ ⟨v,rfl⟩
    exact ⟨registerC α β s₀ a w z q₀ R m v,⟨wide (Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property))),Submodule.add_mem _ (series_cap v.1.property)
      (normal_cap _ _ _ (series_cap v.2.property))⟩,rfl⟩
  have h := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hf,paired_dimC k z q₀ R hm] at h
  exact h

theorem full_charge (hx : x.degree ≤ a) :
    charge w z q₀ R (2*a) m x = released w z q₀ R m x := by
  unfold charge released
  rw [show offset (2*a) x.degree = 0 by unfold offset;omega]
  rfl

theorem full_tile : tiles a w z q₀ R (2*a) = physical a w z q₀ R := by
  ext x
  rw [tile,physical,mem_filter,Hinge.inside,deg_eq]
  omega

theorem full_price : bill a w z q₀ R (2*a) m = flat a w z q₀ R m := by
  rw [bill,full_tile,flat]
  exact sum_congr rfl fun x hx => full_charge (Hinge.inside.mp (mem_filter.mp hx).1).1

def columnListC (α : k) (a w z q₀ R m : ℕ) (j : ↥(keys a w z q₀ R (2*a) m)) :=
  col α m j.val.1 j.val.2
variable [CharP k 2130706433]
theorem free (h : DoubleCut.BalancedC a w z q₀ n) (R : ℕ) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ R n) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card ↥(keys a w z q₀ R (2*a) n) ≤ finrank k (targets α a w z q₀ R (2*a) n)
  rw [Fintype.card_coe,keys_card,full_price,←area_eq α α]
  exact (ceiling h R).trans (high_lowerC α α z q₀ R h.1)

def liftColumnC (a w z q₀ R : ℕ) (hm : m ≤ n) (j : ↥(keys a w z q₀ R (2*a) m)) :
    ↥(keys a w z q₀ R (2*a) n) :=
  ⟨⟨j.val.1,n-m+j.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.property
    refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
    have hh := mem_range.mp hi
    change n-m+j.val.2 < charge w z q₀ R (2*a) n j.val.1
    change j.val.2 < charge w z q₀ R (2*a) m j.val.1 at hh
    have hd := (tile.mp hx).1
    rw [full_charge hd] at hh ⊢
    unfold released Tickets.Fourth.fee at hh ⊢
    omega⟩

theorem column_injC (a w z q₀ R : ℕ) (hm : m ≤ n) :
    Function.Injective (liftColumnC a w z q₀ R hm) := by
  rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
  have hx : x=y := congrArg (fun j => j.val.1) he
  have hy : n-m+i=n-m+j := congrArg (fun j => j.val.2) he
  subst y
  obtain rfl := Nat.add_left_cancel hy
  rfl

theorem carry_eqC (α : k) (hm : m ≤ n) (j : ↥(keys a w z q₀ R (2*a) m)) :
    columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j) =
      project α n (lineX α^(n-m)*colForm α j.val.1 j.val.2) := by
  rw [←colForm_add]
  rfl

theorem lift_relationC (hm : m ≤ n) (c : ↥(keys a w z q₀ R (2*a) m) → k)
    (hc : ∑ j, c j • columnListC α a w z q₀ R m j = 0) :
    ∑ j, c j • columnListC α a w z q₀ R n (liftColumnC a w z q₀ R hm j) = 0 := by
  let u (j : ↥(keys a w z q₀ R (2*a) m)) := colForm α j.val.1 j.val.2
  have h₀ := (project_rows α m c u).mp hc
  simp_rw [carry_eqC]
  apply (project_rows α n c (fun j => lineX α^(n-m)*u j)).mpr
  simp_rw [←mul_smul_comm,←mul_sum]
  have hh := mul_dvd_mul (dvd_rfl (a:=lineX α^(n-m))) h₀
  rw [←pow_add,Nat.sub_add_cancel hm] at hh
  exact hh

theorem no_slope (h : DoubleCut.BalancedC a w z q₀ n) (R : ℕ) (hm : m ≤ n) (α : k) :
    LinearIndependent k (columnListC α a w z q₀ R m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact Fintype.linearIndependent_iff.mp
    ((free h R α).comp _ (column_injC a w z q₀ R hm)) c (lift_relationC hm c hc)

abbrev Idx (a w z q₀ R L m : ℕ) := ↥(keys a w z q₀ R L m)
def layer (a w z q₀ R L m q : ℕ) := Finset.univ.filter fun j : Idx a w z q₀ R L m =>
  q = j.val.1.degree

theorem degree_at (j : ↥(layer a w z q₀ R L m q)) : q = j.val.val.1.degree :=
  (mem_filter.mp j.property).2

theorem enough (j : ↥(layer a w z q₀ R L m q)) : offset L q ≤ j.val.val.1 0 := by
  rw [congrArg (offset L) (degree_at j)]
  obtain ⟨_,_,_,_,_,he⟩ := tile.mp (mem_sigma.mp j.val.property).1
  rw [deg_eq] at he ⊢
  unfold offset
  omega

def smaller (j : ↥(layer a w z q₀ R L m q)) :
    ↥(keys a w z q₀ R (2*a) (m-offset L q)) :=
  ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
    obtain ⟨hx,hi⟩ := mem_sigma.mp j.val.property
    obtain ⟨ha,hw,hd,hc,hr,_⟩ := tile.mp hx
    have he : (drop (offset L q) j.val.val.1).degree ≤ a := by
      rw [deg_eq] at ha ⊢
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
    refine mem_sigma.mpr ⟨?_,?_⟩
    · rw [full_tile]
      refine mem_filter.mpr ⟨Hinge.inside.mpr ⟨he,?_,hd,hc⟩,hr⟩
      rw [ord_eq] at hw ⊢
      exact hw
    rw [mem_range,full_charge he]
    rw [congrArg (offset L) (degree_at j)]
    exact mem_range.mp hi⟩

theorem smaller_inj : Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (R:=R) (L:=L) (m:=m) (q:=q)) := by
  intro i j he
  have hx := drop_inj (enough i) (enough j) (congrArg (fun u => u.val.1) he)
  have ht : i.val.val.2 = j.val.val.2 := congrArg (fun u => u.val.2) he
  exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))

theorem independent (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (R : ℕ) (α : k) (L : ℕ) :
    LinearIndependent k (fun j : Idx a w z q₀ R L m => col α m j.val.1 j.val.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let f (i : Idx a w z q₀ R L m) := colForm α i.val.1 i.val.2
  let d (i : Idx a w z q₀ R L m) := i.val.1.degree
  have hf (i) : IsHomogeneous (f i) (d i) := by
    rw [show d i = _ from deg_eq i.val.1]
    exact raw_hom ..
  let q := d j
  let I := layer a w z q₀ R L m q
  let v (i : ↥I) := colForm α (smaller i).val.1 (smaller i).val.2
  let b (i : ↥I) := c i.val
  have hs : lineX α ^ m ∣ ∑ i : ↥I, b i • f i.val :=
    cut_rows f d c hf ((project_rows α m c f).mp hc) q
  have hh (i : ↥I) : f i.val = lead α ^ offset L q * v i := drop_form α _ (enough i)
  simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
  have h₀ : lineX α ^ (m-offset L q) ∣ ∑ i, b i • v i := lead_cancel hs
  have hl : LinearIndependent k (fun i : ↥I =>
      columnListC α a w z q₀ R (m-offset L q) (smaller i)) :=
    (no_slope h R ((Nat.sub_le m _).trans hm) α).comp _ smaller_inj
  exact Fintype.linearIndependent_iff.mp hl b ((project_rows α _ b v).mpr h₀)
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem rank (h : DoubleCut.BalancedC a w z q₀ n) (hm : m ≤ n) (R : ℕ) (α β : k) (L : ℕ) :
    finrank k (area α β a w z q₀ R L m) = bill a w z q₀ R L m := by
  rw [area_eq]
  have he := finrank_span_eq_card (independent h hm R α L)
  rw [Fintype.card_coe,keys_card] at he
  exact he

end Pine71.Bevel.Tilt
end
noncomputable section
namespace Pine71.Bevel.Tilt.Ribbon
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ A R : ℕ}
  {x y : Shape} {α β : k}

/-- Keep the homogeneous layers of degree strictly above A and at most n. -/
def band (A n w l q₀ : ℕ) := (Hinge.pool n w l q₀).filter fun x => A < x.degree
theorem in_band : x ∈ band A n w l q₀ ↔
    A < x.degree ∧ x.degree ≤ n ∧ ord x ≤ w ∧ x 3 ≤ l ∧ x 2+x 3 ≤ q₀ := by
  rw [band,mem_filter,Hinge.inside]
  tauto

def labels (A a w l q₀ m : ℕ) :=
  (band A a w l q₀).sigma (fun x => range (Hinge.charge w l q₀ m x))

def price (A a w l q₀ m : ℕ) :=
  ∑ x ∈ band A a w l q₀,Hinge.charge w l q₀ m x

theorem mark_count (A a w l q₀ m : ℕ) : (labels A a w l q₀ m).card = price A a w l q₀ m := by
  simp [labels,card_sigma,price]

def spanCols (α : k) (A a w l q₀ m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(labels A a w l q₀ m) => col α m j.val.1 j.val.2)

instance target_finite : Module.Finite k (spanCols α A a w l q₀ m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem target_bound (α : k) (A a w l q₀ m : ℕ) :
    finrank k (spanCols α A a w l q₀ m) ≤ price A a w l q₀ m := by
  rw [spanCols,←mark_count,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem mark_mem (hx : x ∈ band A a w l q₀) (hi : i < Hinge.charge w l q₀ m x) (α : k) :
    col α m x i ∈ spanCols α A a w l q₀ m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_in (α : k) (h m : ℕ) (ha : A < a+b+c+d ∧ a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hd : d ≤ l) (hc : c+d≤q₀) : project α m ((unitJet α).raw h a b c d) ∈ spanCols α A n w l q₀ m := by
  let q := a+b+c+d
  let U := (spanCols α A n w l q₀ m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  have hz : ∀ v, (unitJet α).t^m ∣ v → v ∈ V := by
    intro v hv
    change project α m (homogeneousComponent q v) ∈ spanCols α A n w l q₀ m
    have hh : project α m (homogeneousComponent q v) = 0 := by
      rw [project_zero]
      change lineX α^m ∣ v at hv
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
      intro i
      rw [coeff_homogeneousComponent]
      split
      · exact hv i
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d≤q₀ → h < Tickets.Joint.fee w l q₀ m a b c d →
      (unitJet α).raw h a b c d ∈ V := by
    intro h a b c d hw hd hc hh
    change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ spanCols α A n w l q₀ m
    rw [homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      exact mark_mem (x:=vec a b c d) (in_band.mpr
        ⟨by rw [deg_eq];exact he ▸ ha.1,by rw [deg_eq];exact he ▸ ha.2,by rw [ord_eq];exact hw,hd,hc⟩) hh α
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Joint.reduce (h:=h) (a:=a) (contact α) hz hs hw hd hc
  change project α m (homogeneousComponent q ((unitJet α).raw h a b c d)) ∈ spanCols α A n w l q₀ m at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

def due (w z p R m : ℕ) (x : Shape) : ℤ :=
  (Hinge.charge w z p m x : ℤ) - if x 2+2*x 3 ≤ R then (released w z p R m x : ℤ) else 0

def refund (A n w z p R m : ℕ) : ℤ := ∑ x ∈ band A n w z p,due w z p R m x

def clipped (A n w z p R m : ℕ) :=
  ((band A n w z p).filter fun x => x 2+2*x 3 ≤ R).sigma fun x => range (released w z p R m x)

def attach (hn : n ≤ s) (j : ↥(clipped A n w z p R m)) :
    ↥(keys s w z p R (2*s) m) := ⟨j.val,by
  obtain ⟨hx,ht⟩ := mem_sigma.mp j.property
  obtain ⟨hy,hr⟩ := mem_filter.mp hx
  obtain ⟨_,hd,hw,hz,hp⟩ := in_band.mp hy
  rw [keys,full_tile,mem_sigma,full_charge (hd.trans hn)]
  exact ⟨mem_filter.mpr ⟨Hinge.inside.mpr ⟨hd.trans hn,hw,hz,hp⟩,hr⟩,ht⟩⟩

theorem nonneg [CharP k 2130706433] (α : k) (h : DoubleCut.BalancedC s w z p t)
    (hm : m ≤ t) (hn : n ≤ s) (A R : ℕ) : 0 ≤ refund A n w z p R m := by
  let f (j : ↥(clipped A n w z p R m)) := col α m j.val.1 j.val.2
  have hi : LinearIndependent k f :=
    (no_slope h R hm α).comp (attach hn) (fun _ _ e => by have h₁ := congrArg Subtype.val e; exact Subtype.ext h₁)
  have hs : Submodule.span k (Set.range f) ≤ spanCols α A n w z p m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨hd,ha,hw,hz,hp⟩ := in_band.mp (mem_filter.mp (mem_sigma.mp j.property).1).1
    rw [deg_eq] at hd ha
    rw [ord_eq] at hw
    exact raw_in α _ _ ⟨hd,ha⟩ hw hz hp
  have he := (Submodule.finrank_mono hs).trans (target_bound ..)
  rw [finrank_span_eq_card hi,Fintype.card_coe,clipped,card_sigma] at he
  simp only [card_range,sum_filter,price] at he
  rw [refund]
  simp only [due,sum_sub_distrib]
  apply sub_nonneg.mpr
  exact_mod_cast he

theorem splitting (h : 3*z ≤ w) (A R m : ℕ) :
    (Hinge.bill A w z p m : ℤ) - flat A w z p R m =
      ∑ x ∈ Hinge.pool A w z p,due w z p R m x := by
  rw [Hinge.bill_eq h,flat,physical,sum_filter]
  simp only [due,sum_sub_distrib,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]

theorem difference (h : 3*z ≤ w) (hl : A ≤ n) (R m : ℕ) :
    refund A n w z p R m =
      ((Hinge.bill n w z p m : ℤ) - flat n w z p R m) -
      ((Hinge.bill A w z p m : ℤ) - flat A w z p R m) := by
  rw [splitting h,splitting h,eq_sub_iff_add_eq,refund,band]
  have e : Hinge.pool A w z p = (Hinge.pool n w z p).filter fun x => ¬ A < x.degree := by
    ext x
    rw [mem_filter,Hinge.inside,Hinge.inside]
    omega
  rw [e,sum_filter_add_sum_filter_not]

theorem light (hp : p+1 ≤ R) (hx : x ∈ band A n w z p) (hd : ¬2 ≤ x 3) :
    due w z p R m x ≤ 0 := by
  have hy := (in_band.mp hx).2.2.2.2
  rw [due,if_pos (by omega),sub_nonpos,Int.ofNat_le]
  exact Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _

theorem shift_due (hr : 4 ≤ R) (hi : q+w ≤ i) (hd : 2 ≤ d) :
    due w z p R m (vec i b c d) =
      due (w-6) (z-2) (p-2) (R-4) (m-q) (vec (i-q) b c (d-2)) := by
  simp only [due,Hinge.charge,Tickets.Joint.fee,Tickets.Joint.saved,
    released,Tickets.Fourth.fee,Tickets.Fourth.saved]
  have ws : w-6-(b+2*c+3*(d-2)) = w-(b+2*c+3*d) := by omega
  have zs : z-2-(d-2) = z-d := by omega
  have ps : p-2-(c+(d-2)) = p-(c+d) := by omega
  have rs : R-4-(c+2*(d-2)) = R-(c+2*d) := by omega
  have cr : c+2*(d-2) ≤ R-4 ↔ c+2*d ≤ R := by omega
  have h₁ : w-(b+2*c+3*d) ≤ i := by omega
  have h₂ : w-(b+2*c+3*d) ≤ i-q := by omega
  change ((m-(i+Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) : ℕ) : ℤ) -
      (if c+2*d ≤ R then ((m-(i+Tickets.Fourth.capGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) (R-(c+2*d))) : ℕ) : ℤ) else 0) =
    ((m-q-(i-q+Tickets.pairedGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2)))) : ℕ) : ℤ) -
      (if c+2*(d-2) ≤ R-4 then ((m-q-(i-q+Tickets.Fourth.capGain (i-q) b c (w-6-(b+2*c+3*(d-2))) (z-2-(d-2)) (p-2-(c+(d-2))) (R-4-(c+2*(d-2)))) : ℕ) : ℤ) else 0)
  rw [ws,zs,ps,rs,gain_tall h₁,gain_tall h₂,tall_gain h₁,tall_gain h₂]
  split_ifs <;> omega

def lower (q : ℕ) (x : Shape) := vec (x 0-q) (x 1) (x 2) (x 3-2)
def raiseBy (q : ℕ) (x : Shape) := vec (x 0+q) (x 1) (x 2) (x 3+2)

theorem shift (ha : q+2*w ≤ A) (hw : 6 ≤ w) (hz : 2 ≤ z) (hp : 2 ≤ p)
    (hr : 4 ≤ R) (hs : p+1 ≤ R) (n m : ℕ) :
    refund A n w z p R m ≤
      refund (A-q-2) (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q) := by
  by_cases h : A ≤ n
  · have hi : ∀ x ∈ band A n w z p,q+w ≤ x 0 := by
      intro x hx
      rw [in_band,ord_eq,deg_eq] at hx
      omega
    unfold refund
    rw [←sum_filter_add_sum_filter_not (band A n w z p) (fun x => 2 ≤ x 3)]
    refine le_trans (add_le_of_nonpos_right (sum_nonpos fun x hx =>
      light hs (mem_filter.mp hx).1 (mem_filter.mp hx).2)) (le_of_eq ?_)
    refine sum_bij' (fun x _ => lower q x) (fun y _ => raiseBy q y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hj := hi x (mem_filter.mp hx).1
      rw [mem_filter,in_band,ord_eq,deg_eq] at hx
      rw [in_band,ord_eq,deg_eq]
      change A-q-2 < x 0-q+x 1+x 2+(x 3-2) ∧ x 0-q+x 1+x 2+(x 3-2) ≤ n-q-2 ∧
        x 1+2*x 2+3*(x 3-2) ≤ w-6 ∧ x 3-2 ≤ z-2 ∧ x 2+(x 3-2) ≤ p-2
      omega
    · intro y hy
      rw [in_band,ord_eq,deg_eq] at hy
      rw [mem_filter,in_band,ord_eq,deg_eq]
      change (A < y 0+q+y 1+y 2+(y 3+2) ∧ y 0+q+y 1+y 2+(y 3+2) ≤ n ∧
        y 1+2*y 2+3*(y 3+2) ≤ w ∧ y 3+2 ≤ z ∧ y 2+(y 3+2) ≤ p) ∧ 2 ≤ y 3+2
      omega
    · intro x hx
      obtain ⟨hx,hd⟩ := mem_filter.mp hx
      have hj := hi x hx
      ext i
      fin_cases i
      · change x 0-q+q = x 0
        omega
      · rfl
      · rfl
      · change x 3-2+2 = x 3
        omega
    · intro y hy
      ext i
      fin_cases i
      · change y 0+q-q = y 0
        omega
      · rfl
      · rfl
      · change y 3+2-2 = y 3
        omega
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact shift_due (b:=x 1) (c:=x 2) hr (hi x hx) hd
  have hempty {a b : ℕ} (hab : b ≤ a) (w z p R m : ℕ) : refund a b w z p R m = 0 := by
    unfold refund
    have e : band a b w z p = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => by rw [in_band] at hx; omega)
    rw [e,sum_empty]
  rw [hempty (le_of_not_ge h),hempty (by omega)]

theorem rim_eq (h : Rim a w z p R m) :
    packed36 w z p R m = 36*((Hinge.bill a w z p m : ℤ)-flat a w z p R m) := by
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [packed_eq]
  have h₂ := delta h
  omega

/-- For small contact orders the uncapped bills can be compared at a
larger degree, where their fourth-cut corrections have closed formulas.
The omitted top layers contribute with the favorable sign. -/
theorem compare [CharP k 2130706433] (α : k)
    (h : DoubleCut.BalancedC s (w-6) (z-2) (p-2) t)
    (hm : m-q ≤ t) (hn : a-q-2 ≤ s)
    (ha : q+2*w ≤ a) (hw : 6 ≤ w) (hz : 2 ≤ z) (hp : 2 ≤ p)
    (hr : 4 ≤ R) (hs : p+1 ≤ R) (hb : q+2 ≤ b)
    (hl : a ≤ n) (h₁ : Rim n w z p R m)
    (h₂ : Rim (n-q-2) (w-6) (z-2) (p-2) (R-4) (m-q)) :
    36*((flat a w z p R m : ℤ)-flat (a-b) (w-6) (z-2) (p-2) (R-4) (m-q)) +
        packed36 w z p R m ≤
    36*((Hinge.bill a w z p m : ℤ)-Hinge.bill (a-b) (w-6) (z-2) (p-2) (m-q)) +
        packed36 (w-6) (z-2) (p-2) (R-4) (m-q) := by
  have u := shift ha hw hz hp hr hs n m
  have v := nonneg α h hm hn (a-b) (R-4)
  rw [difference h₁.third hl,difference h₂.third (by omega)] at u
  rw [difference h₂.third (by omega)] at v
  rw [rim_eq h₁,rim_eq h₂]
  omega

def curve (w z p R : ℕ) (m : ℤ) :=
  (m-1)*(m-2)*packed36 w z p R 0 - 2*m*(m-2)*packed36 w z p R 1 + m*(m-1)*packed36 w z p R 2

theorem curve_eq (w z p R m : ℕ) : curve w z p R m = 2*packed36 w z p R m := by
  simp only [curve,packed_eq,rebate2,loss2,plane2,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  unfold credit2
  push_cast
  ring

end Pine71.Bevel.Tilt.Ribbon
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
variable {k : Type} [Field k] {a b w u z l q₀ r₀ J₀ J₁ L s m : ℕ}
  {F G : Form k} {α β : k}

def frame (k : Type) [Field k] (a w z q₀ J₀ L : ℕ) :=
  Bevel.frame k a w z q₀ L ⊓ Tilt.cell k a w z q₀ J₀

theorem member : F ∈ frame k a w z q₀ J₀ L ↔ ∀ x ∈ F.support,x ∈ tiles a w z q₀ J₀ L := by
  rw [frame,Submodule.mem_inf,Bevel.member,Tilt.member]
  simp only [Bevel.tiles,tiles,physical,mem_filter]
  grind

theorem caps : F ∈ frame k a w z q₀ J₀ L ↔ F ∈ Tilt.cell k a w z q₀ J₀ ∧ WeightCap slope L F := by
  rw [frame,Submodule.mem_inf,Bevel.caps,Tilt.caps]
  tauto

theorem product (hF : F ∈ frame k a w z q₀ J₀ L) (hG : G ∈ frame k b u l r₀ J₁ s) :
    F*G ∈ frame k (a+b) (w+u) (z+l) (q₀+r₀) (J₀+J₁) (L+s) := by
  rw [caps,Tilt.caps] at hF hG ⊢
  exact ⟨⟨DoubleCut.product hF.1.1 hG.1.1,hF.1.2.mul hG.1.2⟩,hF.2.mul hG.2⟩

theorem area_bound (α β : k) (a w l q₀ J₀ L m : ℕ) :
    finrank k (area α β a w l q₀ J₀ L m) ≤ bill a w l q₀ J₀ L m :=
  (Submodule.finrank_mono (Tilt.area_le ..)).trans (Tilt.targets_bound ..)
end Pine71.Bevel.Tilt.Four
end
section BevelShadow
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
def shadowC (H : Form k) (α β : k) (a w z q₀ J₀ L₀ m : ℕ) : Submodule k (Image α m) :=
  (frame k a w z q₀ J₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ J₀ L₀ m : ℕ) :=
  (shadowC H α β a w z q₀ J₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ frame k b u t₀ r₀ J₁ L₁) (ha : b ≤ a) (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀) :
    shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m ≤ area α β a w z q₀ J₀ L₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ J₀ L₀ m F = 0 ↔
    ∃ G ∈ frame k a w z q₀ J₀ L₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ J₀ L₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ J₀ L₀ m) = finrank k (area α β a w z q₀ J₀ L₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ frame k b u t₀ r₀ J₁ L₁) (ha : b ≤ a)
    (hw : u ≤ w) (hz : t₀ ≤ z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀) (hp : Precision α β H j) (hB : DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ frame k a w z q₀ J₀ L₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m)) + bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j)
      ≤ bill a w z q₀ J₀ L₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) m
  have hl : V ≤ (frame k a w z q₀ J₀ L₀).map f := shadow_leC hb ha hw hz hr hJ hL
  have h₁ : Module.Finite k ((frame k a w z q₀ J₀ L₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = bill (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) (m-j) from
    (shadow_dimC hp _ _ _ _ _ _ m).trans (Tilt.rank hB hm _ α β _)] at hg
  have h₂ : Module.Finite k ((frame k a w z q₀ J₀ L₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)

end Pine71.Bevel.Tilt.Four
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}
def stock (k : Type) [Field k] (a w l q₀ J₀ L₀ d n : ℕ) :=
  seriesSpace k (tiles a w l q₀ J₀ L₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ J₀ L₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ J₀ L₀ d n : ℕ) :
    finrank k (stock k a w l q₀ J₀ L₀ d n) = volume a w l q₀ J₀ L₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ J₀ L₀ d n ↔
    ∀ x ∈ F.support,x ∈ tiles a w l q₀ J₀ L₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ J₀ L₀ d n ≤ frame k a w l q₀ J₀ L₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ J₀ L₀ d n ↔ F ∈ frame k a w z q₀ J₀ L₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(Raw.ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ J₀ L₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ J₀ L₀ d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ J₀ L₀ d n ↔
    F ∈ stock k a w z q₀ J₀ L₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ J₀ L₀ d n ≤ stock k a w z q₀ J₀ L₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

end

end Pine71.Bevel.Tilt.Four
end
end
end BevelReserve
section BevelPile
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ J₀ L₀ : ℕ) := (tiles a w z q₀ J₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ J₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ J₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ J₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ J₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ J₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ J₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ J₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ J₀ L₀ h ≤ shelf k l a w z q₀ J₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ J₀ L₀ d n ≤ Contact.physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ J₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ J₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (Tilt.caps.mp (caps.mp hf).1).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ J₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ J₀ L₀ h)=(l+1)*(h*count a w z q₀ J₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ J₀ L₀ ≤ frame k b w z q₀ J₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ J₁ L₁) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (J₁+J₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 0 := caps.mpr ⟨Tilt.caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ J₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ J₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ frame k a w z q₀ J₀ L₀) : repaint f F ∈ frame k a w z q₀ J₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ J₀ L₀) :
    ∃ G ∈ stock k a w z q₀ J₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ J₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ J₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ J₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ J₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ J₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Pine71.Bevel.Tilt.Four
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ J₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ J₀ L₀ 0 h ≤ stock k b w z q₀ J₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ J₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ J₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ J₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ J₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ J₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _

end Pine71.Bevel.Tilt.Four
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ J₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ J₀ L₀ b=topImg D l a w z q₀ J₀ L₀ b ⊔ endImg D l a w z q₀ J₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ J₀ L₀ b) (endImg D l a w z q₀ J₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ J₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ J₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ J₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ J₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ J₀ L₀ : ℕ) : poleImg D l a w z q₀ J₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ J₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ J₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ J₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ J₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ J₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ J₀ L₀ b)+D.natDegree*deficit l a w z q₀ J₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ J₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ J₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ J₀ L₀ b)+finrank k (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ J₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ J₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,x.degree
def depth (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 1+x 2+x 3)
def poles (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p J₀ L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p J₀ (L₀+v) ↔ x ∈ tiles a w z p J₀ L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧ x 2+2*x 3≤J₀ ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p J₀ L₀ (j+1) = ∑ x ∈ tiles a w z p J₀ L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p J₀ (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p J₀ L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1))+poles a w z p J₀ L₀+(l+1)*depth a w z p J₀ L₀ =
    (l+1)*degree a w z p J₀ L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1)) =
      ∑ x ∈ tiles a w z p J₀ L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p J₀ L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p J₀ L₀ b)+D.natDegree*((l+1)*degree a w z p J₀ L₀)=
    D.natDegree*((l+1)*(b*count a w z p J₀ L₀+depth a w z p J₀ L₀)+poles a w z p J₀ L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelExact
section BevelStore
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem rack_cC (hF : F ∈ frame k a w z q₀ J₀ L₀) : LC F ∈ shelf k 0 a w z q₀ J₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ J₀ L₀ ≤ shelf k (l+1) a w z q₀ J₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ J₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ J₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ J₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ J₀ L₀ d n : ℕ) :
    n*count a w z q₀ J₀ L₀ ≤ volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ J₀ L₀ : ℕ) :
    n*count a w z q₀ J₀ L₀ = volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm

theorem stretchC (hh : H ∈ frame k c u t₀ r₀ J₁ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ Banner.palette l (stock k a w z q₀ J₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ J₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ J₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hJ hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅

end Pine71.Bevel.Tilt.Four
end
end
end BevelStore

section BevelCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def creditC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ J₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)

def debitC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree a w z q₀ J₀ L₀+h*depth a w z q₀ J₀ L₀+262144*δ+c)+h*poles a w z q₀ J₀ L₀

theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ J₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ J₀ L₀ =
      volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+L*count (a-b) w z q₀ J₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

end Pine71.Bevel.Tilt.Four
end
end
end BevelCash
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def topTag {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag4 F

theorem tag_mul (hf : F≠0) (hg : G≠0) : topTag (F*G)=topTag F+topTag G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topTag (φ T) = topTag T := by
    unfold topTag weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topTag,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ J₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topTag F≤J₀ ∧ topSlope F≤L₀ := by
  rw [caps,Tilt.caps,DoubleCut.caps,Clipped.clipped_box,topPair,topTag,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem tag_eq_four (he : Clipped.endWeight H = 2) (hp : topPair H = 2) : topTag H = 4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight DoubleCut.tag x ≤ topPair H := le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [tag4_eq]
    rw [DoubleCut.tag_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega

def multipleC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ J₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,tag_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩

variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hjt hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hjt hsl hv hs)))

end Pine71.Bevel.Tilt.Four
end
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
variable {a b c d w u z p J₀ L s m g h e n Y₀ : ℕ}
variable {x : Shape}
theorem by_row {R : ℕ} (f : ℕ → ℕ → ℕ) (ha : w ≤ a) (hl : 2*w ≤ L) :
    (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),f (k+g) g := by
  have e : (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ x ∈ indexBox a w z p R L,f (x.2.2.2+x.1) x.1 := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [tile,ord_eq,deg_eq]
      change k+(g-i-j)+i+j ≤ a ∧ (g-i-j)+2*i+3*j ≤ w ∧ j ≤ z ∧ i+j ≤ p ∧
        i+2*j ≤ R ∧ k+(g-i-j)+i+j+((g-i-j)+i+j) ≤ L
      omega
    · intro x hx
      ext i
      fin_cases i
      · rfl
      · change x 1+x 2+x 3-x 2-x 3 = x 1
        omega
      · rfl
      · rfl
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      change (⟨g-i-j+i+j,j,i,k⟩ : Indices) = _
      rw [show g-i-j+i+j = g by omega]
    intro x hx
    rw [deg_eq]
    change f (x 0+x 1+x 2+x 3) (x 1+x 2+x 3) = f (x 0+(x 1+x 2+x 3)) (x 1+x 2+x 3)
    simp only [add_assoc]
  rw [e]
  simp only [indexBox,sum_sigma]


def valueAt (a w z p J₀ c d h e g : ℕ) :=
  let s := a-g
  multiplicity z (min g p) (min J₀ (w-g)) *
    ((s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6))

theorem by_index (s g c d h e : ℕ) :
    ∑ i ∈ range (s+1),item c d h e (i+g) g =
      (s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6) := by
  have hs : (∑ i ∈ range (s+1),i) = s*(s+1)/2 := by
    have h₁ := sum_range_id_mul_two (s+1)
    rw [Nat.add_sub_cancel,mul_comm (s+1)] at h₁
    omega
  have hw : (∑ i ∈ range (s+1),(i+1).choose 2) = s*(s+1)*(s+2)/6 := by
    suffices (∑ i ∈ range (s+1),(i+1).choose 2)*6 = s*(s+1)*(s+2) by omega
    clear hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_mul,ih]
      have he := pole_twice (s+1)
      push_cast at he
      have hz : 2*((s+1+1).choose 2) = (s+1)*(s+1+1) := by exact_mod_cast he
      rw [show (s+1+1).choose 2*6 = 2*((s+1+1).choose 2)*3 by ring,hz]
      ring
  simp only [item,Nat.add_sub_cancel,mul_add,sum_add_distrib,←mul_sum,hs,hw,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←mul_sum,hs]
  ring

def full (a w z p J₀ c d h e : ℕ) :=
  rectangle (valueAt a w z p J₀ c d h e) (w+1) 256

theorem full_eq (hw : w ≤ a) (z p J₀ c d h e : ℕ) :
    full a w z p J₀ c d h e =
      ∑ x ∈ physical a w z p J₀,item c d h e x.degree (x 1+x 2+x 3) := by
  rw [full,rectangle_eq,←full_tile,by_row _ hw (by omega)]
  refine sum_congr rfl fun g hg => ?_
  have hs : last0 a (2*a) g = a-g := by
    rw [mem_range] at hg
    unfold last0
    omega
  simp only [valueAt,hs,by_index,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_mul,coefficient]

/-- Every slope deletion already meets the fourth cap. -/
theorem removal (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) + sumRows a w (a+w-L) f := by
  have he := loss_eq hf f
  rw [←Bevel.tiles_eq a w z p L] at he
  have hi : (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) +
      (∑ x ∈ Bevel.tiles a w z p L,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) +
      ∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3) := by
    rw [physical,Bevel.tiles,tiles,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
    rw [ord_eq] at hw
    simp only [slope_eq]
    split_ifs <;> omega
  omega

def value (a w z p J₀ L c d h e : ℕ) := full a w z p J₀ c d h e - fastRows a w (a+w-L) c d h e

theorem value_eq (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (c d h e : ℕ) :
    value a w z p J₀ L c d h e =
      ∑ x ∈ tiles a w z p J₀ L,item c d h e x.degree (x 1+x 2+x 3) := by
  have ha := hf.tall
  rw [value,full_eq (by omega),fastRows_eq hf.tall hf.narrow,removal hf hj,Nat.add_sub_cancel]

theorem count_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    count a w z p J₀ L = value a w z p J₀ L 1 0 0 0 := by
  rw [value_eq hf hj]
  simp only [count,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem degree_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    degree a w z p J₀ L = value a w z p J₀ L 0 1 0 0 := by
  rw [value_eq hf hj]
  simp only [degree,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem depth_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    depth a w z p J₀ L = value a w z p J₀ L 0 0 1 0 := by
  rw [value_eq hf hj]
  simp only [depth,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem poles_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    poles a w z p J₀ L = value a w z p J₀ L 0 0 0 1 := by
  rw [value_eq hf hj]
  simp only [poles,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

end Pine71.Bevel.Tilt.Four
end
end UnitTiltRank7113

section UnitFastTilt107
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Finset Pine71.Swell
variable {a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀ : ℕ}

def reach3 (z h s : ℕ) := min (last3 z h s+1) (s+1-h)
def times2 (h s l r : ℤ) :=
  2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1)

theorem multiplicity2 (z h s : ℕ) :
    2*(multiplicity z h s:ℤ) = times2 h s (last3 z h s) (reach3 z h s) := by
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := last2 h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have piece (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v last2 r l last3 at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl piece
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p
  have q := sum_range_id_mul_two r
  have bal : 2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) = 2*l*(l+1)+2*m := by
    have y := Nat.sub_add_cancel hr
    have w := congrArg (fun x => (s+1)*x) y
    unfold m
    zify at e p q w ⊢
    linear_combination -2*e + 2*p - q + 2*w

  rw [← coefficient]
  change 2*(m:ℤ) = times2 h s l r
  have v₀ : r*(r-1)+r = r*r := by
    cases r with
    | zero => simp
    | succ r => simp only [Nat.succ_sub_one];ring
  have e₀ : (↑(r*(r-1)):ℤ) = (r:ℤ)*(r-1) := by
    have e₁ := congrArg (Nat.cast : ℕ → ℤ) v₀
    rw [Nat.cast_add,Nat.cast_mul r r] at e₁
    linear_combination e₁
  have h₀ := congrArg (Nat.cast : ℕ → ℤ) bal
  rw [Nat.cast_add,Nat.cast_add,e₀] at h₀
  push_cast [Nat.cast_sub hr] at h₀
  unfold times2
  linear_combination -h₀

theorem divisors (n : ℕ) :
    2*(n*(n+1)/2) = n*(n+1) ∧ 6*(n*(n+1)*(n+2)/6) = n*(n+1)*(n+2) := by
  suffices h : ∃ x y, n*(n+1)=2*x ∧ n*(n+1)*(n+2)=6*y by
    obtain ⟨x,y,hx,hy⟩ := h
    omega
  induction n with
  | zero => exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    refine ⟨x+n+1,y+x+n+1,?_,?_⟩
    · linear_combination hx
    · linear_combination hy + 3*hx

def times6 (s g c d h e : ℤ) :=
  6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))

theorem prices6 (s g c d h e : ℕ) :
    6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
      times6 s g c d h e := by
  obtain ⟨f,g'⟩ := divisors s
  zify at f g'
  push_cast
  unfold times6
  linear_combination 3*(d:ℤ)*f + (e:ℤ)*g'

namespace Four
def token (a w z p R c d h e g : ℕ) := 12*(valueAt a w z p R c d h e g:ℤ)
theorem token_eq (a w z p R c d h e g : ℕ) :
    let x := min g p
    let y := min R (w-g)
    token a w z p R c d h e g =
      times2 x y (last3 z x y) (reach3 z x y)*times6 (a-g:ℕ) g c d h e := by
  dsimp only [token,valueAt]
  rw [←multiplicity2,←prices6,Nat.cast_mul]
  ring

theorem token_fits {f : ℕ → ℕ}
    (hg : LinearOn n f) (hs : LinearOn n (fun k => a-f k))
    (hx : LinearOn n (fun k => min (f k) p))
    (hy : LinearOn n (fun k => min R (w-f k)))
    (hl : LinearOn n (fun k => last3 z (min (f k) p) (min R (w-f k))))
    (hr : LinearOn n (fun k => reach3 z (min (f k) p) (min R (w-f k))))
    (c d h e : ℕ) : SeriesFit n 5 (fun k => token a w z p R c d h e (f k)) := by
  have fx := hx.fits
  have fy := hy.fits
  have L := hl.fits
  have V := hr.fits
  have S := hs.fits
  have F := hg.fits
  have A := ((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
    (((fixed 2).mul (fy.add (fixed 1))).mul ((L.add (fixed 1)).sub V))
  have A' := A.sub (((fixed 2).mul L).mul (L.add (fixed 1)))
  have T := S.add (fixed 1)
  have B := (((fixed 6).mul T).mul (((fixed c).add ((fixed d).mul F)).add ((fixed h).mul F))).add
    (((fixed 3).mul (fixed d)).mul (S.mul T))
  have B' := B.add ((fixed e).mul ((S.mul T).mul (S.add (fixed 2))))
  refine (A'.mul B').congr fun k _ => ?_
  exact token_eq ..

def Regular (a w z p R : ℕ) := w ≤ a ∧ R=2*z ∧ z≤p ∧ p≤R ∧ 2*R≤w

def strips (w z p R i j : ℕ) :=
  j≤z ∨ (z≤ i ∧ j≤p) ∨ (p≤ i ∧ j≤w-R) ∨
    (w-R≤ i ∧ j≤w+1-p) ∨ w+1-p≤ i

theorem strip (h₀ : Regular a w z p R) (h₁ : strips w z p R i j) (h₂ : j≤w+1)
    (c d h e : ℕ) :
    fifthPanel (token a w z p R c d h e) i j =
      720*∑ t ∈ Ico i j, token a w z p R c d h e t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
  refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
  · exact ⟨↑(i+r),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(a-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega

def rapidFull (a w z p R c d h e : ℕ) :=
  let f := token a w z p R c d h e
  (fifthPanel f 0 z + fifthPanel f z p + fifthPanel f p (w-R) +
    fifthPanel f (w-R) (w+1-p) + fifthPanel f (w+1-p) (w+1)).toNat / 8640

theorem rapidFull_eq (h₀ : Regular a w z p R) (c d h e : ℕ) :
    rapidFull a w z p R c d h e = full a w z p R c d h e := by
  obtain ⟨ha,hR,hp,hp',hw⟩ := h₀
  have hs := fun {i j} (hx : strips w z p R i j) (hy : j≤w+1) =>
    strip (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
  dsimp only [rapidFull]
  rw [hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
    hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega),
    hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega),
    hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega),
    hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
  repeat rw [←mul_add, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [←range_eq_Ico,full,rectangle_eq]
  simp only [token,←mul_sum,←Nat.cast_sum]
  omega

end Four

def slabAt (m G B Z₀ j : ℕ) :=
  slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits {f : ℕ → ℕ} (hd : LinearOn n (fun k => G+f k))
    (hx : LinearOn n (fun k => B-f k))
    (hn : LinearOn n (fun k => min ((B-f k)/2) (Z₀-f k)+1)) (m : ℕ) :
    SeriesFit n 5 (fun k => slabAt m G B Z₀ (f k)) := by
  have D := hd.fits
  have fx := hx.fits
  have N := hn.fits
  have M := fixed (n:=n) m
  have A := ((((fixed 3).mul M).mul (M.add (fixed 1))).add
    ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
  have A' := A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
  have W := N.sub (fixed 1)
  have J := fx.add (fixed 1)
  have U := ((fixed 6).mul J).mul A'
  have V := ((fixed 3).mul (((fixed 2).mul A').add
    (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
  have H := ((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
  have P := ((fixed 24).mul N).mul W.sq
  obtain ⟨q,hq,eq⟩ := N.mul (((U.sub V).add H).sub P)
  exact ⟨q,hq.trans (by decide),eq⟩

theorem slab_panel (hh : j ≤ min B Z₀ + 1)
    (hc : j ≤ 2*Z₀+2-B ∨ 2*Z₀+2-B ≤ i) (m G : ℕ) :
    fifthPanel (slabAt m G B Z₀) i j =
      720*∑ t ∈ Ico i j, slabAt m G B Z₀ t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  refine slabFits ?_ ?_ ?_ _
  · exact ⟨↑(G+(i+r)),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(B-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases hc with hc|hc
    · refine ⟨↑((B-(i+r))/2+1),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega
    · refine ⟨↑(Z₀-(i+r)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega

def quick36 (w z p R m : ℕ) :=
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  (fifthPanel f 0 l + fifthPanel f l n) / 720

theorem totalSum (m G B Z₀ n : ℕ) :
    total36 m G B Z₀ n = ∑ j ∈ range n, slabAt m G B Z₀ j := by
  induction n with
  | zero => simp [total36]
  | succ n ih => rw [total36,ih,sum_range_succ];rfl

theorem quick36_eq (w z p R m : ℕ) : quick36 w z p R m = packed36 w z p R m := by
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  change (fifthPanel f 0 l + fifthPanel f l n) / 720 = total36 m (R+1-z) B Z₀ n
  have h : l≤n := min_le_left ..
  rw [slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
    slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
    sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,totalSum]
  omega

end Pine71.Bevel.Tilt
end
end UnitFastTilt107
end PackP16TiltRank7113

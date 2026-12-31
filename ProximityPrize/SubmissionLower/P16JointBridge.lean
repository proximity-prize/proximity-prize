import ProximityPrize.SubmissionLower.P16Arc029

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
end
end UnitTiltCost7113
namespace Pine71.Tickets.Fourth
def extraLimit (e c t : ℕ) := min (2*t) (t+min e c)
def rateR (e c f t : ℕ) := min (min e f) (extraLimit e c t / 2)
def rateF (e c f t : ℕ) := min (f+min e f) (extraLimit e c t) - rateR e c f t
def rateU (b c s e f t : ℕ) :=
  let r := min e f
  let v := extraLimit e c t
  min (min (Tickets.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))) (min (s+v) (s+(b+v)/2))

theorem ordered (e c f t : ℕ) : rateR e c f t ≤ rateF e c f t := by
  unfold rateF rateR
  omega

theorem reshape (i b c s e f t : ℕ) :
    capGain i b c s e f t =
      min (min (3*i) (2*i+rateR e c f t))
        (min (i+rateF e c f t+rateR e c f t) (rateU b c s e f t)) := by
  have core (r f v : ℕ) (hr : r ≤ f) :
      min (min (3*i) (2*i+r)) (min (i+f+r) (i+v)) =
      min (min (3*i) (2*i+min r (v/2))) (i+(min (f+r) v-min r (v/2))+min r (v/2)) := by omega
  have hh := core (min e f) f (extraLimit e c t) (min_le_right ..)
  apply Eq.trans (b:=min (min (min (3*i) (2*i+min e f)) (min (i+f+min e f) (i+extraLimit e c t))) (rateU b c s e f t))
  · dsimp only [capGain,rateU,extraLimit,Tickets.pairedGain,Tickets.gain]
    simp only [min_assoc,min_comm,min_left_comm]
  rw [hh]
  dsimp only [rateF,rateR]
  simp only [min_assoc]
end Pine71.Tickets.Fourth

section UnitJointBridge
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 344. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 344-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 224 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 224 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 275 120 33).filter
  (fun x => x 2 + x 3 ≤ 52 ∧ x 2+2*x 3 ≤ 66 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 275 ∧ ord x ≤ 120 ∧
    x 3 ≤ 33 ∧ x 2 + x 3 ≤ 52 ∧ x 2+2*x 3 ≤ 66 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Fourth.fee 120 33 52 66 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (hR : c+2*d ≤ 66) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 120 → d ≤ 33 → c+d ≤ 52 → c+2*d ≤ 66 →
      h < Tickets.Fourth.fee 120 33 52 66 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hR hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 224 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 275 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 275 by omega,hw,hd,hc,hR,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Fourth.fee 120 33 52 66 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Fourth.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc hR
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (hR : c+2*d ≤ 66) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc hR htop)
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 275) (hw : b+2*c+3*d ≤ 120)
    (hd : d ≤ 33) (hc : c+d ≤ 52) (hR : c+2*d ≤ 66) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 275) hw hd hc hR
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,hR,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc hR htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 275 120 33 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem estimate [Fintype ι] (pin msg : ι → k) (m d n : ℕ) :
    heightSum d n ≤ Fintype.card ι * bill m + finrank k (vault pin msg m 275 120 33 d n) := by
  rw [show heightSum d n = finrank k (collect k d n) from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=collect k d n)
    (W:=vault pin msg m 275 120 33 d n) (fun i => channel (pin i) (msg i) m)
    (fun G hG he => mem_vault.mpr
      ⟨collect_physical hG,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)

theorem pick_tile [Fintype ι] (pin msg : ι → k) (hh : Fintype.card ι * bill m < heightSum d n) :
    ∃ F ∈ vault pin msg m 275 120 33 d n,F ≠ 0 := by
  by_contra! he
  have hz : vault pin msg m 275 120 33 d n = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  have ht := estimate pin msg m d n
  rw [hz,finrank_bot,Nat.add_zero] at ht
  exact hh.not_ge ht

end Pine71.Contact.JointSeed
end
end UnitJointBridge

section UnitJointRamp
set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- The cap on c+d adds the segment of slope two to the original row. -/
def clippedRamp (m n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
    ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j)

theorem by_ranges (m n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp m 4 l + ramp (m-r-3*l) 3 (h-l) +
      ramp (m-(f+r)-2*h) 2 (j-h) + ramp (m-u-j) 1 (n-j) =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem clipped_eq (m n r f u : ℕ) (hr : r ≤ f) :
    clippedRamp m n r f u =
      ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact by_ranges m n r f u hr l h j hl hh hj el eh ej

/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def reverseRamp (m z n r f u : ℕ) :=
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j)

theorem reverse_ranges (m z n r f u : ℕ) (hr : r ≤ f) (l h j : ℕ)
    (hl : l ≤ h) (hh : h ≤ j) (hj : j ≤ n)
    (el : ∀ a, a < n → (a < l ↔ a ≤ r ∧ 3*a ≤ u))
    (eh : ∀ a, a < n → l ≤ a → (a < h ↔ a ≤ f ∧ 2*a ≤ u-r))
    (ej : ∀ a, a < n → h ≤ a → (a < j ↔ a ≤ u-(f+r))) :
    ramp (m-z) 2 l + ramp (m-z-r-l) 1 (h-l) +
      (j-h)*(m-z-(f+r)) + ramp (m+n-1-z-u) 1 (n-j) =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide)]
  conv_rhs => rw [← Nat.add_sub_of_le hj, sum_range_add,cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨h1,h2⟩ := (el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
    rw [min_eq_left (show 3*i ≤ 2*i+r by omega),
      min_eq_left (le_min (show 3*i ≤ i+f+r by omega) h2)]
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : l+i < n := by omega
    have h1 := mt (el (l+i) hn).mpr (by omega)
    obtain ⟨h2,h3⟩ := (eh (l+i) hn (by omega)).mp (by omega)
    rw [min_eq_right (show 2*(l+i)+r ≤ 3*(l+i) by omega),
      min_eq_left (le_min (show 2*(l+i)+r ≤ l+i+f+r by omega) (show 2*(l+i)+r ≤ u by omega))]
    omega
  · have st (x y : ℕ) : x*y = ∑ _i ∈ range x, y := by simp
    rw [st]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hn : h+i < n := by omega
    have h1 := mt (el (h+i) hn).mpr (by omega)
    have h2 := mt (eh (h+i) hn (by omega)).mpr (by omega)
    have h3 := (ej (h+i) hn (by omega)).mp (by omega)
    rw [min_eq_left (show h+i+f+r ≤ u by omega),
        min_eq_right (le_min (show h+i+f+r ≤ 3*(h+i) by omega) (show h+i+f+r ≤ 2*(h+i)+r by omega))]
    omega
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hn : j+i < n := by omega
  have h1 := mt (el (j+i) hn).mpr (by omega)
  have h2 := mt (eh (j+i) hn (by omega)).mpr (by omega)
  have h3 := mt (ej (j+i) hn (by omega)).mpr (by omega)
  rw [min_eq_right (show u ≤ j+i+f+r by omega),
      min_eq_right (le_min (show u ≤ 3*(j+i) by omega) (show u ≤ 2*(j+i)+r by omega))]
  omega

theorem reverse_eq (m z n r f u : ℕ) (hr : r ≤ f) :
    reverseRamp m z n r f u =
      ∑ i ∈ range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))) := by
  let l := min n (min r (u/3)+1)
  let h := min n (max l (min f ((u-r)/2)+1))
  let j := min n (max h (u-(f+r)+1))
  have hl : l ≤ h := le_min (min_le_left ..) (le_max_left ..)
  have hh : h ≤ j := le_min (min_le_left ..) (le_max_left ..)
  have hj : j ≤ n := min_le_left ..
  have el (a : ℕ) (ha : a < n) : a < l ↔ a ≤ r ∧ 3*a ≤ u := by
    unfold l
    rw [lt_min_iff, and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have eh (a : ℕ) (ha : a < n) (hb : l ≤ a) : a < h ↔ a ≤ f ∧ 2*a ≤ u-r := by
    unfold h
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide),mul_comm]
  have ej (a : ℕ) (ha : a < n) (hb : h ≤ a) : a < j ↔ a ≤ u-(f+r) := by
    unfold j
    rw [lt_min_iff,and_iff_right ha,lt_max_iff,
      or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
  exact reverse_ranges m z n r f u hr l h j hl hh hj el eh ej

def baseFee (m b c d : ℕ) :=
  let s := 120-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (33-d) c (52-(c+d)) (66-(c+2*d))
  let f := Tickets.Fourth.rateF (33-d) c (52-(c+d)) (66-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (33-d) (52-(c+d)) (66-(c+2*d))
  clippedRamp m (225-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (225-(b+c+d)),Tickets.Fourth.fee 120 33 52 66 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (Tickets.Fourth.ordered ..)]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.Fourth.fee,Tickets.Fourth.saved,Tickets.Fourth.reshape]

end Pine71.Contact.JointSeed
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 224 the edge n + b + c + d = 344 cuts each row once. -/
def tailLen (g : ℕ) := min (275-224) (120-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 52 ∧ c+2*d ≤ 66 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 120 →
      row b c d = ∑ i ∈ range (225-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 120 33 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  have h3 : ∀ a, (vec a b c d) 2+2*(vec a b c d) 3 = c+2*d := fun _ => rfl
  simp only [h0,h1,h2,h3,clipped,← and_assoc]
  by_cases hc : c+d ≤ 52 ∧ c+2*d ≤ 66
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 225-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 275+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 275+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (225-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 120 33 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 120-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (33-d) c (52-(c+d)) (66-(c+2*d))
  let f := Tickets.Fourth.rateF (33-d) c (52-(c+d)) (66-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (33-d) (52-(c+d)) (66-(c+2*d))
  reverseRamp (m+2*g) 344 (120-g) r f u -
    reverseRamp (m+2*g) 344 (120-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 120) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (225-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 120-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (33-d) c (52-(c+d)) (66-(c+2*d))
  let f := Tickets.Fourth.rateF (33-d) c (52-(c+d)) (66-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (33-d) (52-(c+d)) (66-(c+2*d))
  change reverseRamp (m+2*g) 344 (120-g) r f u - reverseRamp (m+2*g) 344 (120-g-tailLen g) r f u = _
  have hr : r ≤ f := Tickets.Fourth.ordered ..
  have hlen : tailLen g ≤ 120-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 120 := by unfold g;omega
  let i := 120-g-1-j
  let a := 225-g+j
  have he : a+b+c+d=225+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(225+j)-344 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(225+j)-344) = i := by unfold a i; omega
  have hg' : Tickets.Fourth.capGain i b c s (33-d) (52-(c+d)) (66-(c+2*d)) =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    exact Tickets.Fourth.reshape ..
  rw [charge,deg_eq]
  change m+2*g+i-(344+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Fourth.fee 120 33 52 66 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Fourth.fee,Tickets.Fourth.saved,hg']
  have hrel : 2*g+i+(2*(225+j)-344)+i=344 := by unfold i; omega
  generalize min (min (3*i) (2*i+r)) (min (i+f+r) u) = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 120 33 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Fourth.fee 120 33 52 66 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 33 then
    loop (fun c => loop (fun b => g b c d) (120-3*d-2*c+1)) ((120-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (204*178305))
def demand := clipped (rowBill 204)

end Pine71.Contact.JointSeed
end
end JointRows
end UnitJointRamp

section UnitJointValuesA
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 11366555147298 ∧ subtotal demand 0 = 38094891 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 8100591200388 ∧ subtotal demand 7 = 29560568 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 6427055021760 ∧ subtotal demand 11 = 24734104 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 6032116123398 ∧ subtotal demand 12 = 23534363 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 3844596109608 ∧ subtotal demand 18 = 16320067 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 2884724627940 ∧ subtotal demand 21 = 12789030 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 1759837604940 ∧ subtotal demand 25 = 8277019 := by decide +kernel
theorem sum30 : subtotal capacity 30 = 616639407300 ∧ subtotal demand 30 = 3127649 := by decide +kernel
theorem sum33 : subtotal capacity 33 = 78507122958 ∧ subtotal demand 33 = 416207 := by decide +kernel

end Pine71.Contact.JointSeed
end
end UnitJointValuesA

section UnitFourthLeft
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

/-- Retain the exponents with n + b + c + d ≤ 279. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def topCap (n : ℕ) := 279-n

theorem top_anti : Antitone topCap := by
  intro i j hij
  unfold topCap
  omega

def offset (n : ℕ) := if n ≤ 183 then 0 else n-topCap n

def headroom (n g : ℕ) : Prop := n ≤ 183 ∨ g ≤ topCap n
instance : Decidable (headroom n m) := by unfold headroom; infer_instance

def tiles := (entries 222 96 26).filter
  (fun x => x 2 + x 3 ≤ 41 ∧ x 2+2*x 3 ≤ 53 ∧ headroom x.degree (x 1+x 2+x 3))

theorem tile : x ∈ tiles ↔ x.degree ≤ 222 ∧ ord x ≤ 96 ∧
    x 3 ≤ 26 ∧ x 2 + x 3 ≤ 41 ∧ x 2+2*x 3 ≤ 53 ∧ headroom x.degree (x 1+x 2+x 3) := by
  rw [tiles,mem_filter,entry]
  tauto

def charge (m : ℕ) (x : Shape) :=
  let i := offset x.degree
  Tickets.Fourth.fee 96 26 41 53 (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (m : ℕ) := ∑ x ∈ tiles,charge m x
def keys (m : ℕ) := tiles.sigma (fun x => range (charge m x))
theorem keys_card (m : ℕ) : (keys m).card = bill m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α m) ≤ bill m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles) (hi : i < charge m x) (α : k) :
    col α m x i ∈ targets α m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (hR : c+2*d ≤ 53) (htop : headroom (a+b+c+d) (b+c+d)) : project α m ((unitJet α).raw h a b c d) ∈ targets α m := by

  let q := a+b+c+d
  let i := offset q
  have hi : i ≤ a := by
    unfold i offset q
    unfold headroom at htop
    split <;> omega
  let J := unitJet α
  let U := (targets α m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α m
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
  have hs : ∀ h a b c d,b+2*c+3*d ≤ 96 → d ≤ 26 → c+d ≤ 41 → c+2*d ≤ 53 →
      h < Tickets.Fourth.fee 96 26 41 53 (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hd hc hR hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : headroom (i+a+b+c+d) (b+c+d) := by
          have : q ≤ 183 ∨ i = q-topCap q := by unfold i offset;split <;> omega
          unfold headroom
          rw [heq]
          omega
        have hq : q ≤ 222 := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ 222 by omega,hw,hd,hc,hR,he'⟩
      rw [charge,deg_eq]
      change h < Tickets.Fourth.fee 96 26 41 53 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
      rw [heq,show offset q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := Tickets.Fourth.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd hc hR
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (hR : c+2*d ≤ 53) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd hc hR htop)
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

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ 222) (hw : b+2*c+3*d ≤ 96)
    (hd : d ≤ 26) (hc : c+d ≤ 41) (hR : c+2*d ≤ 53) (htop : headroom (a+b+c+d) (b+c+d)) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times α 0 m (a:=i) (by omega : i+b+c+d ≤ 222) hw hd hc hR
    (by
      rcases htop with hl|hg
      · exact Or.inl (by omega)
      exact Or.inr (hg.trans (top_anti (by omega))))
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α m := by
  obtain ⟨ha,hw,hl,hc,hR,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hl hc hR htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

variable {ι : Type} {pin msg : ι → k}
def collect (k : Type) [Field k] (d n : ℕ) :=
  seriesSpace k tiles (fun x => n-d*x.degree)

def heightSum (d n : ℕ) := ∑ x ∈ tiles,(n-d*x.degree)
instance collect_finite : Module.Finite k (collect k d n) := space_finite

theorem collect_physical : collect k d n ≤ physical k 222 96 26 d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (m d n : ℕ) :
    (collect k d n).map (channel α β m) ≤ targets α m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

end Pine71.Contact.JointSeed.FourthLeft
end

set_option autoImplicit false

section JointRamp
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

def baseFee (m b c d : ℕ) :=
  let s := 96-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (26-d) c (41-(c+d)) (53-(c+2*d))
  let f := Tickets.Fourth.rateF (26-d) c (41-(c+d)) (53-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (26-d) (41-(c+d)) (53-(c+2*d))
  clippedRamp m (184-(b+c+d)) r f u

theorem base_eq (m b c d : ℕ) :
    baseFee m b c d = ∑ i ∈ range (184-(b+c+d)),Tickets.Fourth.fee 96 26 41 53 m i b c d := by
  dsimp only [baseFee]
  rw [clipped_eq _ _ _ _ _ (Tickets.Fourth.ordered ..)]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.Fourth.fee,Tickets.Fourth.saved,Tickets.Fourth.reshape]

end Pine71.Contact.JointSeed.FourthLeft
end
end JointRamp

section JointRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset Koala73.Geometry.HalyardP16 Koala73.Geometry Koala73.PinePivot16
open scoped Classical

/-- Above degree 183 the edge n + b + c + d = 279 cuts each row once. -/
def tailLen (g : ℕ) := min (222-183) (96-g)
def clipped (row : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if c+d ≤ 41 ∧ c+2*d ≤ 53 then row b c d else 0

theorem count_rows (F : Shape → ℕ) (row : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d, b+2*c+3*d ≤ 96 →
      row b c d = ∑ i ∈ range (184-(b+c+d)+tailLen (b+c+d)), F (vec i b c d)) :
    rows 96 26 (clipped row) = ∑ x ∈ tiles,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d hw _ => ?_
  have h0 : ∀ a, (vec a b c d).degree = a+b+c+d := by intro a;rw [deg_eq];rfl
  have h1 : ∀ a, (vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3 = b+c+d := fun _ => rfl
  have h2 : ∀ a, (vec a b c d) 2+(vec a b c d) 3 = c+d := fun _ => rfl
  have h3 : ∀ a, (vec a b c d) 2+2*(vec a b c d) 3 = c+2*d := fun _ => rfl
  simp only [h0,h1,h2,h3,clipped,← and_assoc]
  by_cases hc : c+d ≤ 41 ∧ c+2*d ≤ 53
  · simp only [hc,true_and,ite_true,hs b c d hw]
    let t := 184-(b+c+d)+tailLen (b+c+d)
    have ht : t ≤ 222+1-(b+c+d) := by unfold t tailLen; omega
    have eq (i : ℕ) (hi : i < 222+1-(b+c+d)) :
        headroom (i+b+c+d) (b+c+d) ↔ i < t := by
      unfold t tailLen headroom topCap
      omega
    refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
    intro i hi hn
    rw [ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
  simp only [hc,false_and,ite_false,sum_const_zero]

def rowArea (p q b c d : ℕ) :=
  ramp (q-(b+c+d)*p) p (184-(b+c+d)+tailLen (b+c+d))

theorem col_rows {p : ℕ} (hp : 0 < p) (q : ℕ) :
    rows 96 26 (clipped (rowArea p q)) = heightSum p q := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowArea,ramp_eq hp]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
  rw [show (b+c+d)*p+i*p=p*(i+b+c+d) by ring]

/-- Sum a final interval by subtracting its complementary prefix. -/
theorem endSum (F : ℕ → ℕ) {t n : ℕ} (h : t ≤ n) :
    (∑ i ∈ range n,F i) - (∑ i ∈ range (n-t),F i) =
    ∑ i ∈ range t,F (n-1-i) := by
  conv_lhs => lhs; rw [show n=n-t+t by omega, sum_range_add]
  rw [Nat.add_sub_cancel_left]
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n-t+(t-1-i) = n-1-i by omega]

def edgeFee (m b c d : ℕ) :=
  let g := b+c+d
  let s := 96-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (26-d) c (41-(c+d)) (53-(c+2*d))
  let f := Tickets.Fourth.rateF (26-d) c (41-(c+d)) (53-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (26-d) (41-(c+d)) (53-(c+2*d))
  reverseRamp (m+2*g) 279 (96-g) r f u -
    reverseRamp (m+2*g) 279 (96-g-tailLen g) r f u

theorem edge_eq (m b c d : ℕ) (hw : b+2*c+3*d ≤ 96) :
    edgeFee m b c d =
      ∑ j ∈ range (tailLen (b+c+d)), charge m (vec (184-(b+c+d)+j) b c d) := by
  let g := b+c+d
  let s := 96-(b+2*c+3*d)
  let r := Tickets.Fourth.rateR (26-d) c (41-(c+d)) (53-(c+2*d))
  let f := Tickets.Fourth.rateF (26-d) c (41-(c+d)) (53-(c+2*d))
  let u := Tickets.Fourth.rateU b c s (26-d) (41-(c+d)) (53-(c+2*d))
  change reverseRamp (m+2*g) 279 (96-g) r f u - reverseRamp (m+2*g) 279 (96-g-tailLen g) r f u = _
  have hr : r ≤ f := Tickets.Fourth.ordered ..
  have hlen : tailLen g ≤ 96-g := min_le_right ..
  rw [reverse_eq _ _ _ _ _ _ hr, reverse_eq _ _ _ _ _ _ hr, endSum _ hlen]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < tailLen g := mem_range.mp hj
  have hg : g ≤ 96 := by unfold g;omega
  let i := 96-g-1-j
  let a := 184-g+j
  have he : a+b+c+d=184+j := by unfold a g; omega
  have ho : offset (a+b+c+d) = 2*(184+j)-279 := by
    rw [offset,he,ite_eq_right (by omega),topCap]
    omega
  have hi : a - (2*(184+j)-279) = i := by unfold a i; omega
  have hg' : Tickets.Fourth.capGain i b c s (26-d) (41-(c+d)) (53-(c+2*d)) =
      min (min (3*i) (2*i+r)) (min (i+f+r) u) := by
    exact Tickets.Fourth.reshape ..
  rw [charge,deg_eq]
  change m+2*g+i-(279+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
    Tickets.Fourth.fee 96 26 41 53 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
  rw [ho,hi,Tickets.Fourth.fee,Tickets.Fourth.saved,hg']
  have hrel : 2*g+i+(2*(184+j)-279)+i=279 := by unfold i; omega
  generalize min (min (3*i) (2*i+r)) (min (i+f+r) u) = v
  omega

def rowBill (m b c d : ℕ) := baseFee m b c d + edgeFee m b c d

theorem fee_rows (m : ℕ) : rows 96 26 (clipped (rowBill m)) = bill m := by
  refine count_rows _ _ ?_
  intro b c d hw
  rw [rowBill,base_eq,edge_eq m b c d hw,sum_range_add]
  refine congrArg₂ Nat.add ?_ rfl
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [charge,deg_eq]
  change _ = Tickets.Fourth.fee 96 26 41 53 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
  rw [offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 26 then
    loop (fun c => loop (fun b => g b c d) (96-3*d-2*c+1)) ((96-3*d)/2+1) else 0
def capacity := clipped (rowArea 132102 (165*178305-0))
def demand (m : ℕ) := clipped (rowBill m)

end Pine71.Contact.JointSeed.FourthLeft
end
end JointRows
end UnitFourthLeft

section UnitFourthLeft0
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 4818058917408 ∧ subtotal (demand 165) 0 = 16196039 := by decide +kernel
theorem sum7 : subtotal capacity 7 = 3122490330990 ∧ subtotal (demand 165) 7 = 11681438 := by decide +kernel
theorem sum11 : subtotal capacity 11 = 2285087679270 ∧ subtotal (demand 165) 11 = 9145292 := by decide +kernel
theorem sum12 : subtotal capacity 12 = 2091919823280 ∧ subtotal (demand 165) 12 = 8519273 := by decide +kernel
theorem sum18 : subtotal capacity 18 = 1051500717270 ∧ subtotal (demand 165) 18 = 4763703 := by decide +kernel
theorem sum21 : subtotal capacity 21 = 629735438502 ∧ subtotal (demand 165) 21 = 3014388 := by decide +kernel
theorem sum25 : subtotal capacity 25 = 177030614250 ∧ subtotal (demand 165) 25 = 913438 := by decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft0

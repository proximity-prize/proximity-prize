import ProximityPrize.SubmissionLower.FS16FastScalar28
set_option Elab.async false

/- TiltCost7113 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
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
namespace FS16Aster71.Tickets.Fourth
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
end FS16Aster71.Tickets.Fourth

section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable (J : Jet R)
inductive FS16FourthNarrow (l r e H extraCap spend : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c+2*d) (hz : d ≤ H) (hp : c+d ≤ extraCap) (hq : c+2*d ≤ spend) : FS16FourthNarrow l r e H extraCap spend (J.raw h a b c d)
  | zero : FS16FourthNarrow l r e H extraCap spend 0
  | add {x y : R} : FS16FourthNarrow l r e H extraCap spend x → FS16FourthNarrow l r e H extraCap spend y → FS16FourthNarrow l r e H extraCap spend (x+y)
  | sub {x y : R} : FS16FourthNarrow l r e H extraCap spend x → FS16FourthNarrow l r e H extraCap spend y → FS16FourthNarrow l r e H extraCap spend (x-y)
variable {J} {l r e l' r' e' H H' extraCap extraCap' spend spend' : ℕ} {x y : R}
theorem FS16FourthNarrow.mul (hx : J.FS16FourthNarrow l r e H extraCap spend x) (hy : J.FS16FourthNarrow l' r' e' H' extraCap' spend' y) :
    J.FS16FourthNarrow (l+l') (r+r') (e+e') (H+H') (extraCap+extraCap') (spend+spend') (x*y) := by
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
theorem FS16FourthNarrow.expand (hx : J.FS16FourthNarrow l r e H extraCap spend x) (hr : r ≤ r') (he : e' ≤ e) (hh : H ≤ H') (hp : extraCap ≤ extraCap') (hsp : spend ≤ spend') :
    J.FS16FourthNarrow l r' e' H' extraCap' spend' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ h₉ h₁₀ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h)) (h₇.trans hh) (h₉.trans hp) (h₁₀.trans hsp)
def FS16FourthTicket (J : Jet R) (a b c s k H extraCap spend : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.FS16FourthNarrow (b+2*c) (b+2*c+s) (c+1) H (c+extraCap) (c+spend) (x-J.raw 0 a b c 0)
theorem FS16FourthTicket.mul {p q v w f : ℕ} (hu : J.FS16FourthTicket a b c s k H extraCap spend) (hv : J.FS16FourthTicket p q v w f H' extraCap' spend') :
    J.FS16FourthTicket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') (extraCap+extraCap') (spend+spend') := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.FS16FourthNarrow (b+2*c) (b+2*c+s) c H (c+extraCap) (c+spend) (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq : J.FS16FourthNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (v+spend') y := by
    have ht : J.FS16FourthNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (v+spend') (J.raw 0 p q v 0) :=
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
theorem FS16FourthTicket.spare (hu : J.FS16FourthTicket a b c s k H extraCap spend) (hs : s ≤ i) (hh : H ≤ H') (hp : extraCap ≤ extraCap') (hsp : spend ≤ spend') : J.FS16FourthTicket a b c i k H' extraCap' spend' := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl hh (by omega) (by omega)⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude

/- SlimSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.fs16_fourth_one (hp : J.Hit) : J.FS16FourthTicket 1 0 0 1 1 0 0 0 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_two (hp : J.Hit) : J.FS16FourthTicket 1 0 0 2 2 0 1 1 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_three (hp : J.Hit) : J.FS16FourthTicket 1 0 0 3 3 1 1 2 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_cross (hp : J.Hit) : J.FS16FourthTicket 1 1 0 1 2 0 1 1 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_tall (hp : J.Hit) : J.FS16FourthTicket 1 1 0 2 3 1 1 2 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_high (hp : J.Hit) : J.FS16FourthTicket 1 0 1 2 3 1 1 1 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_fourth_cubic (hp : J.Hit) : J.FS16FourthTicket 1 2 0 1 3 1 1 2 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
/-- Equal-weight remainders have strictly larger C+2*D. -/
theorem Hit.fs16_fourth_special (hp : J.Hit) : J.FS16FourthTicket 1 2 1 1 3 1 1 1 := by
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
end Koala73.Pivot7101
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
namespace FS16Aster71.Tickets.Fourth
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z cap₀ : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

theorem plain (h : J.Hit) (a b c : ℕ) : J.FS16FourthTicket a b c 0 0 0 0 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _

theorem multiple (ht : J.Hit) (h : J.FS16FourthTicket 1 b c s k e f cap₀) (i : ℕ) :
    J.FS16FourthTicket i (i*b) (i*c) (i*s) (i*k) (i*e) (i*f) (i*cap₀) := by
  induction i with
  | zero => simpa using plain ht 0 0 0
  | succ i ih =>
    simp only [Nat.succ_mul]
    exact ih.mul h

theorem pad {W : ℕ} (ht : J.Hit) (h : J.FS16FourthTicket i j l t k r p W)
    (ha : i ≤ a) (hb : j ≤ b) (hc : l ≤ c) (hs : t ≤ s) (he : r ≤ e) (hf : p ≤ f) (hX : W ≤ cap₀) :
    J.FS16FourthTicket a b c s k e f cap₀ := by
  have hm := h.mul (plain ht (a-i) (b-j) (c-l))
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
    Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
  exact hm.spare hs he hf hX

theorem allocate (ht : J.Hit) (he : k = capGain a b c s e f cap₀) :
    J.FS16FourthTicket a b c s k e f cap₀ := by
  obtain ⟨j,n,l,u,hj,hf,hX,hc,hp⟩ := select he
  obtain ⟨r,x,y,g,z,q,hr,hjv,hb,hg,hu,hc'⟩ := spread hp hX hc
  obtain ⟨hval,ha,hk,hs,_⟩ := hp
  have h₁ := (multiple ht ht.fs16_fourth_one l).mul (multiple ht ht.fs16_fourth_two (n-r))
  have h₂ := (multiple ht ht.fs16_fourth_cross r).mul (multiple ht ht.fs16_fourth_cubic x)
  have h₃ := (multiple ht ht.fs16_fourth_tall y).mul (multiple ht ht.fs16_fourth_high g)
  have h₄ := (multiple ht ht.fs16_fourth_three z).mul (multiple ht ht.fs16_fourth_special q)
  have hm := (h₁.mul h₂).mul (h₃.mul h₄)
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hm
  rw [show l+(n-r)*2+(r*2+x*3)+(y*3+g*3+(z*3+q*3))=k by omega] at hm
  exact pad ht hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end FS16Aster71.Tickets.Fourth
end
end
section
/-! Eliminate the later rows in derivative-index order, breaking ties by C+2*D. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Tickets.Fourth
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z cap₀ : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

variable {F : Type*} [Field F] [Algebra F R] {S : Submodule F R}

def saved (w l p cap₀ a b c d : ℕ) :=
  a+capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (cap₀-(c+2*d))

def fee (w l p cap₀ m a b c d : ℕ) := m-saved w l p cap₀ a b c d

theorem narrow_mem {v : R} (h : J.FS16FourthNarrow i w j l p cap₀ v)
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
  have ht : J.FS16FourthNarrow (3*d) (3*d) (2*d) d d (2*d) (J.raw h 0 0 0 d) :=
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

end FS16Aster71.Tickets.Fourth
end
end
noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Bevel.Tilt
end
noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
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
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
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

end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end FS16Aster71.Bevel.Tilt
end


noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end FS16Aster71.Bevel.Tilt
end


noncomputable section
namespace FS16Aster71.Bevel.Tilt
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

end FS16Aster71.Bevel.Tilt
end
end
end

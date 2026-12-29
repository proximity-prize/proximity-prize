import ProximityPrize.SubmissionLower.PeakVariableHalt7114
import ProximityPrize.SubmissionLower.QuickOrdinary
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Use the same upper height U in both the fee curve and the interpolation
trapezoid. This reduces the charge for a trace shorter than 1007. -/
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {U : ℕ} [NeZero U]

variable {θ x y z x' y' z' R R' : ℚ}
def localCutTest (U c m n t x y z r : ℕ) :=
  decide (U*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem local_cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : localCutTest U c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  simp only [localCutTest,decide_eq_true_eq] at h
  have he : U*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure LocalOffer (U b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : U*k<y
  cap : y≤U*l
  gain : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (U*both b u a w l*47253) y (y-U*k) y (y/U)
  bend : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (U*both b u a w l*hazard u) y (y-U*k) e (y/U)

theorem LocalOffer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : LocalOffer U b u a w l e x y) (h₁ : LocalOffer U b u a w l e x' y') :
    LocalOffer U b u a w l e (blend θ x x') (blend θ y y') := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := lt_of_le_of_lt (by positivity) hy
  have hp' : 0<y' := by exact lt_of_le_of_lt (by positivity) hy'
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/U) (y'/U)=blend θ y y'/U := by unfold blend;ring
  have hD : blend θ (y-U*x) (y'-U*x') = blend θ y y'-U*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hD] at hr
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr

def localNodeTest (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (U*k<y ∧ y≤U*l) &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*47253) y (y-U*k) y y &&
    localCutTest U (cash b u) (U*(m+n)) n (U*m*hazard u) y (y-U*k) e y

theorem local_node_sound (he : 0<e) (h : localNodeTest U b u a w l e k j=true) :
    LocalOffer U b u a w l e k j := by
  simp only [localNodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := local_cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := local_cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

theorem local_slash (hp : 0<y) (he : 0<e)
    (hc : Cut c (U*(m+n)) n (U*m*47253) y (y-U*k) y (y/U))
    (hd : Cut c (U*(m+n)) n (U*m*t) y (y-U*k) e (y/U)) :
    Slash c m n k ((U:ℚ)/max 47253 ((t:ℚ)*y/e)) (y/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  unfold Cut at hc hd
  have hpay : (((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)) := by
    push_cast
    field_simp <;> ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/U-k=(y-U*k)/U := by field_simp
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-U*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-U*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem LocalOffer.slope (he : 0<e) (h : LocalOffer U b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ U=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,U/κ,y/U,hk,by positivity,by rw [lt_div_iff₀ (by positivity)]; simpa only [mul_comm] using h₀,by rw [div_le_iff₀ (by positivity)]; simpa only [mul_comm] using h₁,
    ?_,?_,?_,local_slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

def LocalSuitable (U b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ LocalOffer U b u a w l e k y

def LocalTurn (U c m n t : ℕ) (x y z r : ℚ) :=
  ((m:ℚ)+n)/(r*r)+n/r+(20*U*t/((38*y+78*U*x)*z)+(U/2:ℚ)*t/(y*z))<c

theorem LocalTurn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : LocalTurn U c m n t x y z R) (h₁ : LocalTurn U c m n t x' y' z' R') :
    LocalTurn U c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hT : blend θ (38*y+78*U*x) (38*y'+78*U*x') =
      38*blend θ y y'+78*U*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<38*y+78*U*x by positivity)
    (show 0<38*y'+78*U*x' by positivity) hz hz' (show (0:ℚ)≤20*U*t by positivity)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(U/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem local_turn_sound (hi : 0 < i) (he : 0<e) (hj : U*i<j)
    (h : localCutTest U c (U*(m+n)) n (39*U*t*j) j (j-U*i) ((38*j+40*U*i)*e) j=true) :
    LocalTurn U c m n t i (j-U*i) e (j/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hs := local_cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
    (show 0<(38*j+40*U*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (U:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold LocalTurn
  have hsize : 0 < (38:ℚ)*j+40*U*i := by positivity
  rw [show ((U:ℚ)*(m+n))/(j*(j/U))=((m:ℚ)+n)/((j/U)*(j/U)) by field_simp <;> ring] at hs
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  rw [show (38:ℚ)*(j-U*i)+78*U*i=38*j+40*U*i by ring]
  field_simp
  <;> ring

structure LocalOfferF (U b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : U*k<y
  cap : y≤U*l
  gain : Cut (cash b u) (U*(both b u a w l+drift b u l)) (drift b u l)
    (39*U*both b u a w l*47253) y (y-U*k) (38*y+40*U*k) (y/U)
  bend : LocalTurn U (cash b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-U*k) e (y/U)

theorem LocalOfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : LocalOfferF U b u a w l e x y) (h₁ : LocalOfferF U b u a w l e x' y') :
    LocalOfferF U b u a w l e (blend θ x x') (blend θ y y') := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := lt_of_le_of_lt (by positivity) hy
  have hp' : 0<y' := by exact lt_of_le_of_lt (by positivity) hy'
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/U) (y'/U)=blend θ y y'/U := by unfold blend;ring
  have hD : blend θ (y-U*x) (y'-U*x') = blend θ y y'-U*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (38*y+40*U*x) (38*y'+40*U*x')=
        38*blend θ y y'+40*U*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<38*y+40*U*x by positivity) (show 0<38*y'+40*U*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hD] at hr
  · have hr := LocalTurn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def localNodeTestF (U b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ U*k<y ∧ y≤U*l) &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*m*47253) y (y-U*k) (38*y+40*U*k) y &&
    localCutTest U (cash b u) (U*(m+n)) n (39*U*(m*hazard u)*y) y (y-U*k) ((38*y+40*U*k)*e) y

theorem local_node_soundF (he : 0<e) (h : localNodeTestF U b u a w l e k j=true) :
    LocalOfferF U b u a w l e k j := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  simp only [localNodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := local_cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
    (show 0<38*j+40*U*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_sub ha.le] at hx
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,local_turn_sound hk he ha h₁⟩

theorem local_slashF (hu : U≤1007) (hk : (0:ℚ)<k) (hp : U*k<y) (he : 0<e)
    (hc : Cut c (U*(m+n)) n (39*U*m*47253) y (y-U*k) (38*y+40*U*k) (y/U))
    (hd : LocalTurn U c m n (m*t) (k:ℚ) (y-U*k) e (y/U)) :
    SlashF c m n k ((U:ℚ)/max 47253 ((t:ℚ)*y/e)) (y/U) := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  unfold Cut at hc
  have hpay : (((U*(m+n):ℕ):ℚ))/(y*(y/U))=((m:ℚ)+n)/((y/U)*(y/U)) := by
    push_cast
    field_simp <;> ring
  rw [hpay] at hc
  unfold LocalTurn at hd
  unfold SlashF
  have hh : 0<y := lt_of_le_of_lt (by positivity) hp
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/U-k=(y-U*k)/U := by field_simp
  have hsmall : (U:ℚ)/max 47253 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47253:ℚ) ≤ max 47253 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm,show (U:ℚ) ≤ 1007 by exact_mod_cast hu]
  rw [show (38:ℚ)*(y-U*k)+78*U*k=38*y+40*U*k by ring] at hd
  rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem LocalOfferF.slope (hu : U≤1007) (he : 0<e) (h : LocalOfferF U b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ U=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  have hUQ : 0 < (U:ℚ) := Nat.cast_pos.mpr hU
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,U/κ,y/U,hk,by positivity,by rw [lt_div_iff₀ (by positivity)]; simpa only [mul_comm] using h₀,by rw [div_le_iff₀ (by positivity)]; simpa only [mul_comm] using h₁,
    ?_,?_,?_,local_slashF hu h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


def LocalSuitableF (U b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ LocalOfferF U b u a w l e k y


section
variable {x y : ℕ} {xs : List Node}
theorem LocalOffer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : LocalOffer U b u a w l e i x) (h₁ : LocalOffer U b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      LocalOffer U b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOffer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

theorem LocalOfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : LocalOfferF U b u a w l e i x) (h₁ : LocalOfferF U b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      LocalOfferF U b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ LocalOfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def localPairTest (U b u a w l e i x j y : ℕ) :=
  (localNodeTest U b u a w l e i x && localNodeTest U b u a w l e j y) ||
  (localNodeTestF U b u a w l e i x && localNodeTestF U b u a w l e j y)

def localChainMix (U b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (localNodeTest U b u a w l e i x || localNodeTestF U b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && localPairTest U b u a w l e i x j y &&
      localChainMix U b u a w l e j y xs

theorem local_march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : localChainMix U b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (LocalOffer U b u a w l e s z ∨ LocalOfferF U b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [localChainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (local_node_sound he) (local_node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [localChainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [localPairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := LocalOffer.segment he hi hx hkj (local_node_sound he h₀.1) (local_node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := LocalOfferF.segment he hi hx hkj (local_node_soundF he h₁.1) (local_node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def LocalMixed (U b u a w l e q t r : ℕ) :=
  LocalSuitable U b u a w l e q t r ∨ LocalSuitableF U b u a w l e q t r

theorem local_bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : localChainMix U b u a w l e i x xs=true) :
    LocalMixed U b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := local_march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def localPageMix (U b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && localChainMix U b u a w l e i x xs

open Banner
theorem local_page_basic (h : localPageMix U b u a w l e i x xs=true) :
    Basics b u a w l e ∧ localChainMix U b u a w l e i x xs=true := by
  rw [localPageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure LocalCard (U b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,LocalMixed U b u a w l e q t (r t)

theorem local_card (h : localPageMix U b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    LocalCard U b u a w l e c := by
  obtain ⟨ha,hc⟩ := local_page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => local_bdr_mix ha.positive hk ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

theorem localPlainCard (hp : localPageMix U b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hc : ∀ q, start u ≤ q → q ≤ u → quickCheck a w b u q i x c xs=true) :
    LocalCard U b u a w l e c := by
  have hp' := hp
  simp only [localPageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine local_card hp ?_
  intro q hq hk
  refine quickBound ha ht hb hu (by omega) hk ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

end
end Aster71.Swell
end
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {U : ℕ} [NeZero U]

theorem local_rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : LocalMixed U b u₁ a w l e (Banner.width H) n r)
    (hd : d≤U) (hlim : U≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hlim page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
noncomputable section
namespace Aster71.Bevel
open Swell
variable {M b u h : ℕ}
def LocalPlan (M b u : ℕ) :=
  ∃ a w l d c, LocalCard M b u a w l d c ∧
    ShortCoverage M b u a w w w u u l d c (131071*b) ((b+u)*178324+1) 0 u

def LocalAt (M b u h : ℕ) := ∀ L g, (131071+h)*b≤L → L≤(b+u)*178324 → g≤u →
    ∃ a w l d c, LocalCard M b u a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem LocalPlan.apply (p : LocalPlan M b u) (hm : M≤1007) (hh : h≤M) : LocalAt M b u h := by
  obtain ⟨a,w,l,d,c,hc,hp⟩ := p
  intro L g hd hl hg
  exact ⟨a,w,l,d,c,hc,hp h L g hm hh hd
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
    (Nat.lt_succ_of_le hl) (Nat.zero_le g) hg⟩

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

theorem Trace.haltLocal {U : ℕ} [NeZero U] (hlim : U ≤ 1007) (ht : D.natDegree ≤ U) (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : LocalAt U H.totalDegree (Raw.index H) D.natDegree) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp (altitude d H) (topSlope H-H.totalDegree)
      (altitude_degree d hh.prime.ne_zero) hL (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact local_rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) ht hlim he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end

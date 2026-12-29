import ProximityPrize.SubmissionLower.PressureCap
import ProximityPrize.SubmissionLower.Sky036
set_option Elab.async false
set_option linter.all false



set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Iris71
namespace Residual4

/-- At the second step the child floor is bounded by c, even before time s. -/
def clockBand (c b u : ℚ) := (min u c + b)/(u+b)

def early {R : ℚ} (P : Residual4 R) (d y : ℚ) :=
  P.r₁ - P.r₂ + d * (P.r₂ - P.r₃ + y * (P.r₃ - P.r₄))

def earlyUpper (d y z ρ : ℚ) :=
  1 - (2*z-ρ) + d * (z-ρ + y * (z-ρ))

theorem band_mono {u c b x : ℚ} (hx : 0 ≤ x) (hu : x < u) (hc : 0 < c) (hb : 0 < b) :
    clockBand c b u ≤ clockBand c b x := by
  have hxb := add_pos_of_nonneg_of_pos hx hb
  have hub := add_pos (hx.trans_lt hu) hb
  unfold clockBand
  rcases le_total x c with h|h
  · rw [min_eq_left h,div_self hxb.ne']
    exact (div_le_one hub).mpr (by gcongr; exact min_le_left _ _)
  rw [min_eq_right (h.trans hu.le), min_eq_right h]
  gcongr

/-- A lower bound for the cube root using the stored cube root of ρ². -/
theorem early_root {ρ z : ℚ} (hρ : 0 ≤ ρ) (hz : z^3 ≤ ρ^2) (hz₀ : ρ ≤ z) : (2*z-ρ)^3 ≤ ρ := by
  have h₀ := hρ.trans hz₀
  have h₁ : 0 ≤ 2*z-ρ := by linarith
  rcases hρ.eq_or_lt with h|h
  · subst ρ
    have he : z ≤ 0 := le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) le_rfl
      (by simpa using hz)
    rw [le_antisymm he h₀]
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos h 3)
  calc
    _ = ((2*z-ρ)*ρ)^3 := by ring
    _ ≤ (z^2)^3 := pow_le_pow_left₀ (mul_nonneg h₁ hρ) (by linarith only [sq_nonneg (z-ρ)]) _
    _ = (z^3)^2 := by ring
    _ ≤ (ρ^2)^2 := pow_le_pow_left₀ (by positivity) hz _
    _ = _ := by ring

theorem early_le {R ρ z d y : ℚ} (P : Residual4 R) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hz : z^3 ≤ ρ^2) (hz' : z ≤ 1) (hz₀ : ρ ≤ z)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    P.early d y ≤ earlyUpper d y z ρ := by
  have hw := early_root hρ hz hz₀
  have hw' : 2*z-ρ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) zero_le_one
    simpa using hw.trans (hz₀.trans hz')
  have hbase : P.r₁ - P.r₂ ≤ 1 - (2*z-ρ) := by
    linarith only [P.pre₂ hρ hR hw,
      mul_le_mul_of_nonneg_right P.bound (sub_nonneg.mpr hw')]
  have h₁ := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hd')
  have h₂ := mul_le_mul_of_nonneg_left (P.pre_le hρ hR hz hz' hy hy') hd
  unfold pre preUpper at h₂
  unfold early earlyUpper
  linarith only [h₁,h₂]

theorem earlyUpper_mono {ρ z d d' y y' : ℚ} (hz : ρ ≤ z) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (hdd : d ≤ d') (hyy : y ≤ y') :
    earlyUpper d y z ρ ≤ earlyUpper d' y' z ρ := by
  have := sub_nonneg.mpr hz
  have hd' := hd.trans hdd
  unfold earlyUpper
  gcongr

theorem early_cap {R ρ z c b u x : ℚ} (P : Residual4 R)
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z^3 ≤ ρ^2) (hz' : z ≤ 1) (hz₀ : ρ ≤ z)
    (hx : 0 ≤ x) (hu : x < u) (hc : 0 < c) (hb : 0 < b) :
    P.early (clockBand c b u) (b/(u+b)) ≤ earlyUpper (clockBand c b x) (b/(x+b)) z ρ := by
  have h := hx.trans_lt hu
  have hub := add_pos h hb
  have hm := lt_min h hc
  have hd : 0 ≤ clockBand c b u := by unfold clockBand; positivity
  have hd' : clockBand c b u ≤ 1 :=
    (div_le_one hub).mpr (by gcongr; exact min_le_left _ _)
  have hy : 0 ≤ b/(u+b) := by positivity
  have hy' : b/(u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
  exact (P.early_le hρ hR hz hz' hz₀ hd hd' hy hy').trans
    (earlyUpper_mono hz₀ hy hd (band_mono hx hu hc hb) (by gcongr))

/-- Child payments use the clock selected for the window. A projection may
    be taken on either side, but its residual must be retained. -/
def atClock {R : ℚ} (P : Residual4 R) (u s c b Q : ℚ) : Prop :=
  Q * u * min u s * min u c / c ≤
    if u ≤ s then P.early (clockBand c b u) (b/(u+b)) else P.post ((s+b)/(u+b)) ((c+b)/(u+b)) (b/(u+b))

end Residual4

end Iris71
namespace Iris71.Residual4
variable {R u s c c' b x y : ℚ} {P : Residual4 R}

theorem atClock.weaken (q : P.atClock u s c b y) (hu : 0 < u) (hs : 0 < s)
    (hc : 0 < c) (h : x ≤ y) : P.atClock u s c b x := by
  unfold atClock at *
  have hs' := lt_min hu hs
  have hc' := lt_min hu hc
  exact le_trans (by gcongr) q

theorem atClock.empty (P : Residual4 R) (hu : 0 < u) (hs : 0 < s)
    (hc : 0 < c) (hb : 0 ≤ b) : P.atClock u s c b 0 := by
  have h₁ := sub_nonneg.mpr P.bound
  have h₂ := sub_nonneg.mpr P.step₂
  have h₃ := sub_nonneg.mpr P.step₃
  have h₄ := sub_nonneg.mpr P.step₄
  have hm := lt_min hu hc
  unfold atClock early clockBand post
  simp only [zero_mul,zero_div]
  split <;> positivity

theorem atClock.widen (q : P.atClock u s c b x) (hu : 0 < u) (hs : 0 < s)
    (hc : 0 < c) (hb : 0 ≤ b) (hx : 0 ≤ x) (h : c ≤ c') :
    P.atClock u s c' b x := by
  have hc' := hc.trans_le h
  have hm : min u c'*c ≤ min u c*c' := by
    rcases le_total c u with hl|hl
    · rw [min_eq_right hl,mul_comm c]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    rw [min_eq_left hl,min_eq_left (hl.trans h)]
    exact mul_le_mul_of_nonneg_left h hu.le
  have hp := lt_min hu hs
  unfold atClock at *
  refine le_trans ?_ (q.trans ?_)
  · rw [div_le_div_iff₀ hc' hc,mul_assoc (x*u*min u s) _ c,mul_assoc (x*u*min u s) _ c']
    exact mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hx hu.le) hp.le)
  split
  · have h₃ := sub_nonneg.mpr P.step₃
    have h₄ := sub_nonneg.mpr P.step₄
    unfold early clockBand
    gcongr
  · have h₃ := sub_nonneg.mpr P.step₃
    have h₄ := sub_nonneg.mpr P.step₄
    unfold post
    gcongr

end Iris71.Residual4

namespace Iris71
open Residual4
variable {m : ℚ} {L : Layers m}
def ClockPressure (L : Layers m) (z s δ b Q : ℚ) : Prop :=
  ∀ i < L.n, 0 < L.R i → z < L.level i →
    ∃ P : Residual4 (L.R i), P.atClock (L.level i-z) s δ b Q
structure ClockCheck (q s δ b ρ x w z : ℚ) : Prop where
  pos : 0 ≤ x
  root₄ : w ^ 4 ≤ ρ
  root₃ : z ^ 3 ≤ ρ ^ 2
  lo₄ : 0 ≤ w
  hi₄ : w ≤ 1
  lo₃ : ρ ≤ z
  hi₃ : z ≤ 1
  pre : x < s → earlyUpper (clockBand δ b x) (b / (x + b)) z ρ ≤ q * x ^ 2 * min x (δ) / δ
  post : postUpper ((s + b) / (max x s + b)) ((δ + b) / (max x s + b)) (b / (max x s + b)) w ≤
    q * max x s * s
variable {R u s δ b Q q x T₀ w z ρ : ℚ}
theorem clock_le (h : ∃ P : Residual4 R, P.atClock u s δ b Q) (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hcheck : ClockCheck q s δ b ρ x w z) : u ≤ x := by
  by_contra! hxu
  obtain ⟨P,hP⟩ := h
  unfold Residual4.atClock at hP
  have hR' := hρ.trans_lt hR
  have hub : 0 < u + b := by positivity
  have hy : 0 ≤ b / (u+b) := by positivity
  have hy' : b / (u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
  have hc := hδ
  have hcs := hδs
  by_cases h : u ≤ s
  · rw [min_eq_left h, ite_eq_left h] at hP
    have hP' := (hP.trans (P.early_cap hρ hR hcheck.root₃ hcheck.hi₃ hcheck.lo₃
      hcheck.pos hxu hc hb)).trans (hcheck.pre (hxu.trans_le h))
    apply hP'.not_gt
    apply (div_lt_div_iff_of_pos_right hc).mpr
    have hx := hcheck.pos
    have hx' := le_min hx hc.le
    have hu' := lt_min hu hc
    calc
      _ ≤ q * x ^ 2 * min u (δ) := by gcongr
      _ < q * u ^ 2 * min u (δ) := by gcongr
      _ ≤ Q * u ^ 2 * min u (δ) := by gcongr
      _ = _ := by ring
  · have hsu := lt_of_not_ge h
    rw [min_eq_right hsu.le, min_eq_right (hcs.trans hsu.le), ite_eq_right h] at hP
    have ha : 0 ≤ (s+b)/(u+b) := by positivity
    have ha' : (s+b)/(u+b) ≤ 1 := (div_le_one hub).mpr (by gcongr)
    have hxs := max_lt hxu hsu
    have hx := hs.trans_le (le_max_right x s)
    have hd : 0 ≤ (δ+b)/(u+b) := by positivity
    have hd' : (δ+b)/(u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
    have hdd : (δ+b)/(u+b) ≤ (δ+b)/(max x s+b) := by gcongr
    have haa : (s+b)/(u+b) ≤ (s+b)/(max x s+b) := by gcongr
    have hyy : b/(u+b) ≤ b/(max x s+b) := by gcongr
    have hP' := (hP.trans
      (P.post_le hR' hcheck.lo₄ (hcheck.root₄.trans hR.le) ha ha' hd hd' hy hy')).trans
      ((postUpper_mono hcheck.lo₄ hcheck.hi₄ ha hd hdd hy haa hyy).trans hcheck.post)
    apply hP'.not_gt
    calc
      q * max x s * s < q * u * s := by gcongr
      _ ≤ Q * u * s := by gcongr
      _ = Q * u * s * δ / δ := by field_simp
theorem ClockPressure.width (h : ClockPressure L T₀ s δ b Q) (hT₀ : 0 ≤ T₀)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ)
    (hcheck : ClockCheck q s δ b ρ x w z) : L.Width ρ (T₀ + x) := by
  refine ⟨add_nonneg hT₀ hcheck.pos, fun i hi hR => ?_⟩
  rcases le_or_gt (L.level i) T₀ with hle|hlt
  · exact hle.trans (le_add_of_nonneg_right hcheck.pos)
  have H := h i hi (hρ.trans_lt hR) hlt
  have hu := clock_le H (sub_pos.mpr hlt) hs hδ hδs hb hq hQ hρ hR hcheck
  linarith only [hu]
variable {n : ℕ} {x : ℕ → ℚ}
theorem WidthGrid.byClock {q δ b Q : ℚ} {w z : ℕ → ℚ} (h : ClockPressure L T₀ s δ b Q)
    (hT₀ : 0 ≤ T₀) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hn : 0 < n)
    (hcheck : ∀ j < n, ClockCheck q s δ b (strip n j) (x j-T₀) (w j) (z j)) :
    WidthGrid L n x := by
  refine ⟨hn, fun j hj => ?_⟩
  have H := h.width hT₀ hs hδ hδs hb hq hQ (strip_nonneg n j) (hcheck j hj)
  rw [add_sub_cancel] at H
  exact Layers.Width.relax L H
end Iris71

namespace Iris71.Certificate
open Residual4
variable {n S i s δ b v r u w z : ℕ}
def clockPre (n S s b v r u z i : ℕ) : Prop :=
  r*s*S*(u*n*(S-z)+b*S*(n-i))*(u+b) + r*s*S*(u-min u s)*(u+2*b)*(S*i) ≤
    v*u^2*min u s*(u+b)^2*n + r*s*S*(u-min u s)*(u+2*b)*(z*n)
def clockPost (S s δ b v r u w : ℕ) : Prop :=
  let D := u+b
  let f := w*(s+b)
  let g := w*(δ+b)
  r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3
instance : Decidable (clockPre n S s b v r u z i) := by unfold clockPre; infer_instance
instance : Decidable (clockPost S s δ b v r u w) := by unfold clockPost; infer_instance
theorem clockPre.sound (hS : 0 < S) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hb : 0 < b) (hi : i < n) (hz : z ≤ S) (h : clockPre n S s b v r u z i) :
    earlyUpper (clockBand (rat S s) (rat S b) (rat S u)) (rat S b / (rat S u + rat S b)) (rat S z) (strip n i) ≤
      rat r v * rat S u ^ 2 * rat S (min u (s)) / rat S (s) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hs' : 0 < (s : ℚ) := by exact_mod_cast hs
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  unfold clockPre at h
  have ht : (r : ℚ)*s*S*((u : ℚ)*n*(S-(z : ℚ))+b*S*((n : ℚ)-i))*(u+b) +
      r*s*S*((u : ℚ)-↑(min u s))*(u+2*b)*(S*i) ≤
      v*(u : ℚ)^2*↑(min u s)*(u+b)^2*n + r*s*S*((u : ℚ)-↑(min u s))*(u+2*b)*(z*n) := by
    rw [← Nat.cast_sub hi.le, ← Nat.cast_sub hz, ← Nat.cast_sub (Nat.min_le_left u s)]
    exact_mod_cast h
  unfold earlyUpper clockBand
  rw [← rat_min_cap hS]
  unfold rat strip
  simp only [← add_div]
  field_simp
  linarith only [ht]
theorem clockPost.sound (hS : 0 < S) (hr : 0 < r) (hb : 0 < b) (hw : w ≤ S)
    (h : clockPost S s δ b v r u w) :
    postUpper ((rat S s + rat S b)/(rat S u + rat S b))
      ((rat S δ + rat S b)/(rat S u + rat S b))
      (rat S b/(rat S u + rat S b)) (rat S w) ≤
    rat r v * rat S u * rat S s := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hr' : 0 < (r : ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  let D := u+b
  let f := w*(s+b)
  let g := w*(δ+b)
  change r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b)) ≤ v*s*u*S^2*D^3 at h
  have ht : (r : ℚ)*(S-(w : ℚ))*(((S : ℚ)*D)^3+f*((S : ℚ)*D)^2+
      f*(g : ℚ)*((S : ℚ)*D+w*b)) ≤ v*s*u*(S : ℚ)^2*D^3 := by
    exact_mod_cast h
  unfold postUpper rat
  rw [← add_div, ← add_div, ← add_div]
  field_simp
  unfold f g D at ht
  push_cast at ht
  linarith only [ht]
def clockTable (n S T s δ b v r : ℕ) (R «Z» «X» : ℕ → ℕ) : Bool :=
  monoN n «X» && (decide (S = 100000000) && allN n fun i =>
    let x := cell «X» i
    let u := x-T
    decide (T ≤ x ∧ (u < s → clockPre n S δ b v r u («Z» i) i) ∧
      clockPost S s δ b v r (max u s) (cell R i)))
theorem clockTable.sound {T : ℕ} {R P «Z» «X» : ℕ → ℕ}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r)
    (h : clockTable n S T s δ b v r R «Z» «X» = true) (hi : i < n) :
    ClockCheck (rat r v) (rat S s) (rat S δ) (rat S b) (strip n i) (rat S (cell «X» i)-rat S T)
      (rat S (cell R i)) (rat S («Z» i)) := by
  obtain ⟨h₁,h₂,h₃⟩ := rankTest.sound H.count H.scale hZ hi
  simp only [clockTable, Bool.and_eq_true] at h
  have hscl := of_decide_eq_true h.2.1
  have hcell := allN_eq.mp h.2.2 i hi
  simp only [decide_eq_true_eq] at hcell
  obtain ⟨hT,hpre,hpost⟩ := hcell
  rw [← rat_sub hT]
  refine ⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
    rat_one H.scale h₁,?_,?_⟩
  · intro hlt
    have hu : cell «X» i - T < s :=
      lt_of_not_ge fun hge => hlt.not_ge ((rat_le H.scale).mpr hge)
    simpa only [rat_min_cap H.scale] using
      clockPre.sound H.scale H.count hr hδ hb hi h₁ (hpre hu)
  · rw [← rat_max H.scale]
    exact clockPost.sound H.scale hr hb (H.root i hi).1 hpost
theorem clockTable.pay {T : ℕ} {R P «Z» «X» : ℕ → ℕ} {m Q : ℚ} {L : Layers m}
    (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : clockTable n S T s δ b v r R «Z» «X» = true)
    (hQ : ClockPressure L (rat S T) (rat S s) (rat S δ) (rat S b) Q) (hq : rat r v ≤ Q) :
    PayTable L n S «X» :=
  ⟨by simp only [clockTable, Bool.and_eq_true] at h; exact h.1,
    WidthGrid.byClock hQ (rat_nonneg _ _) (rat_pos H.scale hs) (rat_pos H.scale hδ) ((rat_le H.scale).mpr hδs) (rat_pos H.scale hb)
      (rat_pos hr hv) hq H.count (fun _ hi => clockTable.sound H hZ hs hδ hδs hb hr h hi)⟩
end Iris71.Certificate

namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate
variable {μ : ℚ} {N k S : ℕ} {xx : ℕ → ℕ}
lemma upperBandSum (hk : k ≤ N) (f : ℕ → ℚ) :
    Iris71.Certificate.segment k N f = ∑ j ∈ range (N-k), f (k+j) := by
  unfold Iris71.Certificate.segment
  have h := sum_range_add f k (N-k)
  rw [Nat.add_sub_of_le hk] at h
  rw [h,add_sub_cancel_left]

lemma splitBand (hN : 0 < N) (hk : k ≤ N) {r : ℚ} (hr : r ≤ 1) :
    (N:ℚ)*r ≤ min (k:ℚ) (N*r) +
      ∑ j ∈ range (N-k), (if strip N (k+j) < r then (1:ℚ) else 0) := by
  rcases le_total (N*r) (k:ℚ) with h|h
  · rw [min_eq_right h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)
  rw [min_eq_left h]
  have h₀ := strips_lower hN hr
  have h₁ := sum_range_add (fun j => if strip N j < r then (1:ℚ) else 0) k (N-k)
  rw [Nat.add_sub_of_le hk] at h₁
  rw [h₁] at h₀
  refine h₀.trans (add_le_add_left ?_ _)
  simpa using (sum_le_sum (s := range k) (f := fun j => if strip N j < r then (1:ℚ) else 0)
    (g := fun _ => (1:ℚ)) (fun _ _ => by split <;> norm_num))

theorem clippedMass {L : Layers μ} (hm : 0 ≤ μ) (hN : 0 < N) (hk : k ≤ N)
    (H : PayTable L N S xx) :
    ((N:ℚ)*μ - rat S (diff xx k N)) * L.scale ≤
      ∑ i ∈ range L.n, min (k:ℚ) (N*L.R i) := by
  have hp := H.segment hk le_rfl
  rw [upperBandSum hk] at hp
  have nn : ∀ j, 0 ≤ L.density N j := by
    intro j
    exact le_min (mul_nonneg (Nat.cast_nonneg _) hm)
      (div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le)
  by_cases hh : (N:ℚ)*μ ≤ rat S (diff xx k N)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) L.pos.le).trans
      (sum_nonneg fun i hi => le_min (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (L.lower i (mem_range.mp hi))))
  have hs (j) (hj : j ∈ range (N-k)) :
      L.density N (k+j) = L.count N (k+j) := by
    have hu := (single_le_sum (f:=fun a => L.density N (k+a))
      (fun i _ => nn (k+i)) hj).trans hp
    apply min_eq_right
    by_contra! h
    exact hh ((min_eq_left h.le).ge.trans hu)
  have ht := mul_le_mul_of_nonneg_right hp L.pos.le
  rw [sum_mul] at ht
  have he : ∀ j ∈ range (N-k), L.density N (k+j)*L.scale =
      ∑ i ∈ range L.n, (if strip N (k+j) < L.R i then (1:ℚ) else 0) := by
    intro j hj
    rw [hs j hj, Layers.count,div_mul_cancel₀ _ L.pos.ne']
  rw [sum_congr rfl he, sum_comm] at ht
  rw [sub_mul, sub_le_iff_le_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => splitBand hN hk (L.upper i (mem_range.mp hi))

end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
open Finset Data
abbrev value (v : ℕ) := rat 100000000 v
def fastR (i : ℕ) : ℕ := (0x130f7ea538984c491d04c0e5006025fb3e7dd72f7aadbf3978db6c554baf0cd48a5cb9fe2db2dfdd0d9d96cf544e24b4fe197d259c0d44812c8153eba961121dba4af0ce620256c86abe12b05373d795531f9244a91d3455253d0c221f29897b18a94954d96cca32f0543650d9db075280e1fc7193d7ac0e349d425a12e4de3b6027269325931931a3b1dbc975733ee24aee53a8f25188cc77925cfaeadc916d9401a47f9b4917239e55afc919feb9b6c8b857b7c64505d953722248097e90e30d556c859eeb8f24212c287d20ab0dcc69026603f3c7fb9e56d23f2070c851f31fd9a38f69e47f5c79d66a4b63c2ee4afb1db9504ef8ead9a3cb473f47b616393e1eda31c410638d8df1819e646e1419e8e364e1fe4b1ac91fa668d359acbd46835471d6335ee86d719519ce708c79e5ecc46258043de30707914317da7e4aa8bbe6329345c7c528aa2d82d27951663c421a8b0312a97456a23346e2a95f53eb14ed6ebd08a47f4960c50c9a7b7627a9e207113777e6e6898d0917ec4af2b124624be9976d1201f388188d2505844451d50d7a21d41c333108cce5ce8817ca808c3f49881e21eea6ae2f0f180f404875d77baa439775846e1c01862df0da3b686686a35830a433a6c2a3e19196ebd90c2fc484085e96c0d0c2dd7c88921632253bf0abc398e7852fb37a94280a6b4d6134baa54d094915fbb84762ea44c223eac49e1065feb5507d65a22883bcddb5b41c748cdae0d81230bb0664065a28303c0da7c16ac0e5ee0a9d1807b04f21afaa824ad83ec410e53237a07b9de5a50380985cb8192240efc0b1ff9c9204d776b63020f7ed9c80d9a477ec055c667a601f5e1cef009ececbf802159a6b3ff9a79b51ff152059eff2e888df7f6943c8d3f9da34e61fc35330defdbeac7b67eb1630c2bf41b997cdf9561aa2efc4f3af087df9b79eebee5ea8eb9f677d7d26fae0344a27d4241afa3e8a364a7df39a6b578f97198e627c8b016d4be2e9ce2a1f0bdd5eeef8036922e7bd3f7072bdd31e6ed1ede218566f695a55fa7b1d22ad0bd77bb0701eb07334def5284dfc77a66848efbd1c72c341e82d27966f3bb635a079b01cdd7bcc145bbe5e553f5f2cf24ee5d9f78f9ebc96bc66340961e27b9f272f0e2d5de97843f1840bc0b3dc469dfa423f9aef7733cb3778e2e3f23bb06305e9dccd8531eee0c0003b76d8a22cc3b55a3e6fdd9f7c3992eca13aed076234d7f73afb0080f1d722dffa6eb36e4ecd756e306a23aa078ed49d44edb222e9ccfe69a74b94b203ba460d45cdd17bb5deee86387cae74049dd58b9ebbda46dcea97100ce6fa8178d735028be4b9918a2359cbd80d59ae591ebdca729bec0f3b93772dcf9c9078bbd6e429c760871e7e7fd7b8dd77ebf1c637ed014e2c2146f471341cbeab883996b21c36931fd0e15ad375070808a88e3829d7759dc09b5b898dff404de76fcd3192a37d03226b9bdce6a822de8da91986f1a1212fb776a99a09bb025fc3add27c094c6e672c415b71d3deb5db8373c2d6dbc24bc036db48055e36c3ef36c9b56d00a04da5d4b0c86d020e890366abd98a1b2a3adff6d8f8beeb76c4fd713c3611a92d6dafdb452fad794a7cfc6b9dda2fa35b8b21209ad13c7186d631062d56aec1816ab55fd86381aa4d34a28d4cdda78f6a3a9103735071c3f39a7878eb9ad36b2528969894531034ae7dc2c1a4c2d64aed208e6b3368d834db13455fd0c09a1ff0c464d0a71f9106827603dd33fd9a393d9f3c319dacf45d03b36776c796033a55568c99c7a47450cde4f92c166c66b20e334d2eb96599b94e32ccc849adf266164b1c6b2f5264a1996f9475facb24b5d11656667c70b29d3c3a39943a33c6cc9c54a7fa64b6c15fd324570a955917c14658c8665969f64075826731edc3b7658ebeea3c0c707e310463582c5b2b1963584918c02b64c4c5a9e7f3f62a93e3ee313ec631698947799b4c44c6897d61fa8e13230e775dec1868d35306c2ef657fe614c1c1a1309044adc583d3ea15ac192df317609de8968b03932bff5811b99578c036d63315feff3cbf2fe24037157e6444050bedb4b0ca5f423dfe6af8b6d35517badeb302bd803e4775e94c772caf34b9dd2978f88fedabc25b06e45de7906e9aede26517576443354cbacba20d15d3a99380ae87b2b5697390d6800b97213b165c8de21602e315f2c8d70de7a8c4b81905ea15be16b502addb2bdac96e2d20998b6c0794785b35352edad8518e4656b7cc9caeb5686e5ba5a893ffb32d2f266e0568cd77462b410e5b9a59dd8bff12cd9549cb9661f2a348b2b9dff69593219851ac83a395e16371e3c1cb1635da8c5886e8d8bac2e137f5560c5a51dab00d5f68657dbfa4632bd8a47f4d5e1a6f7aaaeb7e5cf257314e1a8ab8356bc655b70440e4ad62f17835686e4a39ab2e2a5da958c72411eac0e8300a55dcbe301aad91f8a89561f10c1caaba9b0705532db0f8aa84366ae153780b5dca9673a2bc54893b9252a2f6f270950d215298a8146111153dfe009d29dac9e7c54e2d2f6bea6c2105ad5336c8c82a98646d6454b895b6f6a57048aec528df6207a931e61c3948e69a826a41f0ab4851e56866ca8dda7e3bd4644edf6ca2ce57158513d1ff00a8898c577143a457226a17e2e7d350951d123a83593a2694104d75f0a02e9198d4fed6024327e1bdf0393e66700a29edf8117c4f45e97de278e0b6cf53bc9228589d90fdab64e9eb9784273a7c453d392cf03709c43080714df7d06d3a6e710a6213691da8849af5a0e034d512eb7ca693c8bd4933f7e2e7a99a8c8ee84caad4b40a640a4b8e1315f0ac76985c80eba4c04c2bf225eda4c7a12ec7539ea9710c993b4b5ef9375259ac918c92c30bee8695c5a3a4d4ab9787c0a54811dc3d299b4e250947b0fdfc4a1440edea4f57f426d270702d9093310f075496f52eea24a3117c592473de8da91e7a1e0b48caaee11a450c8bb9921e1e2d10909ec933a48265529823fea532711f51113648f5685ca54782462d423aca713bd1cc16b55a8e0ed871746de82530235ace92f51a32f2cc48cc7c1f84463b0a02c23091be44917a5a93ce8b814330d4597dda5ca2b78f3c851519904f48a3b5cefa44f4fda6c226628d125128ea9b0888f6100c044526a71a2214e8d8591004f713c87b15d60343b02473e21c3cf89050d7c7a314866d45c8f430e2c1c4a172dd1abd0af534c768529ca265426c81db3212211c5dd086f289a483e6eb5b041cb26225a0d16dc37505ea5774282a4aa4d0412a19652a080f14d6d0366c325a816307e5540895c18820309c9e6100e46d8548022051013fe8eeb2c9fe06ff1bcfe63587007ee1a2bc83f48d1ac21f906b83c4fbe385c9a7da1e1dd63ea9057e49f408f9190f964f77ca7c62c368b3e098aa4a9ef0dc5908f6e7af7a07b244857f3d6a619c79ea15218fcf46bafba079e671a823ccb8ae4a9e51f11128f1f0fa3c478a94059e3c2d06fdf9e02b98220ef7791074776cb57173b8ed66b09db3abad6cecff762907630d1f6c3af0f9b049d64c7d58cea88abb7c74f596f5e3a53715439d160e3df8e81333d0e73bb057e839b63ddf31cc77f2b1ce59f109a272811ea4939195fdbb1c791ae27ce32c444167147e3801387cd7d641c2ae1aaa0e0bad0fd2700f552d337e0a65d79bdcd3cb18de4ab90c06ed774cc83744cc0231b8ef18c94dbdbfeb5e6da04382f36a9495779b413b38e8d96ea44b86c69c27a0360e1ef299af3b11b04d702ac26c6b33f2dff35734d6b49aa6537f08d49818ab069fed5e7834d8d55b91a5922b24cd22eec45668ca6cc8a343eb75ff9a0c1f0364cfc7296d46796b8c0233a4f417899bf48c228cd60d2a3a6663bb0fd330b8c23e1972a03fb4cafbea746653174ff1327280295192625ce8cc8987376063ffe7da631d9d0cec98d9d9c280c636704a062cf14f3f31417ebe1988dbc70d0c3d5e39d2619efda3930a98aa3e1841ce302cc176d027c606fa346f3011f52fb97f60f58c0bf1938ae85f410741e2f7abf14417aa80443cbcbd2001c5e132afe12ee3e9072975f214ddcba6288fe85ce60febb2e4d73c151713f2d27cb809768f25bb9b78182db75ffee16c8f53098b5b1ebaac5a8e233ce2d21ae7f7967e28c86cb35beb56a596354a202c8c6006016338dfbe4b10778a5e58394d3c62bf77559295e9252ec4aeb496ba057100e9e92b62ef431959eeec698ac6348c3655e79a62a2acece91e1554eb2ae8aa139201e54bff22a62a3b14175150b1ac51ca7c575c505399179fb29a7c0a9694c17e00aca578f76c852730c7472914d52221478154b28a32e1a692514dd26332882525fc942ee11438a0e4e23c850296b2ef27f03945113e5e1cdc89e9d527a84f05d8a3d275e8ab92139d17ebfc9c576ec8c4de31c97126cd47a7c935483e55c9a133ae084cc138e7c263c7101c930c2632dc97d0ba8e44ba02f7e825ac07bcb12c3ff4fec958ff1b2a4a80024e5251c0cd35127c0fba989350e44344960b3549248c8145b123457f3949113964b448424499a23fd6619611ecd87e588ed80bec04724b8311236ebc59991a591e13c8c9e495e04608103a122e085177115e84a58c8a6652f1c44ec4edfe2252c16a09117b157a088302d10643d1765a421c5726ee90d118870485fbdc3c842b788edb21389949e108abac67883c965130419e88ec320ac3725b904498ac3c8198cc4cc408678b5820204d3410ffeb2d2087f6a16bee3f6f5ab801f94dcadf0fb909d54c7d3d495c23e593170c1f09e6d3c0f739e572c7b12693583d43ff6c31e7f6cedc0f2e70fcd478e97b7ca3c2fc74731df5704c68ee9826f8076c2858383b1c8baf11d6bf24880ea4d35cb0749d8cbf23a0a4f62b1ce2f443c0e6064765c727a96c8238f91532f1c5a77a8d8e1c3673087059a95c237e8e00361bd27dec08dd84a0e0c6e3aca5fe36d9b2cb81b4b088b90d94a007d06c1dffe0c35cb909701ac4190fe8d513925e46a035016034be7c8711a3db10c60d0e16334c67eac163033b279d3019b7d21f80ccb3800c065d45a59232a78bc9619327df390c889f64ec63c021ba0319db5d1218adb63f20c464d3ca861ae1e7923094fb6a918297cc5a0c04426b505f9e57bec2f8d6030917a5d357e8bc27fdb105d90d4ea42e86e7d9d1722bbd4e8b81067d305b859d94a2d81963a616a0382a70b3fd74a7c597cb99382c7d6f44b161e4a55a0afef34384577630fba2b7a770b7159cf463f8abe5b712055720c24e2a78b1c33151c387428a7e10e4e4537053ada297823c41149c18b6c8a3e14b9685171107d62878d18b8141c976f689fe6812e84f744bca2277abfbe7139db6f5989bf0c1fc04d7a0f1b8267df32b6131f79b6089800219084b8264506258270ccf12a1e233a89414b4318498d55a3024883dcc21224f30900902e8ee40479aedae8238f5f83111a8aee9808c4dc777445ab3774e2297db802112d18a32088727492043be3e65621a1b789010b2331fe0849cadbe441d40e62a20acf99e110380167a080cc8b7983fecb3cae1fb9a7fe80fbe86a2007d022742c3e083b7f01ec7c92bc0f45c61880793d9bac43c26b2ec41dd763eeb0ecdc338c0757f046ec3a48281541ce87f5c20e5681971871c67e7d4386ca99c81bfb22da20de004f1306e14281b8369446cfc1b0f562600d6a5131186a6820f7434bf0fb561a25215b00cf56a70b066c28a43432ed15198193c8cf930c8154fd30632386d4c311e689de1855a1ed50c0e155b505f8b3b4682f531ccb01770699a10b9bb04bd05bf9ce1c02d8b45234168cede170b2a2ad078586f67ed02bc6f638415ab392fe0ab98a31b854ec3391c2a0645c2614cb568890a49d4051051705e59028494abc013ed5193209db0e34104dfc1841426901d7fa131136ab8096d3f04884a8f943c824dad7ea4123712f3609006d2198472b087ac232995822115ef466808949fa61043ceaec0c217c73a3e1088e9f1c0829de2890407ac4cb41fd391b540fb5038db07c030c9283d2f8cc0c1e2f1160c0ee3525d30757a0413839ed4db5c1c8f16d9e0e13e8d1406f035f63036b4544741af3c92de0d46dad2d0689fc0f283384f350c195d52a260c7c3df400624fd8ec0305f84c2817cbe12520bb429aad05c14671a02d446aa14163fa6d1e0aeeb796d055ee3d3282a34103b014b8da94e0a2c03d6c04fde41a30272eeb9d41337b8ee6096c2d6f3049e572f3824357f5fc11bc84e6008af56cb304404ec05021485ce1810478938a07f5a65bb03e3de95a01e68271600ed919d60073f4762d03891cfd601b95961e80d7195cba068c6af9b03302357f018d17bf800c1169c6405dd4968302d90ed070161ccab0c0ab9136a4053223f3902840156a013789cda8096925e80048b475aa023122f92010e6415900822506f203e90f5e501e0a3d5e80e674c73c06e567994034bebf6c0192befdc00bfdb18c005b373c3402b4695d00147bef8e009abebe88048dc82ba02233d3360100054d90077543f2003762afc201995dd1600bc1825b8055e500e0026f21f440118304c8007cbe3bd8036e06d00017c9ce8600a1f41c2004344090001b095ae400a5df7a0003b18390001274217800436f594000000000000000000 >>> (37*i)) % 137438953472
def fastZ (i : ℕ) : ℕ := (0xbe9c54b7cf90d6f972d85f1e715be1d0cb7bfa682f775635edebd6bd9d9a17afb6daf57742de9ef40bd1dfc979fc1d2f37876de5f151bc9e33f78fc762f178fdde1f208bc1e40177fc78aef78d6dddf164bb9e20976fc23aed78015d9ef61bb1dd5375fb76eeb767c5d5ebfeba9d5dd74fa722e974465d1e73aba1cba373f914ae7715edcde111b99bea172f75dee56dc4dc9d984b91aed171f54dae369775c5d08eb899c3370f2e32e16474dc1c630b8186bf6ff01e2df5ebd5bdba65b796e756eecfdedd584f5b9ad2eb71534f6de9822db5129db59e87b6935476ce5aa2d9494bdb18e6eb61145d6be175ad740b3dad7ce1b58f0896adce3ed53761da969dfb50c9c969d7f46d32d53da55565b48a01968d2a6ed122895a13f71b40737367ccfa6cf1700d9d2802b3843d566c6eeacd0ab9d990f13b30113965c0832cafdb2d94f4a5b27db9b64b9b76c8efea590d8b4b1fa2f763b28a6c6e16058cbb3db17674762aafc2c4d2125889c40b0f288761a30bac2c2005847bb9b06e6b5609ab8ac0b128d8059a7afea1c95f92026be9f8a57c3607af659c15e88e82bc8d2457810d6aee0e975d7f69eba79f4d73ea12ae5c0455c75866b865fb56fc1b9add6ec95b6b3d2b6513656b97c9ad51a1b5a608deb43ba45676c3faccc239595577eb225445633f18ac4671b5849fa6b00e1555f1052abc08bf573e14eadf61655adfeaab3a71f5631c66abdd44d56addfaab423555250eea9c3a0d527a2daa2d9fd5417ed2a7a92854e44d1a9a6e6f530a60ea58dda54a0dcaa91ff8b51fc696a371b5545d514a898d4550ee05aa154b7d419aaca81179d4fdf3569f36e0d3d5e91a789e8b4ecff7e9d182e53920bfa70220b4dc04c29af89fd34e133a67a2174cb031a98d8335309feba5f1ea74b9fa7e96b6e7d2c5ce3a5697b74a8eade9494bb528181aa4e0d43497d42e9271acd23d18ba457f41486b666904dbad1f8934a3cedaf47591768e28e351b3f13a34588546465568c0325d16f323a2bbfbf45331f689dc7fd12a563a232355441f74e87b4efd0e55cea1a833f430b54e858c74d0a0462a11df7b41f6bea83630d505b11ca09380140e1b1a8138b75015bf8a008cc93fcc2c67f0d70cfd04f39f7ddcd3eb62ee7ce1394f8ac0a9ef2b073d9fb7e7ab40dcf451399e674733c88c667885edceff47e9ddba053b7159e7656d74eb95d59d4fbbb3a5971a7426c7ce7353a9cc398b39410c671f5bece2d2aa9c3736f38282966fc3b9cde6e219baa95f370ec7a6d90b6cda079c9b1db5735f4e6a6b5cb4cd59f179a9094d34da8526927b14d1348f9a0333933bfa2666f1aacccc800997591732a43d264ba9f4c8596698e7adb318854e62828ccc3e8bd9859881306be8a6049714bf760297cb1ff2f4ef725e0f4bcbb0130973c7512e317f65bd4194b68a4496ad8692d1380e5997d7cb21139961e5452bf4fa2575a85cad960d958edd92ad5ea2551c214a918b994ff21d29b650252dca7ca4993c946f20b28962ae509c17ca0178f93ded99277579a4e5a6e49b93af934e4bf26543ae4c17a9c970d9892bd77325326da49d3c7c928545922c5ad2410112478ec6c8dfab2919af6522ed23a4548a34896dda910949121c9a4a43015c484deb8907752920a592e40b8eec804d498fe51231f80ece3e6f5847bb9878f528751e5bb1a3c2496c77236e8ebfb151d35e0239d8a7c728af98e2c8fb1c0f76a378b8946df0238d9921d1ae874a353d37c6952e78d0566f19c0d8632edb1c64b33f8c715e91898a0a309cf446011288bdd081176fcc22e4afcc5b6c9b8b4862b164659e2bf7c8c56c5948ab36dd151c48229a3554521c0c8a1e28d13f195e274da044d7000898892f12c641a24f6a6448c16988f2ab9119a49e229e64c441041885c721106dad62044d8c3f5c8387c5e590f406aa1de9ffc3aa62a872f0570e128061b8dd6c35ed2f8697d0d0ce3ece19305ac31318d86004730bb4aee16d188c2c733d856867b0a84c4a14715dc27b23984d031909542ca120fd6c22ee7c8437a3f0822e5a0facf041e27ff839ebe306f0eda0d48a7c195ebb83057f505be4320ae2f941492aa826be6b048ae4e087be1c0fc3c681d1f370356d0a06135e40af2078137a4b022205203a96ac061d67809cf9900ec806013e0440145e08001f12ffb640dfed1273fc6b697f668aafe7f449fc62cfbf78dfc7ecac54fd4789df9f2fa3f2ad927e2e9fefc0f0edf781a3bedca227d9219afad5d19f50ec7be8e3a67cf531af99bd05f29a62be3fa167c57e6cf861095f02470bdf0d6b7bba384f7257a1edacedbda1d9b7b1c252f5e920deb33d5bd52a9f7a7dac2f4abfbde8b924bd0347079decc6f36e089e63cd6bcb3b04793f84cf22f451e3bee73c63e53789fd46f0efaf9e13f51bc13e5477ffb9eefaf455debe12bbc3aff775f346ee6e045dc3b24bb7344a76be42aed2bea5d9b683bb22a2d761ce38ebe8f51d7302abad1c9e757b15eeaa5225d4a8153a80b9474d8d8ae9606f5d21e3eba2f70474362a4e81ad9dcf92a1b9ddee6739309ce6d45f9cd0539b98c32e72ef75ee58cfd9ca7601393a3d3724b6d4e444b15c7e4f338e80cb71a6ee8e2fb789c5520a3895a0a7101f88e1b1505c2bd413842f86705c89ae066361c02692b7f01346fb6a0cdf1a269bd8df8379cf086f103c4ddcd1f5baf36cb7498f76e695acdc7f1d5b856eab6f5ef56dc1facdb301d9b5b86b36a20f66d1a1acd9e01d1b317e9364deee6c71b92d88f18db0755d35f98d06bc8d48d73d0d5add0c235a4e906b1f6b0d5e9f79ab2a10355001f6a757b4d495d45a8814234fad7269cb036d340a01a5d65034a567a692001cd1ea575a32933344fb29687474ad092f6da079e533f9b7167c85a2cf3a7a99dc85db3a3744671bb08cde0df19b1495b34ce92666e75ecc86209985e8632f614c65c0a82cb2a3b595a626b29ef62651245ac9cd2ad92eb6f32478c664634c0c86eebd902e5831efd6563b3b98c70f7998d6ed8b197d2f63038bcc5aecfd8aace8b13f8146252c0ec44cea987e87eb0e6e0061a1566c2e9c51852192b08dee460ef4a2c1855b182581ab034aab603c99cc01fa797f8c0d2fdb1435f8942ebeb8a5d7cbd612f812985ed5432bd5050d79ec0c2f26e975e2097cbbe6a3d7718042ecc52a5d6b3e8ba7b99574413f2e7163d5cb5348b90f2c17167b1ae161bb5bfe770b7a15696e8b50adba78c5b47036b6321356bac11ad5e79b5a8ed6ab4c15c968c9e82d021cf59d5edeb34f2c165e4c82ca5611591c462b1db7bd62fca62c484475861dc0b06645d6011752beac5957a6acaaeef8315d2327ab8ce2c56eab48ad772d55a31b02b2e9a5562df04abfd3dd573d01aacfea755705c4aa81ad154450daa70d1754b1f52a90473d5149c52a114d753f2b70a7858b14e4b18a9b15c853329e2a604ea94b48f9a950fcb5271a66a4828a548435728f02c051afcbca2fe629453a20a88ee8450ed0a2a1786a5422d45282d2f550295d09ff098d3f1cb327cafef4f64bfe9e66e513c0857a76854e4e9f2e29cdb45d38f02027052eb4dd8a2e9b4db1135d3f8a6a189e4d1119299be1cd32b3cd263d63e4c488be982c7e92f8f88a5d8ba24b7ef589698cbd2c6715257389c4ab450a9502f91293a5ba50dcff49e8976936afa926094524a789c491bc3e91d0c4522d3b9a440b42484dcfe90344a11f999ea3d94bd477eb4e8e957e91c5adaa3714d846ae6c28cf45411917522308b5b45dceec8b50bcd15cee8229f80e450a35689aaa9d12817fa235ab4443638a88020bd0f2ef9a1cb30f4360f048656d310bd73521600dd428a54684a8ee9087a1120f43da41b25c082f84d105176a2087bbf40d8fe88144dc501af1b201a8423ffe3247f8e898fe40fe1fac9133f21ed67dd5404faccea1f3dde33e4425a7c18ebcf752b51ece65a3d64d007a59764f3d2321e5e2203c83e167896c8cf04b339ded0d53ba14d876d0ca8ecbd871d7b2163abd0807507628e928fa1d0857a39d7038733a75ce58d551c94a9338ef3207169e7ce1ea5f1c200ec380584c6f959a8de3fdb9baa80a3719ec26dbd6e8da8d899b33f6a362c5786be141cd6d3251abc681353cb566a00f10d310661a43cbe344af32681c564cf44ff19ca1833356fcc6633494cb709e994f42a3260bd664459f0c792ed18d340231681e46253298c3ab8d985604d306d074605bb7cbfba1b97d78402f6f5ea5e5f150bbbe2c9757aff2e6f0885c5d08cb7b74c96d67a12d6be705a55564b3a5001653d292c65d9e5847bb8af86c095cfa842b5cbe45633f18ab5bfd1549e8b2a506e45419aaca7241794c27fa2940c0c51f8934a2de641439573282d88e4fd04f09e8a2713ae57527169544da079c9a2691932165925fbb004b68a4495b2c1929264f24dc9d64928544912dbb120135223b91b646df0208c9667916db262290e06448c16887eb9010d7b4b216399e422ee7c832bd7103f0f12030eb23fc6b687e55b20fa38e91ef86b43d52a9c7967608f04f951db9a243ad1c9c745ee08e630cb1c740643842f846f39e10dbd7bd1b26f7635a4e9069f5ae0d13eca19d1ba232f614c648f188c65f4b18737003034aa85f02530bb314a170b0dc2d5e798594ac20afab1615974d22a70d145362b90a3c0b0141697a276854c4d431389762e81286e7e2440b4046e29b08a7e0310e598620f43d840350807cf7780f2f1101d7b21439295206eaa020d5e34019ca18031a68005f5e100b6b3d015cfa842984ff04eb95d0949326116db24207e1e03c13e506debde0c65f4815f562825d8ba03e7bbc05f5e1007827c8000000 >>> (27*i)) % 134217728

set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
private theorem packedOK : allN 1024 (fun i => decide (cell fastR i = cell fourthR i ∧ fastZ i = twoThirds i)) = true := by
  decide +kernel

theorem unpackClock {s δ v : ℕ} {xx : ℕ → ℕ}
    (h : clockTable 1024 100000000 215000 s δ 170000 v 200 fastR fastZ xx = true) :
    clockTable 1024 100000000 215000 s δ 170000 v 200 fourthR twoThirds xx = true := by
  unfold clockTable at h ⊢
  simp only [Bool.and_eq_true, allN_eq] at h ⊢
  refine ⟨h.1,h.2.1,fun i hi => ?_⟩
  obtain ⟨hr,hz⟩ := of_decide_eq_true (allN_eq.mp packedOK i hi)
  simpa only [hr,hz] using h.2.2 i hi

structure Bin where
  lo : ℕ
  hi : ℕ
  gap : ℕ
  stop : ℕ
  k : ℕ
  fee : ℕ
  widths : ℕ → ℕ
def Bin.check (r : Bin) : Bool :=
  decide (r.lo < r.hi ∧ 215000 < r.stop ∧ r.stop ≤ 5411000 ∧ 5196000 ≤ r.gap) &&
  clockTable 1024 100000000 215000 r.gap (r.stop-215000) 170000 r.hi 200 fastR fastZ r.widths
def Bin.follow (M : ℕ) (r t : Bin) : Bool :=
  r.check && decide (r.hi = t.lo ∧ r.gap ≤ t.gap ∧ r.stop ≤ t.stop ∧
    (r.gap = t.gap ∨ (0 < r.k ∧ r.k ≤ 1024 ∧
      r.k*(t.gap+215100)+1024*r.fee+diff r.widths r.k 1024 ≤ 1024*M)))
def Bin.finish (M : ℕ) (r : Bin) : Bool :=
  r.check && decide (diff r.widths 0 1024 < 1024*M)
def Bin.first (M P : ℕ) (r : Bin) :=
  decide (r.lo = 0 ∧ r.gap+215100+P ≤ M)
inductive Route (M : ℕ) : Bin → List Bin → Prop where
  | last (r : Bin) (h : r.finish M = true) : Route M r []
  | step (r t : Bin) (l : List Bin) (h : r.follow M t = true) (tail : Route M t l) :
      Route M r (t::l)

variable {M P : ℕ} {L : Layers (value M)} {r t : Bin} {l : List Bin}

def Witness (L : Layers (value M)) (r : Bin) : Prop :=
  ClockPressure L (value 215000) (value r.gap) (value (r.stop-215000)) (value 170000) (rat 200 r.hi)

theorem Bin.pay (h : r.check = true) (hw : Witness L r) :
    PayTable L 1024 100000000 r.widths := by
  simp only [Bin.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₀,hstop,hmax,h₁⟩,ht⟩ := h
  have hd : 0 < r.stop-215000 := by omega
  have hg : r.stop-215000 ≤ r.gap := by omega
  exact clockTable.pay fourthRoots twoThirdsValid (by omega) hd hg
    (by decide) (by decide) (by omega) (unpackClock ht) hw le_rfl

def Reserve (L : Layers (value M)) (k f s : ℕ) : Prop :=
  ((k:ℚ)*value (s+215100)+1024*value f)*L.scale ≤
    ∑ i ∈ range L.n, min (k:ℚ) (1024*L.R i)

theorem start (L : Layers (value M)) (h : r.first M P = true) : Reserve L 1024 P r.gap := by
  have h₀ := (of_decide_eq_true (show decide (r.lo = 0 ∧ r.gap+215100+P ≤ M) = true from h)).2
  have le : value (r.gap+215100)+value P ≤ value M := by
    unfold value rat
    rw [←add_div,←Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h₀) (by positivity)
  have he (i : ℕ) (hi : i ∈ range L.n) : min ((1024:ℕ):ℚ) (1024*L.R i) = 1024*L.R i :=
    min_eq_right (by push_cast; linarith only [L.upper i (mem_range.mp hi)])
  unfold Reserve
  rw [sum_congr rfl he,← mul_sum]
  push_cast
  linarith only [L.total,mul_le_mul_of_nonneg_right le L.pos.le]

theorem advance (h : r.follow M t = true) (hw : Witness L r) :
    r.gap=t.gap ∨ (0 < r.k ∧ r.k ≤ 1024 ∧ Reserve L r.k r.fee t.gap) := by
  simp only [Bin.follow,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h.2.2.2.2 with he|⟨hk,hk',ht⟩
  · exact Or.inl he
  refine Or.inr ⟨hk,hk',?_⟩
  have hv := clippedMass (rat_nonneg _ _) (by decide) hk' (Bin.pay h.1 hw)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ L.pos.le) hv
  have hh : (r.k:ℚ)*(t.gap+215100)+1024*r.fee+diff r.widths r.k 1024 ≤ 1024*(M:ℚ) := by
    exact_mod_cast ht
  unfold value rat
  push_cast
  norm_num
  linarith only [hh]

theorem reject (h : r.finish M = true) (hw : Witness L r) : False := by
  simp only [Bin.finish,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (Bin.pay h.1 hw).cap (by decide) h.2

def Ticketed (L : Layers (value M)) (fees : ℕ → ℕ → Prop) (s : ℕ) : Prop :=
  ∃ k f, fees k f ∧ Reserve L k f s

/-- The second cutoff is available from the previous window's pressure,
    before deciding whether the next lower witness exists. -/
theorem Route.select {A : Bin → ℕ → Prop} {fees : ℕ → ℕ → Prop}
    (h : Route M r l)
    (test : ∀ i ∈ r::l, A i i.hi → Witness L i)
    (priced : ∀ i ∈ r::l, 0 < i.k → fees i.k i.fee)
    (init : A r r.lo) (hi : Ticketed L fees r.gap) :
    ∃ i ∈ r::l, ∃ j ∈ r::l, i.check = true ∧ j.check = true ∧
      i.gap ≤ j.gap ∧ i.stop ≤ j.stop ∧ (i = j ∨ i.hi = j.lo) ∧ A i i.lo ∧ Ticketed L fees j.gap ∧ ¬A j i.hi := by
  induction h with
  | last i h =>
    have hc := (Bool.and_eq_true _ _).mp h
    exact ⟨i,by simp,i,by simp,hc.1,hc.1,le_rfl,le_rfl,Or.inl rfl,init,hi,
      fun q => reject h (test i (by simp) q)⟩
  | step i j l h tail ih =>
    have h' := h
    simp only [Bin.follow,Bool.and_eq_true,decide_eq_true_eq] at h'
    by_cases ha : A i i.hi
    · have pay : Ticketed L fees j.gap := by
        rcases advance h (test i (by simp) ha) with he|⟨hk,_,hz⟩
        · rwa [←he]
        exact ⟨_,_,priced i (by simp) hk,hz⟩
      by_cases hb : A j i.hi
      · rw [h'.2.1] at hb
        obtain ⟨a,ha,b,hb',hh⟩ := ih (fun a h => test a (List.mem_cons_of_mem _ h))
          (fun a h => priced a (List.mem_cons_of_mem _ h)) hb pay
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
      have hc : j.check = true := by
        cases tail with
        | last _ hu => exact ((Bool.and_eq_true _ _).mp hu).1
        | step _ _ _ hu _ => exact ((Bool.and_eq_true _ _).mp hu).1
      exact ⟨i,by simp,j,by simp,h'.1,hc,h'.2.2.1,h'.2.2.2.1,Or.inr h'.2.1,init,pay,hb⟩
    exact ⟨i,by simp,i,by simp,h'.1,h'.1,le_rfl,le_rfl,Or.inl rfl,init,hi,ha⟩
end Iris71.Certificate.Corridor

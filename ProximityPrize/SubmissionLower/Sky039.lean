import ProximityPrize.SubmissionLower.Sky036
set_option linter.all false
set_option Elab.async false

section AgMerge_Sky041
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCoarseFit -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Certificate
structure CoarseFit (s r T k : ℚ) : Prop where
  low : 0 ≤ r
  high : r < s
  scale : 0 < T
  pos : 0 ≤ k
  bound : T^2 ≤ k*(s-r)
variable {s r T k w p ρ q x a b : ℚ}
theorem CoarseFit.pre (H : CoarseFit s r T k)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hr : w^4 ≤ ρ) (hp : 0 ≤ p) (hc : (1-p^2)^3 ≤ ρ)
    (h : k*(1-w^2) ≤ s-r) :
    CoarseCheck T s r ρ (min s (r+T*p)) w (1-p^2) := by
  have hsr := H.high
  have ht := H.scale
  have h₁ := sub_pos.mpr H.high
  have hs := H.low.trans_lt H.high
  refine ⟨le_min hsr.le (le_add_of_nonneg_right (by positivity)),hr,hc,hw,hw',
    sub_le_self _ (sq_nonneg _),?_,?_⟩
  · intro hl
    have h' : r+T*p < s := lt_of_not_ge (fun hge =>
      hl.not_ge (le_min le_rfl hge))
    rw [min_eq_right h'.le]
    exact le_of_eq (by ring)
  · rw [max_eq_right (min_le_left _ _), div_self hs.ne']
    have h₂ : 0 ≤ 1-w^2 := by nlinarith only [hw,hw']
    have h₃ := mul_le_mul_of_nonneg_right H.bound h₂
    have h₄ := mul_le_mul_of_nonneg_right h h₁.le
    linarith only [h₃,h₄]
def highRoot (a b q : ℚ) : ℚ :=
  a/2 + (a^2 + 4*b + q^2)/(4*q)
theorem highRoot.ge (_ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a ≤ highRoot a b q := by
  unfold highRoot
  field_simp
  linarith only [sq_nonneg (a-q),hb]
theorem highRoot.upper (hq : 0 < q) :
    a*highRoot a b q + b ≤ highRoot a b q ^ 2 := by
  unfold highRoot
  field_simp
  linarith only [sq_nonneg (a^2 + 4*b - q^2)]
theorem highRoot.above (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) (hs : 0 < s)
    (hl : s^2 ≤ a*s + b) : s ≤ highRoot a b q := by
  by_contra! hh
  have h₁ := highRoot.ge ha hb hq
  have h₂ : 0 < s + highRoot a b q - a := by linarith only [h₁,hs]
  have h₃ := mul_pos (sub_pos.mpr hh) h₂
  linarith only [h₃,highRoot.upper (a := a) (b := b) hq,hl]
def highModel (s r k w q : ℚ) : ℚ :=
  highRoot (r+k*(1-w)) (k*(1-w)*s*w) q
theorem CoarseFit.post (H : CoarseFit s r T k)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hr : w^4 ≤ ρ) (hρ : 0 ≤ ρ) (hq : 0 < q)
    (h : s-r ≤ k*(1-w^2)) :
    CoarseCheck T s r ρ (highModel s r k w q) w 0 := by
  let a := r+k*(1-w)
  let b := k*(1-w)*s*w
  let x := highRoot a b q
  have hs := H.low.trans_lt H.high
  have hk := H.pos
  have hw₀ := sub_nonneg.mpr hw'
  have ha : 0 ≤ a := add_nonneg H.low (mul_nonneg hk hw₀)
  have hb : 0 ≤ b := by unfold b; positivity
  have hlow : s^2 ≤ a*s+b := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_right h hs.le]
  have hxs : s ≤ x := highRoot.above ha hb hq hs hlow
  have hx := hs.trans_le hxs
  have hu : a*x+b ≤ x^2 := highRoot.upper hq
  have hbound : k*((1-w)*(1+s/x*w)) ≤ x-r := by
    unfold a b at hu
    field_simp
    linarith only [hu]
  change CoarseCheck T s r ρ x w 0
  refine ⟨H.high.le.trans hxs,hr,by simpa using hρ,hw,hw',zero_le_one,?_,?_⟩
  · exact fun hlt => False.elim (hlt.not_ge hxs)
  · rw [max_eq_left hxs]
    have h₁ := mul_le_mul_of_nonneg_right H.bound
      (show 0 ≤ (1-w)*(1+s/x*w) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr H.high.le)
    linarith only [h₁,h₂]
end Iris71.Certificate
end

/- IrisQuad -/
section
namespace Iris71.Certificate
variable {n S l r : ℕ} {R P U V : ℕ → ℕ}
def quadCheck (n S : ℕ) (R U V : ℕ → ℕ) : Bool :=
  monoN n U && monoN n V && allN n fun i =>
    decide (cell U i = S-cell R i ∧ cell V i = cell U i ^ 2)
structure Quad (n S : ℕ) (R P U V : ℕ → ℕ) : Prop where
  roots : Roots n S 4 R P
  up : monoN n U = true
  vp : monoN n V = true
  first : ∀ i < n, rat S (cell U i) = 1-rat S (cell R i)
  second : ∀ i < n, rat (S^2) (cell V i) = (1-rat S (cell R i))^2
theorem quadCheck.sound (H : Roots n S 4 R P) (h : quadCheck n S R U V = true) :
    Quad n S R P U V := by
  simp only [quadCheck,Bool.and_eq_true,allN_eq,decide_eq_true_eq] at h
  have hu : ∀ i < n, rat S (cell U i) = 1-rat S (cell R i) := by
    intro i hi
    rw [(h.2 i hi).1,rat_sub (H.root i hi).1]
    have hs : 0 < (S : ℚ) := by exact_mod_cast H.scale
    unfold rat
    rw [div_self hs.ne']
  refine ⟨H,h.1.1,h.1.2,hu,?_⟩
  intro i hi
  rw [(h.2 i hi).2,←hu i hi]
  unfold rat
  rw [Nat.cast_pow,Nat.cast_pow,div_pow]
def quadSum (T₀ s v k q m u w : ℚ) : ℚ :=
  (2*q*((2*T₀+v)*m+k*u) + m*(v^2+q^2)+2*v*k*u+k^2*w+4*k*s*(u-w))/(4*q)
theorem Quad.integral (H : Quad n S R P U V)
    (hlr : l ≤ r) (hr : r ≤ n) (T₀ s v k q : ℚ) (hq : 0 < q) :
    segment l r (fun j => T₀ + highModel s v k (rat S (cell R j)) q) =
      quadSum T₀ s v k q ((r : ℚ)-l) (rat S (diff U l r)) (rat (S^2) (diff V l r)) := by
  let a := T₀ + v/2 + (v^2+q^2)/(4*q)
  let b := k/2 + (2*v*k + 4*k*s)/(4*q)
  let c := (k^2 - 4*k*s)/(4*q)
  calc
    _ = segment l r (fun i => a + b * rat S (cell U i) + c * rat (S^2) (cell V i)) := by
      refine segment_eq hlr fun i _ hi => ?_
      rw [H.first i (hi.trans_le hr),H.second i (hi.trans_le hr)]
      unfold highModel highRoot a b c
      field_simp
      ring
    _ = _ := by
      rw [segment_add,segment_add,segment_const,segment_mul,segment_mul,
        segment_cells S H.up hlr hr,segment_cells (S^2) H.vp hlr hr]
      unfold a b c quadSum
      field_simp
      ring
variable {m T₀ s z v T k q : ℚ} {L : Layers m}
theorem Quad.post_segment (H : Quad n S R P U V) (M : Coarse L T₀ s z T)
    (F : CoarseFit s v T k) (h₀ : 0 ≤ T₀) (hz : z ≤ T₀+v) (hq : 0 < q)
    (hlr : l < r) (hr : r ≤ n)
    (h : s-v ≤ k*(1-rat S (cell R (r-1))^2)) :
    segment l r (L.density n) ≤
      quadSum T₀ s v k q ((r : ℚ)-l) (rat S (diff U l r)) (rat (S^2) (diff V l r)) := by
  rw [← H.integral hlr.le hr _ _ _ _ _ hq]
  apply segment_le hlr.le
  intro i _ hi
  have hin := hi.trans_le hr
  have hw := H.roots.monoR (show i ≤ r-1 by omega) (show r-1 < n by omega)
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ (rat_nonneg _ _) hw 2) _) F.pos)
  have hc := F.post (rat_nonneg _ _) (H.roots.rle hin) (H.roots.root i hin).2
    (strip_nonneg _ _) hq h'
  have hF := F.high
  have hv := F.low
  have Hc := M.width (hv.trans_lt hF) h₀ (le_add_of_nonneg_right hv) hz
    (by linarith only [hF]) (strip_nonneg n i) (by rw [show T₀ + v - T₀ = v by ring]; exact hc :
      CoarseCheck T s (T₀+v-T₀) (strip n i) (highModel s v k (rat S (cell R i)) q)
        (rat S (cell R i)) 0)
  exact L.density_le Hc
theorem Quad.pre_segment (H : Quad n S R P U V) (M : Coarse L T₀ s z T)
    (F : CoarseFit s v T k) (h₀ : 0 ≤ T₀) (hz : z ≤ T₀+v)
    (hlr : l < r) (hr : r ≤ n)
    (h : k*(1-rat S (cell R l)^2) ≤ s-v) :
    segment l r (L.density n) ≤ ((r : ℚ)-l)*(T₀+v) + T*rat S (diff P l r) ∧
    segment l r (L.density n) ≤ ((r : ℚ)-l)*(T₀+s) := by
  have hW : ∀ i, l ≤ i → i < r →
      L.density n i ≤ T₀ + min s (v+T*rat S (cell P i)) := by
    intro i hli hi
    have hin := hi.trans_le hr
    have hw := H.roots.monoR hli hin
    have h' := (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (rat_nonneg _ _) hw 2) 1) F.pos).trans h
    have hc := F.pre (rat_nonneg _ _) (H.roots.rle hin) (H.roots.root i hin).2
      (rat_nonneg _ _) (H.roots.endpoint i hin).2.2 h'
    have hF := F.high
    have hv := F.low
    have Hc := M.width (hv.trans_lt hF) h₀ (le_add_of_nonneg_right hv) hz
      (by linarith only [hF]) (strip_nonneg n i) (by rw [show T₀ + v - T₀ = v by ring]; exact hc :
        CoarseCheck T s (T₀+v-T₀) (strip n i) (min s (v+T*rat S (cell P i)))
          (rat S (cell R i)) (1-rat S (cell P i)^2))
    exact L.density_le Hc
  constructor
  · calc
      _ ≤ segment l r (fun i => (T₀+v) + T*rat S (cell P i)) := by
        apply segment_le hlr.le
        intro i hi hj
        rw [add_assoc]
        exact (hW i hi hj).trans (add_le_add_right (min_le_right _ _) _)
      _ = _ := by
        rw [segment_add,segment_const,segment_mul,segment_cells S H.roots.pp hlr.le hr]
  · rw [← segment_const]
    exact segment_le hlr.le fun i hi hj =>
      (hW i hi hj).trans (add_le_add_right (min_le_left _ _) _)
end Iris71.Certificate
end

/- IrisCheckCoarse -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Certificate
variable {S n T₀ s v T k q l r u w : ℕ} {R P «X» U V : ℕ → ℕ}
def quadNum (S T₀ s v k q m u w : ℕ) : ℕ :=
  2*q*S*((2*T₀+v)*m*S + k*u) + m*(v^2+q^2)*S^2 +
  2*v*k*S*u + k^2*w + 4*k*s*(S*u-w)
def postCost (S T₀ s v k q m u w : ℕ) : ℕ :=
  ceiling (quadNum S T₀ s v k q m u w) (4*q*S^2)
theorem postCost.sound (hS : 0 < S) (hq : 0 < q) (hlr : l ≤ r) :
    quadSum (rat S T₀) (rat S s) (rat S v) (rat S k) (rat S q)
      ((r : ℚ)-l) (rat S u) (rat (S^2) w) ≤
      rat S (postCost S T₀ s v k q (r-l) u w) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hq' : 0 < (q : ℚ) := by exact_mod_cast hq
  have hh := Nat.cast_le (α := ℚ) |>.mpr (show S*u ≤ (S*u-w)+w by omega)
  simp only [Nat.cast_add, Nat.cast_mul] at hh
  have hkw := mul_le_mul_of_nonneg_left hh (show 0 ≤ (k : ℚ)*s by positivity)
  unfold postCost
  apply le_trans _ (rat_ceil (by positivity : 0 < 4*q*S^2))
  unfold quadSum rat quadNum
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hlr,Nat.cast_ofNat]
  field_simp
  linarith only [hkw]
def preOK (S s v k w : ℕ) : Bool :=
  decide (k*S^2+v*S^2 ≤ s*S^2+k*w^2)
def postOK (S s v k w q : ℕ) : Bool :=
  decide (0 < q ∧ s*S^2+k*w^2 ≤ k*S^2+v*S^2)
theorem preOK.sound (hS : 0 < S) (h : preOK S s v k w = true) :
    rat S k * (1-rat S w^2) ≤ rat S s - rat S v := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hh := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h)
  push_cast at hh
  unfold rat
  field_simp
  linarith only [hh]
theorem postOK.sound (hS : 0 < S) (h : postOK S s v k w q = true) :
    0 < q ∧ rat S s - rat S v ≤ rat S k * (1-rat S w^2) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  unfold postOK at h
  obtain ⟨hq,hr⟩ := of_decide_eq_true h
  have hh := Nat.cast_le (α := ℚ) |>.mpr hr
  push_cast at hh
  refine ⟨hq,?_⟩
  unfold rat
  field_simp
  linarith only [hh]
def coarseTest (S s v k : ℕ) (R : ℕ → ℕ) (l r t q : ℕ) : Bool :=
  if t = 0 then true else if t ≤ 2 then preOK S s v k (cell R l)
  else postOK S s v k (cell R (r-1)) q
def coarseCost (S T₀ s v T k : ℕ) (P «X» U V : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  if t = 0 then diff «X» l r
  else if t ≤ 2 then
    if t = 1 then endCost S (T₀+v) T (diff P l r) l r else (r-l)*(T₀+s)
  else postCost S T₀ s v k q (r-l) (diff U l r) (diff V l r)
def coarseCheck (n S M T₀ s v T k p : ℕ) (R P «X» U V : ℕ → ℕ) : Bool :=
  runCheck n M p (coarseTest S s v k R) (coarseCost S T₀ s v T k P «X» U V)
theorem coarseCheck.sound {M p : ℕ} {L : Layers (rat S M)} {z : ℚ}
    (H : Quad n S R P U V) (hX : PayTable L n S «X»)
    (F : CoarseFit (rat S s) (rat S v) (rat S T) (rat S k))
    (hM : Coarse L (rat S T₀) (rat S s) z (rat S T))
    (h : coarseCheck n S M T₀ s v T k p R P «X» U V = true) :
    rat S T₀ + rat S v < z := by
  by_contra! hz
  have hS := H.roots.scale
  apply (L.integrate_density (rat_nonneg _ _) H.roots.count).not_gt
  apply runCheck.sound hS _ h
  intro l r t q hlr hr ht
  unfold coarseTest at ht
  unfold coarseCost
  by_cases ht₀ : t = 0
  · rw [ite_eq_left ht₀]
    exact hX.segment hlr.le hr
  rw [ite_eq_right ht₀] at ht ⊢
  by_cases ht₂ : t ≤ 2
  · rw [ite_eq_left ht₂] at ht ⊢
    obtain ⟨h₁,h₂⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (preOK.sound hS ht)
    by_cases ht₁ : t = 1
    · rw [ite_eq_left ht₁]
      rw [← rat_add] at h₁
      exact h₁.trans (endCost.sound hS hlr.le)
    rw [ite_eq_right ht₁]
    apply h₂.trans_eq
    rw [← rat_add]
    unfold rat
    rw [Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right ht₂] at ht ⊢
  obtain ⟨hq,hs⟩ := postOK.sound hS ht
  exact (H.post_segment hM F (rat_nonneg _ _) hz (rat_pos hS hq) hlr hr hs).trans
    (postCost.sound hS hq hlr.le)
end Iris71.Certificate
end

/- IrisCoarseRows -/
section
namespace Iris71.Certificate
structure CoarseRows extends Rows where
  T : ℕ → ℕ
  k : ℕ → ℕ
  plan : ℕ → ℕ
def coarseRate (C : Rates) (S T₀ s W z T k : ℕ) : Bool :=
  let v := z-T₀
  decide (T₀ ≤ z ∧ v < s ∧ 0 < T ∧ T^2+k*v ≤ k*s ∧ C.second*S^3 ≤ T^2*W*C.d)
variable {n S T₀ s W z T k : ℕ} {C : Rates} {F : Motion}
theorem coarseRate.sound (hS : 0 < S) (HC : C.Valid F)
    (h : coarseRate C S T₀ s W z T k = true) :
    T₀ ≤ z ∧ CoarseFit (rat S s) (rat S (z-T₀)) (rat S T) (rat S k) ∧
    F.E*F.V ≤ rat S T ^ 2 * rat S W := by
  simp only [coarseRate,decide_eq_true_eq] at h
  obtain ⟨hz,hv,hT,hb,hs⟩ := h
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  refine ⟨hz,⟨rat_nonneg _ _,rat_lt hS hv,rat_pos hS hT,rat_nonneg _ _,?_⟩,
    HC.volume.trans ?_⟩
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hb
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hh
    unfold rat
    field_simp
    linarith only [hh]
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hs
    push_cast at hh
    unfold rat
    field_simp
    linarith only [hh]
def CoarseRows.check (J : CoarseRows) (n S M T₀ TE s : ℕ) (C : Rates)
    (R P «X» U V : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    coarseRate C S T₀ s (J.w i) (J.z (i+1)) (J.T i) (J.k i) &&
    coarseCheck n S M T₀ s (J.z (i+1)-T₀) (J.T i) (J.k i) (J.plan i) R P «X» U V
theorem CoarseRows.ready {ι : Type*} {I : Finset ι} {weight t : ι → ℚ}
    {J : CoarseRows} {M TE : ℕ} {L : Layers (rat S M)} {R P «X» U V : ℕ → ℕ}
    (H : CoarseSource L (rat S T₀) (rat S s) (F.E*F.V) I weight t)
    (hX : PayTable L n S «X») (hR : Quad n S R P U V) (hC : C.Valid F)
    (h : J.check n S M T₀ TE s C R P «X» U V = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.roots.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  obtain ⟨hz,hF,hT⟩ := coarseRate.sound hR.roots.scale hC hj.1
  intro K hK hp hm
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have Hc := coarse_of_debit H.gap (fun i hi => H.nonneg i (hK hi)) hp hT'
    (H.layer K hK hp)
  have hb := coarseCheck.sound hR hX hF Hc hj.2
  rw [rat_sub hz,add_sub_cancel] at hb
  exact hb.le
end Iris71.Certificate
end

/- IrisTableQuad -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def cumU : ℕ → ℕ := entry 40 0x4c8055ac804c804fb6004c8043c8004c8031e1504c801a00d04c7ffc25604c7fd84de04c7fae79304c7f7ea6304c7f48d3c04c7f0d00c04c7ecb2c004c7e8354604c7e3578c04c7de198004c7d87b1004c7d27c2904c7cc1cb804c7c55cac04c7be3bf104c7b6ba7604c7aed82704c7a694f304c79df0c604c794eb8f04c78b853a04c781bdb504c77794ed04c76d0acf04c7621f4904c756d24804c74b23b904c73f138904c732a1a504c725cdfa04c718987504c70b010404c6fd079304c6eeac0f04c6dfee6504c6d0ce8204c6c14c5304c6b167c404c6a120c204c690773a04c67f6b1904c66dfc4c04c65c2abe04c649f65d04c6375f1504c62464d304c611078304c5fd471104c5e9236a04c5d49c7b04c5bfb22f04c5aa647304c594b33404c57e9e5d04c56825db04c551499a04c53a098604c522658b04c50a5d9504c4f1f19004c4d9216804c4bfed0904c4a6545f04c48c575604c471f5da04c4572fd604c43c053604c42075e604c40481d204c3e828e504c3cb6b0b04c3ae483004c390c03f04c372d32304c35480c804c335c91a04c316ac0304c2f7296f04c2d7414a04c2b6f37f04c2963ff804c27526a204c253a76704c231c23204c20f76ef04c1ecc58804c1c9ade904c1a62ffc04c1824bac04c15e00e504c1394f9104c114379a04c0eeb8ec04c0c8d37104c0a2871404c07bd3c004c054b95f04c02d37dc04c0054f2104bfdcff1904bfb447ae04bf8b28cb04bf61a25a04bf37b44504bf0d5e7704bee2a0d904beb77b5604be8bedd804be5ff84a04be339a9504be06d4a304bdd9a65e04bdac0fb104bd7e108504bd4fa8c304bd20d85604bcf19f2804bcc1fd2204bc91f22e04bc617e3504bc30a12104bbff5adc04bbcdab4f04bb9b926404bb69100304bb36241704bb02ce8904bacf0f4104ba9ae62a04ba66532c04ba31563104b9fbef2104b9c61de604b98fe26804b9593c9104b9222c4a04b8eab17b04b8b2cc0d04b87a7be904b841c0f804b8089b2304b7cf0a5204b7950e6d04b75aa75e04b71fd50c04b6e4976104b6a8ee4404b66cd99e04b630595704b5f36d5804b5b6158904b57851d204b53a221b04b4fb864c04b4bc7e4d04b47d0a0604b43d295f04b3fcdc4004b3bc229104b37afc3904b339692104b2f7693004b2b4fc4d04b272226004b22edb5104b1eb270704b1a7056a04b162766104b11d79d304b0d80fa804b09237c704b04bf21704b0053e7f04afbe1ce604af768d3304af2e8f4d04aee6231c04ae9d488604ae53ff7104ae0a47c504adc0216804ad758c4104ad2a883704acdf153004ac93331204ac46e1c404abfa212d04abacf13304ab5f51bc04ab1142ae04aac2c3ef04aa73d56604aa2476f904a9d4a88d04a9846a0904a933bb5204a8e29c4f04a8910ce504a83f0cfa04a7ec9c7304a799bb3704a746692a04a6f2a63304a69e723604a649cd1904a5f4b6c204a59f2f1504a54935f804a4f2cb5104a49bef0404a444a0f604a3ece10c04a394af2b04a33c0b3804a2e2f51804a2896cb004a22f71e404a1d5049904a17a24b404a11ed21904a0c30cac04a066d45204a00a28ef049fad0a68049f4f78a1049ef1737e049e92fae3049e340eb4049dd4aed5049d74db29049d149395049cb3d7fd049c52a844049bf1044e049b8eebfe049b2c5f38049ac95de0049a65e7d8049a01fd0504999d9d49049938c8880498d37ea504986dbf830498078b040497a0e10c049739c17e0496d22c3d04966a212b049601a02b049598a92004952f3bec0494c5587104945afe920493f02e32049384e73304931929770492acf4e004924049500491d326a90491658ccd0490f77b9e049088f2fe049019f2ce048faa7af0048f3a8b46048eca23b1048e594413048de7ec4d048d761c40048d03d3ce048c9112d8048c1dd93f048baa26e4048b35fba7048ac1576a048a4c3a0e0489d6a373048960937a0488ea0a0304887306ef0487fb8a1f048783937204870b22ca0486923806048618d30604859ef3ab04852499d40484a9c56104842e76320483b2ac2704833667200482b9a6fc04823c6b9b0481beb4dc048140829e0480c1d4c1048042ab24047fc305a6047f42e426047ec24683047e412c9c047dbf9650047d3d837d047cbaf402047c37e7be047bb45e8f047b305853047aabd4e9047a26d42f0479a1560304791b5a44047894e0cf04780de982047786743b0476fe80d80476760f360475ed1f33047563b0ac0474d9c37f04744f57890473c46ca704733902b60472ad1993047220b11c047193c92d04710661a30470787a5a046fea132f046f5b2bff046ecbc4a6046e3bdd00046dab74ea046d1a8c40046c8922dd046bf7389e046b64cd5f046ad1e0fb046a3e734e0469aa8434046916138804688121250467ebace7046755b6a90466bf3e46046628439a046590c67f0464f8c6cf04646044660463c73f1e04632db6d2046293ab5c0461f91c9704615e0a5d0460c274880460265af2045f89bd74045eec9be9045e4ef62b045db0cc13045d121d7a045c72ea3a045bd3322d045b32f52b045a92330e0459f0ebaf04594f1ee70458accc8e045809f47d045766968d0456c2b29604561e487104557957f60454d3e0fd04542de35e0453875ef20452e05390045238c10f045190a7480450e8061204503edd44044f952cb6044eeaf43e044e4033b4044d94eaef044ce919c6044c3cc00f044b8fdda1044ae27253044a347dfb044986006f0448d6f98504482769140447774ef10446c6aaf20446157ced044563c4b80444b182270443feb51104434b5d4a0442977aa80441e30cff04412e14240440788fed043fc2802d043f0be4b9043e54bd66043d9d0a08043ce4ca73043c2bfe7a043b72a5f2043ab8c0af0439fe4e840439434f44043887c2c30437cba8d404370f014a043651cbf804359408b10434d5b748043416d78f04335769590432976c780431d6e0be043115c5fd0430541c07042f91e2ae042ecf19c3042e0bc118042d47d87f042c835fc8042bbe56c5042af8bd46042a32931c04296bd8180428a48c0b0427dcaec5042714401604264b3fce042581adbd0424b789b30423ecd37f0423218af1042255afd804218942040420bc4143041feead65041f208638041e51cb8b041d827d2c041cb29aea041be22493041b1119f5041a3f7add04196d471a04189a7e780417c720c60416f32dd004161ea564041549874e041473d35b04139d89580412c6a9110411ef325304111724e904103e80a0040f654543040e8b729e040db1087c040cd606a8040bfa6cee040b1e3b19040a4170f30409640e4704088612df0407a77e860406c851060405e88a2804050829b70404272f7c0403459b400402636ccc040180a3ea04009d406203ffb941fd03fed4a88403fdef73bf03fd09a37603fc23377103fb3c2f7703fa548b5103f96c4ac503f8836d9b03f799f39a03f6afdc8903f5c5282e03f4d9d65003f3ede6b503f301592303f2142d5f03f126633003f037fa5b03ef48f2a503ee594bd303ed6905ab03ec781ff003eb869a6803ea9474d603e9a1aeff03e8ae48a703e7ba419103e6c5998003e5d0503803e4da657c03e3e3d90f03e2ecaab303e1f4da2a03e0fc673703e003519c03df09991b03de0f3d7503dd143e6b03dc189bbe03db1c553003da1f6a8103d921db7103d823a7c103d724cf3003d625517e03d5252e6b03d42465b603d322f71e03d220e26203d11e274103d01ac57803cf16bcc603ce120ce903cd0cb59f03cc06b6a503cb000fb803c9f8c09403c8f0c8f703c7e8289d03c6dedf4203c5d4eca203c4ca507903c3bf0a8203c2b31a7903c1a6801803c0993b1a03bf8b4b3903be7cb02f03bd6d69b703bc5d778a03bb4cd96103ba3b8ef503b92997ff03b816f43803b703a35803b5efa51703b4daf92d03b3c59f5103b2af973a03b198e0a003b0817b3803af6966ba03ae50a2db03ad372f5103ac1d0bd103ab02381103a9e6b3c603a8ca7ea403a7ad986003a69000ad03a571b73f03a452bbca03a3330e0103a212ad9703a0f19a3e039fcfd3a8039ead5988039d8a2b8e039c66496d039b41b2d5039a1c67760398f667010397cfb1270396a8459603958023fe0394574c0f03932dbd7603920377e30390d87b03038facc684038e805a13038d53355d038c25580f038af6c1d60389c7725d0388976950038766a65a0386352927038502f1600383cffeb003829c50c1038167e73d038032c1cc037efce017037dc641c7037c8ee684037b56cdf5037a1df7c20378e463910377aa110903766effd00375332f8c0373f69fe20372b9507803717b40f103703c70f2036efce01f036dbc8e1b036c7b7a89036b39a50c0369f70d450368b3b2d603676f956103662ab4870364e50fe803639ea72403625779da03610f87aa035fc6d032035e7d5311035d330fe5035be8064b035a9c35e003594f9e400358023f070356b417d1035565283a0354156fdb0352c4ee4f035173a3300350218e17034eceae9d034d7b045a034c268ee5034ad14dd603497b40c403482467460346ccc0f10345744d5a03441b0c160342c0fcb90341661ed803400a7205033eadf5d3033d50a9d5033bf28d9c033a93a0b9033933e2bc0337d35336033671f1b703350fbdcd0333acb707033248dcf20330e42f1c032f7ead11032e18565e032cb12a8e032b49292c0329e051c3032876a3dc03270c1f010325a0c2ba0324348e8f0322c782070321599ca9031feaddfc031e7b4584031d0ad2c7031b998549031a275c8e0318b45818031740776a0315cbba050314561f6b0312dfa71b0311685096030ff01b5a030e7706e6030cfd12b7030b823e4a030a06891b030889f2a603070c7a6603058e1fd403040ee26a03028ec1a003010dbcef02ff8bd3cd02fe0905b102fc85521002fb00b85f02f97b381202f7f4d09d02f66d817202f4e54a0202f35c29bf02f1d2201802f0472c7d02eebb4e5c02ed2e852302eba0d03f02ea122f1c02e882a12502e6f225c402e560bc6202e3ce646802e23b1d3d02e0a6e64902df11bef102dd7ba69a02dbe49ca802da4ca07e02d8b3b17e02d719cf0902d57ef88002d3e32d4202d2466cad02d0a8b61f02cf0a08f402cd6a648802cbc9c83502ca28335402c885a53d02c6e21d4802c53d9acb02c3981d1b02c1f1a38d02c04a2d7302bea1ba2002bcf848e402bb4dd90f02b9a269f002b7f5fad402b6488b0702b49a19d502b2eaa68802b13a306902af88b6bf02add638d102ac22b5e502aa6e2d3e02a8b89e1f02a70207ca02a54a697f02a391c27d02a1d8120102a01d5748029e61918e029ca4c00c029ae6e1fa029927f690029767fd030295a6f4870293e4dc50029221b38f02905d7974028e982d2d028cd1cde8028b0a5ad0028941d31002877835d00285ad82370283e1b76a028214d48e028046d8c5027e77c330027ca792ee027ad6471c027903ded6027730593702755bb557027385f24c0271af0f2c026fd70b0a026dfde4f7026c239c03026a482f3c02686b9dae02668de6630264af08630262cf02b40260edd45b025f0b7c5a025d27f9b2025b434b6102595d706402577667b502558e304c0253a4c91f0251ba3123024fce6749024de16a81024bf339b8024a03d3d902481337cd024621647b02442e58c702423a139302404493bf023e4dd827023c55dfa6023a5ca91502386233480236667d13023469854602326b4aaf02306bcc19022e6b084d022c68fe10022a65ac24022861114a02265b2c3f022453fbbe02224b7e7d022041b331021e36988b021c2a2d3a021a1c6fe802180d5f3e0215fcf9e00213eb3e700211d82b8c020fc3bfcf020dadf9d0020b96d82302097e59590207647bfe0205493e9c02032c9fb802010e9dd501feef377001fcce6b0401faac370701f88899eb01f663921f01f43d1e0c01f2153c1a01efebeaa901edc1281801eb94f2c001e96748f501e738290801e507914401e2d57ff001e0a1f34f01de6ce99e01dc36611501d9fe57e801d7c4cc4501d589bc5601d34d263e01d10f081d01cecf600b01cc8e2c1c01ca4b6a5e01c80718da01c5c1359201c379be8201c130b1a001bee60cdd01bc99ce2301ba4bf35501b7fc7a5001b5ab60ea01b358a4f301b104443401aeae3c6d01ac568b5a01a9fd2ead01a7a2241101a545692b01a2e6fb9601a086d8e6019e24fea8019bc16a5f01995c19860196f5099001948c37e6019221a1e9018fb544f1018d471e4c018ad72b3e01886569020185f1d4c901837c6bb90181052aed017e8c0f77017c11165e0179943c9c0177157f20017494dace0172124c7e016f8dd0fb016d076503016a7f05480167f4ae6f0165685d0e0162da0dae016049bcca015db766cd015b23081501588c9cef0155f42198015359923e0150bceafd014e1e27e1014b7d44e40148da3dee0146350ed301438db3560140e42725013e3865db013b8a6afd0138da31fa013627b62d013372f2d90130bbe329012e028231012b46caec012888b83a0125c844e30123056b9101204026d3011d78711b011aae44bd0117e19bed01151270c0011240bd28010f6c7af6010c95a3d70109bc31530106e01ccc0104015f7b01011ff27100fe3bce9300fb54ec9b00f86b451400f57ed05900f28f869400ef9d5fba00eca8538b00e9b0598d00e6b5690d00e3b7791900e0b6808100ddb275d000daab4f4d00d7a102f600d493867a00d182cf3b00ce6ed24500cb57844c00c83cd9a800c51ec65000c1fd3dd300bed8335400bbaf998600b88362a300b553806500b21fe40200aee87e2000abad3ece00a86e157d00a52af0f200a1e3bf3d009e986dae009b48e8c70097f51c2c00949cf29600914055c0008ddf2e56008a7963dc00870edc9c00839f7d8700802b2a1b007cb1c4430079332c310075af4036007225dc94006e96db48006b0213d00067675ae60063c6823000601f57e4005c71a65e0058bd33a3005501c0ca00513f094e004d74c2380049a2991f0045c832ea0041e52a49003df90dc8003a035d5e00360387380031f8e385002de2aec00029c001bd00258fc63e002150a5e0001d00ef4700189e69300014260070000f931ed1000ade049b0005f5e1000000000000
def cumV : ℕ → ℕ := entry 65 0x98ee08ce4ee995c04c7704660b01f8e0263b8230cc3bec70131dc115e53774c6098ee088b87fda2304c770429e8630a90263b8200e1a7e448131dc0f2c531ca32098ee0707370fc1904c770329150d0140263b815c9ec6dca0131dc08c73eed130098ee03210a70a7404c7700d31662fa80263b7ffb9d2a3b00131dbfbea9b83b80098edfbb6206e94f04c76fc96292ecb70263b7d94d20f6378131dbe64cc35208a098edefa0fe35f2c04c76f5df3c0e5658263b79de8a7620ec131dbc59ed07b0a4098edddb988aa68104c76ec19ed467240263b748e6b3b0cbc131db978c95f4dde098edc4d4fd34b6b04c76deb085600a38263b6d596db19d18131db59bc83766ca098eda3c5e95aa6504c76cd0bf454baa8263b63f3ddfd0c70131db09cf999d806098ed795c1bc6c2204c76b693c9ab4208263b5811583930c4131daa5615e3ae9a098ed4464a5f140404c769aae354a7b18263b4964c7611e08131da2a07bcc56fc098ed03a9ca1533e04c7678bffd61b7e8263b37a061f59b50131d995530307820098ecb5f2fbcaf4f04c76502c81b55878263b2275a926c82c131d8e4cdcccf216098ec5a04ccf464704c762055ae017ab0263b0995652470d4131d815fcdf42b4a098ebeea0e87739504c75e89bfbca30a0263aecafa34be60c131d7265f381aefe098eb72861150efe04c75a85e6b986b70263acb73b53dd554131d6136dde029e2098eae47006bdcd804c755efa7d56b4c0263aa59029986d5c131d4da9bc4f94e6098ea431784b002204c750bcc2fde6090263a7ab2d0067008131d37955e517004098e98d3240e3f0204c74ae2df900eb90263a4a88b1914824131d1ed02fd168ca098e8c172d8bcd0c04c744578c60de158263a14be1333846c131d033039f4e984098e7de88c683a7e04c73d103ec4013682639d8fe6c557374131ce48b1f388f08098e6e320538888b04c7350252c93bad0263996f46b9239d8131cc2b61ce5edba098e5cde299119e404c72c230ad2632d826394e49ed64bba8131c9d8607627452098e49d756f1ecc004c722678eb9a9e002638fea7fe8eb43c131c74cf4a5cd2fe098e3507b58a192e04c717c4ec472d7502638a7b6d52c4744131c4865e5cf7010098e1e593859247804c70c301609a5db82638491dd2900ab8131c181d702d142a098e05b59c9189d504c6ff9de3dbb18e02637e2837d1d974c131be3c910f5cfe4098deb066855da3904c6f20311fdb43a82637738d7ec2ebc4131bab3b805f33d0098dce34e9a78fe404c6e35440353a9002636fbe09f95cc9c131b6e47074e34c6098daf2a37083bca04c6d385f2c38570826367b20c6d96d44131b2cbd7be1589a098d8dcf2d135de404c6c28c90b4ecd002635f0f0f2a905f0131ae670416491d8098d6a0c6ec8a0bb04c6b05c642e8b95826355cf33aa52248131a9b30449a69d2098d43ca64144d3004c69ce999e4d23782634bec8c8ba0b7c131a4acdfe05d036098d1af1396663db04c6882840bb01e5026341611d77d3f181319f5196bd0635a098cef68dfca50ad04c6720c492d768a02633626dad7e6c40131999e2127980fe098cc11909b1ccce04c65a8984eaecb682632a37a9bcf78a4131938f6fc3ab232098c8fe92c2a423804c64193a6dc7f7f82631d8d5faecd1781318d226b5ccb30a098c5bc07e9d46a404c6271e4255523002631021c23f6d09c1318653f4bd0cdbc098c2485f66e0b3a04c60b1cca6f7bc4826301ee86f233e201317f20e4a08ec4e098bea204a2e295604c5ed829252ba428262f2ed536348c9013177860bb966646098bac75ee08c77204c5ce42cb590d408262e317bbfd9c3001316f8032390163e098b6b6d1359ccdf04c5ad5086529d4f8262d26745184e6f8131670c18209d0ea098b26eba94d430c04c58a9eb1dcf8158262c0d5618172b1c1315e2674c67e0fc098aded75980e22d04c566201a7481b48262ae5b736cd80c013154cbf70bb58de098a93158925536f04c53fc76a03b49782629af2cb3026ef81314af944d9a492a098a438b5568b9f104c51787260fac4802628694a746e22b013140aafb48919e60989f01d9665316304c4ed51b170b9cd0262713a345bc1ea413135ddae7056e8a098998b0d9b96d1404c4c1194a3638c802625adc8d127f7301312a8de937e497609893d29645d649704c492d009b92da302624374b981eda081311eb82d5c648020988dd6b31241eb004c46267e384f22382622afbae7bf9adc1311258f3057654e09887959ee8e6bd604c42fd2a57358e68262116a4e5ec67a4131056ca8dde3060098810d8fefcb0ff04c3fb01f73115778261f6b967e9f5918130f7efb3e0517ea0987a3cb766bc3ec04c3c3e75872af518261dae1b64b13448130e9de6f0c4c4520987321418b6f4e004c38a74220a1df78261bddbe0b0f3318130db352bae688040986bb955c88421e04c34e9984102d2e82619fa07a04406d0130cbf0307cefb680986403162e8d37404c3104885aee0720261802800fe333ac130bc0bba64814240985bfc9fe4a603904c2cf720545b7e802615f6adf5cfc0b0130ab83fb71d0fc609853a40a9d49cb204c28c06b61dca0082613d61699b4c4e01309a551b78f06be0984af768f5cd2be04c245f721f9c73e82611a03ded1a4bb4130887b370864aba09841f4c7ccbbb1d04c1fd33a4da23b60260f54a681145c2013075f26016bfc10098389a2ebb4d4e404c1b1ac70d183520260cf2d1841e999013062b69d4de78f60982ee59fbc22a6b04c163518a14f8750260a7a3ec6e2c6841304ec3ea461e23a09824d5172391a1c04c11212c7dfdcee02607ea6c9e601c601303a1636c8a992e0981a668b72abf5304c0bddfd314dfa98260542d7fb4e136813024a96772c64940980f97ed68cd53104c066a8252a02780260282fc44df83c01300e79548baddde098046727c964cdf04c00c5b09304de7025ffaa53779bab3812ff781cae0043ba097f8d21f52f6ccd04bfaee797d21316025fcb855f4e708b012fdfbe8a7337258097ecd6b28f594a804bf4e3cb9955be2025f9ac7a9b85ec2c12fc72b47299ab0e097e072b9e68a86304beea4924ecc3dd025f68636bf44d3d812fadc3a868e9124097d3a4076dbcb2104be82fb5e6b8f64025f344fe190648fc12f938348b36b76c097c66866c2562a604be1841b4eeb066825efe842bd49027012f7865b579b5696097b8bd9cf2c31bb04bdaa0a4479045d825ec6f7519ac5f4812f5c666eeaf5324097aaa16884cc38204bd3842f339e1c1025e8da03fe3864a412f3f80e7e35cd300979c11811303aef04bcc2d970c41827025e5275c6e034f5412f21b0854381b480978d0b97706089404bc49bb364316e9825e156e9ce302d4812f02f09e94f889c0977d8d55907538504bbccd5843ed49e025dd6815a9f7fce012ee33c7cc377e700976d945e20a696f04bb4c15624ebd7f025d95a47cf2151b812ec28f5a833f50a0975d1e4cac3556c04bac7679e4a71ae025d52ce633de32ec12ea0e463de15d560974c28b562b06c704ba3eb8ca733fd1825d0df54f3fca04c12e7e36b61f21f240973ab1250dd401904b9b1f53eadc978025cc70f65afe64fc12e5a815f9e101ec09728b520e60167204b9210915153b34825c7e12ab7d0ace012e35bf5f01ba29e09716322654e40eb04b88be0291228b3825c32f506a5af21812e0feba3488037a0970325aad7b1a6c04b7f26616f8f4a5825be5ac3d8364b9c12de9010bd5d802c096ef8d1c1671edd04b754863bafbaee825b962df60e2e3b012dc0fa6764f7290096db65df815d76404b6b22bb2b0a340025b446fb5f63a8dc12d97d274c475d6c096c6ad52559f53504b60b415480b712825af066e155a9cf012d6d83e1c523130096b160c95b2250804b55fb1b6dd695f825a9a08ba31a4eec12d42094af7eb96e0969b7d90b1e666e04b4af672a0d016f025a414a60472881412d155d3c039120a0968500ec0fdb9f404b3fa4bb868eada0259e620cf5a3fc9012ce77a2e5db49800966de815e4a812704b340492561260182598880e0c8aa32812cb85a8a38809cc09656303ff503ae204b28148eb368cb48259285f4804a819412c87f8a470d7c4a0963dd69279666b404b1bd3439e9eb5a0258c5b093d6c982c12c564ebfca2640e09624d82c6e13abe04b0f3f3f6beb2be825860692d87824f412c23570c5f9cc980960b322371c352b04b02570ba81fa158257f87d575e7ef6812bef0ba641ea502095f0e183290776804af5192cf25fc9b82578de12d04941d812bb9669670585cc095d5e34d925316204ae7842307fe63082572088a24dd4ec012b8261d19a4b898095ba347a655568804ad9966888ae3e20256b067815043e1012b49f737a538a400959dd1f714c5d8704acb4e72cd1327b02563d716b126909412b10209406679c209580b8a6bccf11d04abcaab21d2896e8255c799d6f0c393412ad4d79cf4e80d209562e561ba9ee8804aada99146f66df82554ed4104c056f812a9815f2c00934a0954454f582a0eac04a9e4975a9b7c458254d3133794aea9c12a59d51ffdfbbec0952504248c16f7204a8e88bf2100af08254544a3f8fc2a2012a1a0e988608d6e09504efa5e3836b704a7e65c7b7145138253d26bee0b894f8129d8bbb943b1d74094e41425422e20104a6ddee3dd704e802534d6ada201064012995d5c80b2a40e094c26e426f2fece04a5cf261fb937670252c5396b77c57341295155f286d11580949ffa913e1324804a4b9e8a6d91202025239c9d879b994c1290b354e04e92840947cb599607759104a39e19f90081168251ab0e281dd11b0128c36cd7a678290094589bd6365fbc704a27b9dd6d1a1b1825118f82d79a09c812879f572814f57209433a9b60d2788004a152579a3366878250837988d0ae8f81282ec7e88a7086a0940ddb9aad4773404a0222a35755428024fea83a606f4100127e1dce8a9c2f2e093e72dd83382873049eeaf830f6a669024f4e07bc374e248127932d07da7a6e2093bf9cb59f9030d049daca3a71d843e824eadf6ca1db66e412742b0be69a229009397246ba4ed9b8049c670e429a241b824e0a41978fe4ecc126f060697a9ab940936dc125548fce1049b1a193fd47ad0024d62d8b43d172701269c34499c01616093436eff67351870499c5a567323fa3824cb7ac76004e2f81264624821f76474093182a07b44e2760498699309956f09024c08acf5e5fc208125ee29186e58d3c092ebee3d2970df5049705c20016a8f6024b55ca113f3f8ec1259439f358a926e092beb78f731595304959a11a949de41024a9ef368496f2e4125384edb0313cc00929081dea3071dc04942660e4ba8d260249e4185a3a4fca0124da5f7723c07de0926148fa82e064b0492aa8e1296f15d82492528072e321ec1247a634f8cb83140923108a2f4f818a049126770f07ac83024862114cfe99c941241851cb0463b18091ffbc870d5af7c048f99f931cbe57602479ac2c5bb78da0123b4222da16d650091cd6044920d74f048e04f146cb7e0f0246cf2ac691172141234dcb99c674f6809199ef687a36f9b048c673b911be7bb8245ff375f18c674c122e5450dcb99a8609165656d32b425f048ac0b3c19a272f02452ad655830fcf41227a85641404dc80912fbdbb8ddea6004891134f9049143824451f527a3bed0c1220d8351c571a66090f8f3a9377589204875899be3ecbac82437481059b887d41219e3565b3a3b62090c10278f633771048596bc014d906c02429266d4b9222601212c9208ab202a809087e55a1f866c30483cb7516ff14418241ab932af6fca7c120b88f7ba3b42fc0904d97684537d3e0481f69db09fa1970240bff24caef73141204223d699d576a0901213aa291c2640480180ddc1237dd823fcf702bb2e8f8811fc94507dbfe5c208fd55511dd8833d047e2f9d001dcb6c823ed9f866678b7c011f4de8d3d386e5808f97567beefd38b047c3d21d4ae7945823ddf76436b5662c11ed004d2d78aed408f5812af06907a6047a407262cd6a1e823cdfd4af8fe111011e4f8e70291140808f17845b4aa9ff404783963feaeb2d9823bdafe3ed35d78811dcc7aea2e3b43c08ed5a619fb9f555047627cb428949f8823ad0dd275661f3411d46bf506caa0c808e92726cef6135404740b7c0d6fde858239c15b3f33c759c11cbe50812c82e1c08e4de3bd431330e0471e44977dd9a3e8238ac61fad8880b011c33232af167fb608e07f45bf5a671a046fb205d77b3d8b023791da6bd5a5d5411ba52bc90b2f5e208dc09e802e3a2b1046d7482b1424364023671ad3a6b790dc11b145ea33668d4e08d77dc472c99243046b2b90ba0346c902354bc2a64e7264811a80afcba1d7a2208d2da7b390c4b2d0468d6ffd1b4cb0e82342002844d09030119ea131f0f99ed008ce1faac7a195280466769ef92ed3920232ee54392c0ab8c119507c4172dc8fe08c94cefd0aaa47f04640a3c4f424a3f8231b69eb71549a18118b3de9dbbc1c0408c461e537dfcbf2046191a50cb69264823078c87ca54e614118142d644552c1808bf5e2403834e3b045f0ca57859d12b822f34b79012d3598117715b88f25db0408ba41435cd06982045c7b08e71948af022dea517bdb92474116cb5bc182f9dba08b50ad86e71019c0459dc99b0da6611822c997b4bf3b39fc1162220834dc8cbc08afba766685bc1e045731212bd9357e822b42198a5094e30115759c0383b824608aa4fae68d3fd2304547867a47393110229e4103c87e7104114c5c0331bfd5ba08a4ca0f702427190451b23454c0a73402287f42dc19d9cdc114127ebe26af91c089f2926547bb82a044ede4d61dd70008227139457f5f0d401135bc909a0d14a008996c7dab9fa52f044bfc77cd410c8f8225a0e70c8f8f4f8112a19031899268a0893939dc0a5ba4504490c7771a9835e0224271cc119f9b6c111e3c5069bd3164088d9e0c7f43e75104460e0ef7843f888222a616a2e67818011122580b5a69ca008878b4d5e83f16c044300ffccaeacc402211db541421015c1105d3973d0bc0ac08815ae15ebdd26d043fe50a1d3ba12e821f8dd8893510c6410f945921ea20820087b0c46e4b8a75f043cb9ecc856359f021df65fbf482cf1410ec7a6a1fa4f44208749ef9aa405f6004397f65561844a8021c57297c485bfb010df7112aac54dd8086e1272ae65deac0436352fe9355035821ab013a4d6a436c10d228797d84c06e086766282062537e0432db073fca17bf021900fb6877b533410c49f8695eaaad20860998d3cb60a58042f70a497a5ab8b821749bd378f3ca1c10b6d51c0127898c0859ac1248d2a855042bf5bfb3ca711882158a34c239752a010a8c815a8735a5e08529d2471bb0e4e04286a0ec27c1c850213c23cebe257c18109a774917620d9a084b6c2db1b003bc0424cd465be234d60211f1afcbdd1878c108be18555e4444408441894b243ec3904211f196709b93a82101866a13e289c4107d0592ac003b80083ca1bcbe18cc77041d5f391aa9a037020e3639cd1711928106de2325df9929208350705914db76504198d54e3fdeb20820c4b00cdfd84220105e761e8d764348082d47cb51fdf52b0415a91a5bfe9a01020a569233c76ac08104ec009d6f782fc082563665eea386d0411b23539a518fe020858c39cbee7a8c103ebe9f40bd05e4081d592b3b7503b9040da84f3f83fdbc82065169a8deab3d4102e7081bd92d8180815286a5beab3cc04098b10248eea2182044057f31b328fc101dd44c12cba34c080cd0701b4deb4204055a1d8ee47a7f020225610908aac94100ce89084020d02080450847fb5ed810401151af4692634020000565f60199600ffbabd87c6c239007fba7eb22de712703fcbba9905add5f01fdd10849d40f0740fea1ca44715d54807f2d5e2fc8edaa403f84d684865efb001fb9745efb90bdf00fd8396ab962203007e9d9a640390db703f3c9f399d3129981f952dd40514488c0fc60098d4e90dc407e0b26a2da77a8103ef30e581ac31ac01f7039ae84341f7c0fb37091666eed4c07d75f5ee03625a603ea81d56737aa0e81f4a94a46018a4b00fa087acae3512a607cddfaf1c87491203e5bc57fb025d3081f243b55ac2d3d440f8d4437f994891007c43280261e403703e0dfff2dc3f2bb01efd2a4c2c896fc80f79a4753f7cf79c07ba56f17a939a9503dbec59fe53e10281ed55df9e8af4f140f65a69a87cecc6807b04c1ca4087d7003d6e0f46f0ce34601eacd2b8bbe31a300f5148d19997fa2607a61114ea2ea7c203d1bd5757dfa25f01e8384c8fd1db8140f3c89376dda6e82079ba4e72ab6120803cc81085579c23c01e597050f6f9063c0f2765dbc44ea79c07910699902dcdbd03c72b899dfdbea201e2e915b3d4130ec0f11dcc05975e6760786352b32db687703c1bc59d939b6e981e02e3d5ee3f03a80efbebd8a08375b4077b2f93ee8353a103bc32f4066eb6f001dd663915c108b400ee59108e23d714e076ff4c3fb198ae303b68ecf44f2a2dd01da90c3eab12b7e40ececa25bfbd122a076483a3a6f43fd103b0cf5ebafbdb2081d7ad96ed0b765400eb794f388a8671e0758db1301307b5603aaf4115d0ae8ae81d4bc690d908d5640e9fef2562bef292074cf9e9625a1f9803a4fc51bbf32a3a01d1bcef0460339c00e87d65c8c932a580740def52875cd48039ee785dd661acf81ceaedb3de30e63c0e6f4827a7cbbb7c073488fb3562fc3d0398b50efc6d5eb201cb91ddbbb6a06cc0e564201c55472340727f6b68f9ba6da0392644955cfcb6d01c865a3f72201b680e3cc1517e296ad2071b26d7e34e8d40038bf48be9d2b01801c529d8c285e717c0e22c367ee9fa74c070e1804fef702a2038565283bcf252f01c1de242b9355ce80e08457fcce97cf20700c8d8528dba79037eb56a0bd2fc0001be822b55290d0000ded44bc2e663ef806f337e05f537a130377e497117ca8c181bb15905291b3b480dd1be275ee9481c06e5639f1eba54150370f1eeab1b2a0a81b797f20175819d00db5aeb1a5ffd70606d74a8950fb3b820369dca9842e16a101b408ebdbd87de840d99132fe2d8333006c8eb05e74eb1f70362a3f94d80347301b06815d1e04abf40d7be85a392bd5da06ba436d3331dd49035b47084c6bc08481acb50411f3e0ce00d5e2aca55c795ee06ab52081d452a670353c4f8f538721181a8ef46d28bfb64c0d3fd6f9c8b5b606069c150f50bed373034c1ce58793b49981a5166a24bfce0c80d20e9407e977422068c8aaa5ab2b3e803444ddf918aa67781a129f5af6804b180d015dd27d269b6a067cb0eea5274dd1033c56ef6fb371a0819d296c7082842e00ce130be1895be50066c85de6fcfdd8403343713c23a97858199144c740da38280cc05de975bc0712065c07679e1464f9032bed40dc8520aa8194ea0e8e1d5c6d00c9ee110543e86e0064b33628d1d928c03237860209d22040190aa2604c75cc200c7cb5c167c12ff0063a0790bd010e6f031ad74f56044d37018c540039a122e140c59d75b73b228420628819b52acd5c8031208dfe4a47e220187e7044532b04d00c36410a2f2663d606169f118e288e1203090bd60ff6204101836292948a5e1e40c11edc3182c3ad206045d671ae152d902ffdee8124e0cb8017ec6046f5d342b00becd84192b4399605f1b9f219e606aa02f680bd2c443c35017a10ab82a3345c40bc6fb033317201005deb1e94612c1f802ecefec980b3f34017541d155ac0049c0ba050431e10298c05cb4261886a3b7502e32afc683304c6017058b6b26967f0c0b78d1f568fb7d4405b7684ba13d9c6202d9306040daee10816b549304a08eb740b5079c1d936437805a320717c0318b802cefe7801f7265401663493a555621a00b2740fe262b4ed0058e6773318bafe402c4938e3d62a1ad8160f7db113da90dc0afd20a7640e4ce6057939c3b3bb6c5a02b9edd683552bdb015b9d800d9ae3d940ad2115b310781c8056393a54293443302af0b6b9096fe650156248cb6d5cbf840aa60b4fbffd41a2054d71256a3b9a2d02a3ea4d36f3b0ba01508bfd694d0a1d00a79064b205502e00536ce1865d0049f0298885e0e86d657014ad2bf9b06bb1280a4af9997c87cecc051fa6143cdf6b5d028ce360e4ee1d8e8144f7b07e8eb53100a1bdc022aa680000507f46b18fc41f00280f8f5d9fa269f813ef99b900d8b0fc09eba3bb844f135e04efb424f1a96f4b0274c69717b9e56d0138d738de9254f5809ba465ceff1ff8c04d6dff8747fd582026849952e117e4101328f2b2d5cf5de40987b8cf40952e7204bd7242d9ce44a0025b7f12db31e057812c1ffdc59b4e7b80953ef3adea1abdc04a364fec5418ade024e64004fe5c76a8125882205fffaa54091edcf3853e41e20488b1b9b3e269600240f515c1aa5ede011ec5ec8eb5b7cec08e87460bf266856046d5187e60f862202332ecd184d88df0117d79200c88939408b0a6e322b413b804513cf667e2687b02250d5aba8adf8b8110bb233dccd9a4c087764b4f4c2211404346bfae16e6e6102168ca52722ad6881096e8907ebd0744083c9cc5e908a3220416d5e09e8298f80207a83b0a768a9a0101ef7ee09d7368c08003c9043635ebe03f871324ad0325b01f85b47b2e13f0d80fa3b8cf86e82e5c07c22fe64dd0c52e03d9339f98da3cae01e8a0853e56293700f25001002fa02a8078260b6504ad5d203b911ddc12396d901d8722c2dbb1bd400ea29e58cbe6101c0740b6c261e7ff460397ff81d07d8b1f01c7c9df8fb3d56f80e1c5f7a882106b806fd1748900c822a0375eed260ee4f7c01b6a094bf706eec00d9209a1c159b4dc06b764983824aa660352d08f8022153301a4ee75c3784a5180d035c5c1626e98c066f7d8d131ed804032e93ac569a44f90192aabc1f853fb400c700f5dd7a88d6006253ce921be03ae030924f74665c573017fcb822af404a100bd7d0f58b6740c805d87881918743e402e26ea961c494e9016c45872f5034f400b3a440c776220900589002dc417f5b602ba57d4935673d701580be1492dd2c700a96fd895ace282805369c60567c278c0290c3a2e8b5082501430f95c05dd256009ed80d29abb6acc04e10c44d1d219a402659051b3580461012d3f0be0a74f440093d3b067db4ea9004880327030f6f80023895c821223fdc01168547f05cbedc008857c406113b6e0042b24c4057cabfe0209a391c5af206f00fec8cea37d7d17807c56dcb3bb663ac03c9ffdf2109a1a401d87dddfa5a1e4e00e5e9f9dfb837df006fc033ec5129df8036405ee6c56e33401a4d8d35737d03600cbc056ac8964d300627e2ab2b70de0802f87d91bcf245d2016e50d6cbed26f800b01637a43d5174005473bc20815b41002866ae4f0d0d12601345cbaff56219a0092a09775c2d62c804577afd5204cd60020c61a368168ee800f632207d33b9d00072ee48d945255380354a3f9b736ac3801881dc7d8293a0a00b283f196a0d40400503daeda2298c000237935ade65283c00f555761f8267fc0066aed2b0e4a3fe0028e1bfcc57e19e800ee6a3f5692ff6400470de4df8200000000000000000000
theorem commonQuad : Quad 1024 100000000 fourthR fourthP cumU cumV :=
  quadCheck.sound fourthRoots (by decide +kernel)
end Iris71.Certificate.Data
end
end AgMerge_Sky041

-- Sky039
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisTable1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def table1080_0 : Table :=
  ⟨80,
    entry 23 0xa7e2e14afd1e8f995d18d1da0b5e93ca32a6fb50ccc47797249d298092496fd47fbd18d934f165dfa232aa43332b84020303664606cc840ced87f395cf9aa11e9c2dbc063175a810e68779c37dab73d8b6c16c4d364e19f0a033a70f64e9cac50aed808492ede685b587eb1e8555a3f62ae1de542b84a38e653d8b7a67f454a9a38906bc917464a1b69f4108ec7d4930f10119cedf93777a06a2698cf85019577c304aa65bcca4ae08015be692b7cd05265c4a4cb8148ed626b95a48aa0c87c2d0fc6301d280c36ee846ddd00d61dd185f662bf6284e5b00899370ece1a18d3902815d03d090,
    entry 23 0xaa0b414fc5c295fa3d1f32ba31a3b416bd2794654df6a19988ef2e493a53012492dfa8ff7a31b269e2cbbf44655486665708040606cc8c0d990819db0fe72b9f35423d385b780c62eb5021cd0ef386fb56e7b16d82d89a6c9c33e140674e1ec9d3958a15db010925dbcd0b6b0fd63d0aab47ec55c3bca85709471cca7b16f4cfe8a95347120d7922e8c9436d3e8211d8fa9261e202339dbf26eef40d44d319f0a032aef860954cb799495c1002b7cd256f9a0a4cb8949970291dac4d72b49154190f85a1f8c603a50186ddd08dbba01ac3ba30becc57ec509cb6011326e1d9c3431a720502ba,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 30 0x9ec748e12624cd6326cc74079df53d3d4ba88ca58bd0b⟩
def table1080_1 : Table :=
  ⟨80,
    entry 23 0xa7e2e14afd1e8f995d18d1da0b5e93ca32a6fb50ccc47797249d298092496fd47fbd18d934f165dfa232aa43332b84020303664606cc840ced87f395cf9aa11e9c2dbc063175a810e68779c37dab73d8b6c16c4d364e19f0a033a70f64e9cac50aed808492ede685b587eb1e8555a3f62ae1de542b84a38e653d8b7a67f454a9a38906bc917464a1b69f4108ec7d4930f10119cedf93777a06a2698cf85019577c304aa65bcca4ae08015be692b7cd05265c4a4cb8148ed626b95a48aa0c87c2d0fc6301d280c36ee846ddd00d61dd185f662bf6284e5b00899370ece1a18d3902815d03d090,
    entry 23 0xaa0b414fc5c295fa3d1f32ba31a3b416bd2794654df6a19988ef2e493a53012492dfa8ff7a31b269e2cbbf44655486665708040606cc8c0d990819db0fe72b9f35423d385b780c62eb5021cd0ef386fb56e7b16d82d89a6c9c33e140674e1ec9d3958a15db010925dbcd0b6b0fd63d0aab47ec55c3bca85709471cca7b16f4cfe8a95347120d7922e8c9436d3e8211d8fa9261e202339dbf26eef40d44d319f0a032aef860954cb799495c1002b7cd256f9a0a4cb8949970291dac4d72b49154190f85a1f8c603a50186ddd08dbba01ac3ba30becc57ec509cb6011326e1d9c3431a720502ba,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 30 0x9ec748e12624cd6326cc74079df53d3d4ba88ca58bd0b⟩
def table1080_2 : Table :=
  ⟨80,
    entry 23 0xa7e2e14afd1e8f995d18d1da0b5e93ca32a6fb50ccc47797249d298092496fd47fbd18d934f165dfa232aa43332b84020303664606cc840ced87f395cf9aa11e9c2dbc063175a810e68779c37dab73d8b6c16c4d364e19f0a033a70f64e9cac50aed808492ede685b587eb1e8555a3f62ae1de542b84a38e653d8b7a67f454a9a38906bc917464a1b69f4108ec7d4930f10119cedf93777a06a2698cf85019577c304aa65bcca4ae08015be692b7cd05265c4a4cb8148ed626b95a48aa0c87c2d0fc6301d280c36ee846ddd00d61dd185f662bf6284e5b00899370ece1a18d3902815d03d090,
    entry 23 0xaa0b414fc5c295fa3d1f32ba31a3b416bd2794654df6a19988ef2e493a53012492dfa8ff7a31b269e2cbbf44655486665708040606cc8c0d990819db0fe72b9f35423d385b780c62eb5021cd0ef386fb56e7b16d82d89a6c9c33e140674e1ec9d3958a15db010925dbcd0b6b0fd63d0aab47ec55c3bca85709471cca7b16f4cfe8a95347120d7922e8c9436d3e8211d8fa9261e202339dbf26eef40d44d319f0a032aef860954cb799495c1002b7cd256f9a0a4cb8949970291dac4d72b49154190f85a1f8c603a50186ddd08dbba01ac3ba30becc57ec509cb6011326e1d9c3431a720502ba,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 30 0x9ec748e12624cd6326cc74079df53d3d4ba88ca58bd0b⟩
end Iris71.Certificate.Data
end

/- IrisPay1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def X1080_0 := unbounded 1024 100000000
theorem X1080_0pay {L : Layers (rat 100000000 14194000)} : PayTable L 1024 100000000 X1080_0 :=
  PayTable.free (by decide) (by decide) (rat_one (by decide) (by decide)) L
def X1080_1 : ℕ → ℕ := entry 35 0x62289c9e3c44e0d0678894611a3111761fc62208f098c43c10963886d74f9710c48dcde215a8b2bc425490cb883e1c9531062917c62090707ec40b4dc1d8808cb1b30ff55d32e1fb1252ac3eecf12787ceafd530f7f019361ec04cebc3d03499787908492f0f00ce2ee1dc04978c3afc3f3d874ec91b70e7bae93e1cb2cebdc38dafba98709dbb3b0df052e7e1b9926c2c36a1eabf86c2054bb0d5f44c561a7455a7c3452f9258677804db0cc8f32e619452eb0c31efb985862a7cc170c2db9eb6180c6179c2f797c3b85db22f730b8de65ee16ca82b3c2cf15f4585899556f0ae9bad161580122cc2a58593d8535f1a4b0a4170ca6142d50fac27ae0c7784e000baf0994244a612cfd8b6c24ed698f8487378cf08e12b2fe11671ea7c221670bb842ba93370828b29de0ff37ae2c1f29cdf383cd6aab7076ae39360e753d87c1c281dd7836c8f19f06a7e385e0cecafe1c1911efdf8309280d305dfd4d660b5a154cc15e7c80d82a345b1f0512d73be09bdabfac12aa2061823af6fdb04410811e0817ad8cc0f596a0381d049d43036a82a1606684f9dc0bf60e4981634b25b028f6058e04afc42ec08806f8780f40709301afb901602ee3a0bc04f8e9d5808288d2300cba2e660123dd19c015fd3a5800edb256ffe332ff5ff50d6a8bfdb433057f98b25cafef57366dfd7271e3bf9f2d60f7f1ff4a12fe02d4545fb8aedbebf61f44257ea4f17aefd0bacc7df99a5d45bf239a2a57e27ad7e6fc1005bddf7a0d219bee4214257da82ce96fb0fe787df59e5c8cbea38b8ab7d2673a96fa0b59dadf3930bbbbe61daddf7ca285616f90263d9df17eedabbe1f10f417c1c6570ef7f50c235ef620f58bddb2f64f7b9416f86f6e358d9ded3c7ccabd9637aa57b099cdd2f5cd4facdeb0e412cbd502b2277a7cf9ce2f4b2f5dfde8d766cfbd090b11b79ee3047af3945052de697f745bcc0d8a41795d42962f27163875e44ffb62bc7794ee778ca32d86f14a33a5de1ff7b4dbc2d40f0d78350304af01ec4865dfa67e90bbe1dd973779db4e86eeef19b1ddd450c17bb956bbab77044a2daedbb36695dadb2a3fbb47ec2297668c459aec831da5dd868ded8baf95f84775cb24cfeeb46d21fdd5ee2f37baa9c6873752b6cd62ea065652dd36b2032ba5921c1f74899d932e8c1ac7ddd0dfb62bba0771bd573e5b811ee778d6a85ce4bf514b9b4b6f43733fbd40ae62bd6a2dcbafe076b960f1d457297adf52e4daae0bdc90b7b75b90c22bf771ed8aec2e3855e50dc65ec8d5b8b64a0ab714154caee22be8af5c3a9caf7b85f67fff70930c1f2e0ce4e3adc0ec83f0b8077cde96fe2b161edf6c8fd7dbe26f572b7ae88da96f3044f6ade06ae455bb5920e7b7548c1e96e7bc72dadc9caa17db8830764b6f986cad6dc538426db2e83bf5b5a4a9b7b69d78f6d6d0c985eed9bc3b845b2be085fb64062aff6c51e79a2d845d18d5afcf2396b5e243fb76b9525f9ed6cb45dddacd7fb54b5831cd636ad653742d54c9857da9d88f4bb522ed3456a156fecad3c9c8bc5a6d0deefb4c1b502b69527b39ad242d6aeda3c0e976b45f7425b688d751fad0b7c1b1da0a8add7b3fc2a7ab67c65d55ecf28892bd9d882acfb397d7d7366fd3383acd952c63d9a5f5edeb3327c0976631f741ecbfdaa85d972e484fb2cc16d956564a81d6ca6202a3d93f4e537b264a807b64954593ec8c233b2590b33373b1fc2f4e563c3cf162c71e3c8cd8d6930acb192ac60f62f04407ac5761bf458a16da59b1281eecb621aa3c0ac3c9d091d86bc2dbcb0bc869856142ed8a6c21958f25835927e7b04fe304b606920a42c064b38e57fedc5bbafe233cc15f8d3c3f6beabdec2d7c7a03e9af73788375eaf3f836bceed8d7d78fddef3af03b0b975dcf2989ebb2d9ffbd7579532cae92dbf6f5cecf961eb9683247571ec5cbaae20f9bf75c08ae106b79e8dbdd6e56f797adae0990d5b22468d6b5d0b049d6ab91f8fad3a0ae2f5a39c1c62b3fe97c0d6712d040acc4fd285594f1e9d2b22841e1d6364051dac4edfcdf58625be96b04dac5655facb970abd7b23bd577378786ae6ed4b355bece858ab5f73d455682730c2ac8bb877558248cc6aae623f47558f4a5c2aaa4550c55453a184aa6bc1f435499fd15ea8b8a7c7d507a2134a9f04d25f53a289daea6c8ade854c980647a973c4d7552a8ef446a4d4649a548ad4b0ba8f62850151ad2bdeea2dbc8f1d44b9e9a0a87776d3550af3e2e6a0ded7f1d40bddc00a7f7af9ef4faf24abe9edd8e8753cb91bfba776d1eb94eacddc5e9cd7e989d38aba335a6f4dcec74da867e0e9acde5bdd34956b2fa671cfd074ca1c157a98bf7fd2530766d3aa5eda9c094b98e879a96acb46252c4ea283a56869e0d4a8ddb8c294957ff35281e040ba4e20f503498098cb29279def7523e48aaba45a9928948711e6729059cdcad1fa22f12a3d2067e7475f6a8728e3548b651b56e9c7a34856619464b7b4728c0c4bed51702b325a2bd87dbb45354eb9289ded38d512a5835fa23199f23441ce2e4a87acdba0d0e3f527ea1a48ba4d430235c6a8576601c509d0185fa1165bedd41e54550e833b5cded0557ccb9a08709c2b40c60f6be80fbcdb2d00d667139ff6941313fa491f427eb7ae4c4fc4bdecd9f64f9c993e80cabc27c6efa4b4f7b82b1a9ed239caf3d5ab78aa7a21ad37cf31b43009e3e52f733c32561d277cfc2864ee751d5d9da9442813b07a423e75793592ce9c5b0dc9d130c31b39da9f44e731e01a34e50cf4009c7ba9e3538ab451b670be21e94e04add219be31c06537799337a6e59917e4db7f62659b49615df3645871ce6bf04b63cd6aa79c39aae78a7d350f1e43a69824a854d1cc19089a12609bd33d65618a670f89b54cce435cc997517eb9329b2bfc2649803af4c7f2c57a98d69d431315d9d436621bb316cc2f7bd4d9836ef481301da736a5f9a92774bdf3125097960c9a52edb471225d149c424b8e4b95896f3f3d312d967a0565a89cad0cb3cca70d9650a38572c4f3d33657fa1861caeaacfde95ac1a3df2b058db1e55657f1aca97f280a95065682d29b9688a252cbf9074a449a39a945f56d33286acab6e502d8016c9f0a366093b719a7f2719b126a4d8a0e1f499c0d3f9930d9d73125c618ba24ae19cdac946d6fcd9262e09f9246ffe43a483425e7c8f0ffd0a91b6e191723175e87a4581a2c6c89a86ea391099ea5721bc363ba42ca0cdc48436b752905b1630d205e82076400d5d7047ebac9988fab4681d1efe3e82a3d4b8daac793497b68efa2dded1d9b6836e3a849696c73a413b38e47ca8691c35fb9de37b87120c6e092f578d941ab031acdf521234e7161246863dc278cdf1c8a51963511a632107e18c62b40b6d8c28ce3c317f60bd422f34a1bec5cf9ae2c8b712de3f1686218622c53796cc5734b5248ab83997715138e57e296cfd68c516510d289fdef645139e4e606268125d844b8ab16c89424d4ef12265da3e238feab9c45a586e088855152d10abb814a209943e943fb580d387c6f96250f2e5992e1d9d291dc39ba8e9e8707436610dae3deb61a9b91e7c33b49f5186462d3db0c2b60d7e179475b042da3a1a98583b4be70aa5bdfe61487cbb8c2787841584bfd7b3b091d50efe11758b1ac216034b483fa93de70792152a20e5daac4c1b2da14c8333e6f4f06040613a0b40217b414efb753826bcea3504731eff6081ce5d840ea663e681a2488a502df5b29604f3ee484085193c680d7523f10148b5b5a01c53108c01f13358800ae94b6ffaf29b25fe90a4293fb852ea37f3d0b2d6fe12b2159fb563d89bf50d714e7e6db5568fc7349bc5f815f2d8bee89e69e7d9ce52c6fad0eb6adf4cfb990be7fa796d7cca98072f92b91cb5f18386f93e15f14307bf6cb31cf783376d1ee3150243dab7a0f17b217bea6f5d7d6c51ead909ecbd40409487a4aa7606f4296a2b9e77aa8f63cd44366079724ab58f277ebdc9e41621a93c67810ed789862fc8f0c355f5de0ab6832bbf9f812c77bced394ef0ba2779dd3a7082bb8ba6edb76dfe65faed50cb421d9c32e4abb1c8c14076014b544eb92ca159d64594fabaaca5f17752118eaae9d198919d2c197c0ba3bf2e9c743f4be5ce80d3032dcf372984b9ca7157c735be0f6ee6458a539cba63ce9b9581f8d87276d4bdce47aa0295c80ec447b8e4fbd3a719023c6ce2ac6ac45c470b1acb8710469a70a7ca8c2e0dae30e5c0cbf6d7b7fc3784c6fbdc5736df0601c91bd208538b786935096ed210ce6dd2dbf8d9b96e4dec371015ede6de4a8d9adb5214ca1b5b541b93698bd72f6cf589bbed972f9c11b1f5510f362087eac6c04af85ad7906687dae2e6c0035a77354b6b12162fad5aa53045aa608240b52d7da466a1db99b2d3c0b6ec9a68b832434b2a4c11692795904d1d389c41a2af5d97b436e6851682fa5bd2cfe2c2da19ecc001f33ba40bda6735e5b56cdee5947d9ae158d1333cb12a1663a50f0ccbf643eed96ef555532be357ba653ce2ca6c9fa7977192f5e2dcb23ecb54e643d967fec7faf04b98ef4ee1eb1be7048c633c672f4c5f79e9998aec6356313d21da962394fd70c3f07a4c986dc2e3830badd7cb61344b532c1e5790c182c439f23037a0909602d545e2bfd6903b57ea471262fb36865d5f24658dcbdc3b4f2d7a7cbddf2f2e323915e197951cbbacdbfed764d098eaea7fb33b5d0c89f2cb991f9dc572153d06ae20c06aa5bfd9190ab77302b696dd54072ad987eddf5aec8a204b54fea60d698cfb4cad0f3377659d96d69cb328a4549653c5458ac84db09a58c435070b0fd23ad960e3319f2bf9724f757acda60caecd5b2455c81785d2b6cf5ea1569356accac993d09d58170cffaadf626085577a2eb4aa60bb43153a3d3192a50b41df5459b7e46a823c74394f27ad56a9c0e770a53398e25ea5e2520894aa27d74a92ff888652171dff6a39c4c11946142431a89de374d50f25f7f8a151a5599417c8140280aa423b4fcb4a70a9f024d5313cdb733da776365f94ea1d655a9cae32de53830d79f26e095cdb4d75fa6569a5544421337c8aa32649bdebb4c47ad86e97f76f2252ebe673e25b1aa0d94b16e64ca9594a079129f6470a2518555b449e39aefa932cc489925240231a47dbace448adc14ae90bfc6d9520476f5b23e1d52ec47754ed4e8e4d922111b60638e23449f104463a3899c8bd61041d166eb21d22a612cee44fc7334889592a37111722c87a2062a8b543bbf2c8286d6c807d0c6aa25da164e02794278aaf76844ed0b790757e11ca0c22d42041328edc481c12a3210239b40ca01e0b3133fe990fe47f2db93b0fd0fe4189f7872fec3e9da34887c9461564f7da37a29ed15d61d3d4eb6fe079f504b20f29872541e28c2b8c3bfcbcad4774f840cced4a54e91d7e9b0273aa7a422274a3be98ce7ef9cf59cd2ddd72394f5c56a71f191db4e28804a59c25825f637f3d361e6f38d98bcdd1342729b767f4b83694f66506c796f6a8d79108d51ac5cac8d3532b175869b32b160d20105eb1a135a76333ccef86266e5e1d9ccc62e310995f2357032639a4b4641166764c6b6446d98a919c4230f69a1c8613588e24c0fac87617f1315bb2f85d5d2c5e521603cbb30075517375ced92e1132a065b66d75ecb5559243967b8e65c2c9893e38587392b60af6af2c895bdb6b332b1bdaf30557809a18a96fa9d714fdc5aae299ae6e1c5273f90f8a3632ecc943ba9e6328159438a4f6718b4c9d44ee419377509b2268bbca464c511a5ec971448a092b0a56df24fd3693c4931a92a090d0908211e7923982369d4c484608689088a7908b3111bfecdc21d165b8a42d4f345c840ce1cd104dd09e92033b30d63f96d9d587d8b37550f7cea62f1e9080ae63c4da0f2876f30c228ea92b9b61ce78bd5438f8bf58c704345ed0dd26ffb71b3889c9e35979b284697aa7a70cf88ea971983264ac3229867ec6297ca420c1b5947617c7017b42eadbb0bc5b9913340b3a9aae11603ad2a82b235433c547ca7d60a56153831438a923027894714c4d405c15896d8069712655e0ee23de5760845e19a1508808598110891623a2021073cc3e5d3e99878ebb01b0ea2f23841c4f7ef9836af62d406979c33f0cb1d8b481867668b42ed3050a859a7d9f20ab4592161465a424826c1715804967695b08a8789c41045e28741e712010038a35d30068b4859e0c018e15415d331b802739bd5a0457e0576078d269580ccc354d014e78c370203b54e002ccdd10c030c84b9800000000
theorem X1080_1valid : pressureTable 1024 100000000 250000 7508600 205000 2610 200 fourthR twoThirds X1080_1 = true :=
  PressureRows.sound (by decide) rfl (by decide +kernel)
theorem X1080_1pay {L : Layers (rat 100000000 14194000)} {Q : ℚ} (H : Pressure L (rat 100000000 250000) (rat 100000000 7508600) (rat 100000000 205000) Q)
    (hq : rat 200 2610 ≤ Q) : PayTable L 1024 100000000 X1080_1 :=
  pressureTable.pay fourthRoots twoThirdsValid (by decide) (by decide) (by decide) (by decide) X1080_1valid H hq
def X1080_2 : ℕ → ℕ := entry 35 0x41a51611483476a303068826e420d01519c419e212c98337ea3370666a991e0cba2250c194c549d83245ec4f063e10dc60c6629364189f35cf830e1fb8906106e1c60c08b929c17e0368c82f5c1e3505dec141a0ba39041c1712691182db9cb2305a9a716e0b37c9a641637cfd882bfeae2105718b6ca0ac62c1741551daae82a2d723d0536bdcc20a4f4c3241461a00782848227904f97bbfa09d39e1141367fb5c826505e7d04b9f68fa09537f5bc12659ee98244779fd047856c1e08cf3d814115b1ed88222e90c30434be58e084719c9c1048f89782006940f03ef4a5b207bb4c21c0f2f97fc81dd053f703a813e66072c051240e0f5ae181b8c8617035f30f4e06996f3140ce893d98193bca9f0314b4f560603b03ac0bbb8c31816deb00902c8b1392056ae9e040a88858081475b611027b354da04cf3a70c094fbade812014ff7022c4f40a0430bd5bc081161dc80f81e65b01dc0bd8e038f8b99406cdab4b80cf7d8b7018a76c2e02ebbc00c0584c3e080a637e8f01379ab4e0245638e40436d4b9807c5287b00e3818e6019c959dc02e3f3068051c922f008e0b80600f0d12bc018aa6a88026677050036d85c600418c7ec002a62ad7ffa27e0cffddeba2dff8ed8debfec3491a7fcd0ea42ff834d931fed8c68a3fd5579f27f9f1fab6ff2705f11fe1f64cfbfbe1135e7f705eae0fec91c111fd62c222bfa6631df7f40cf2f8fe6996e11fca2ec2f3f8e4f0707f107483afe087cf25fbdfefeb3f75d68a47edf51d24fda5d47f9fb19d9a33f5cfb2c57ead6a1acfd41a374dfa50b50a3f43be5f17e7ac0380fcdbef75df9848d453f2a2182d7e4756e24fc74bde2df8b56cf43f1025e7a7e1330b1efc0c13dd5f7e35e3cbef5ccce87dde5021cfba1f64d5f70e6ad33edb176ab7da8b791afb3669e4df6369c01bec006e247d7269476fac973235f55bfaaebea49c4f07d3b6770efa5b16595f47e8f653e88d8bf87d03b425cf9eb57ab1f39e62583e6cbd3797ccb51688f97a3b139f2bb7b69be504ab0f7c924127cf907c4669f1d5e22ebe33821c17c58853fef893f753df0ed9df53e16646067c1e1f7b6f81ed7681f0026bc53df8df6737be2d74ecf7a7c8eb1ef139916bddaee6137ba6c7eeaf72f4f9b1ee21f187bdbca2d757b6a03b6af6b56cf99ed2d780f3d9dfd2727b2c8b5f0f63a22715ec362f773d7efda877aee5f94af5bd71569eb3c1a5dbd5fa4adb7aaf80f9af53f5ae8dea3f3b383d3ff28457a6ff026af4bfe0541e93f94543d1fe774d7a2fadaa0f43f02b05e83d27d83cff83c2d79eeba090f3bcc303de737f7c8bcdec7add79ad15c02f3392242de63006053cbdb370b796ac1436f2b42151de525544ebc9c474297927bcfeef22dc104de417e4453c7a8356778e40956cf1a602209e307b76abc5867dbb789fa6a7cf11ce55a1e1f4cf223c35f4fdb785a9546ef0926b589e0df2cb2bc132ae497814d582ef00694b5ddfc6d149bbf009b5177ce67a36ef7961fe1deabbdf83bcc9190a77874be9aeeead3b05dd8df3b6bba8c2957773f8290cee5aea401dc6d7365bb849cded76f70bcd8edc9a6139db4a3dcc3b602085076ade7cf4ed370786dda24539c3b3b4d9d5766416beeeca30ee8dd8fbb56dbb16243a4761998c04ec0dbc7e1d7d063c53af0a46bb75ce6df1ceb7710819d6a25f133acace3f07582966ceeadf0b231d571a7b13aa4a1bec753612454ea45ac87dd43e3de5ba7e1ef3174e8e18a4e9aaf4cb5d30821e33a5745e1c749b0445ee90ee4005d1cf53c8ba30168df744c7a7d8e8717a2e1d093d3a1ba0890f8b73fd44322e7d2b7551cf55a16939e0b520c73ad61600e7329b6b1ce14bd07b9b883028735cd1feae691265d5ccd12652b98ffa984730b9601ee5ee58111cb8add1039671bda172b9ad58ae54a30621ca41e0f4393de6be1726717ee2e4a4af24dc8f631a2b9145b3837213d5a92e3fdd424dc7a7ceaf38ea793a571bfe66c8e3559f259c656b79bb8c040b43716b4a16ae2ac0fe21c502ebdbb895b193d71160082ae201260e9c3ac6ad2b86acbc5270c009876e154e1569c25333d4b83f8f323706964f80e0a7415edc0f746273813fbc31701212a3cdff845c3dbf98a0feb7e8115e06fba12564df47ee1b1be374382b7bbcfe776f6163d74de9639f1dbcd32ccb378f3741f6f0806eb4dde328cfdbb6c5be2b762474e46eadfb528dd2eba331ba02cfc23734ffeb26e5340c9cdc78ed93db8968755b70760f5a6df7d70a4dbc1c2629b727817c36d96a4936d9bbdca0db0938099b5b5bd05b6ab1bbf56d3ef4bb2da4f4deb5b44138b4367c752fe6ce17b8c8d99403641b2c9f33bb64d7670e6c8351e94d8d757c7db14feb41361e1f5686c247778cd8194a63dafd31f5c35ee6fb366bc4ebdf8d759da7f9ae538e17b5be675846b64aebe0d6990759dacd135ee358e061436b03bfb1cd5d6d02c5ab4c154f355d4bb496aa21e548d51334285a9c42a9a352c3804e6a3fca3c4d44e3278da839742134facacf269dcc2fc6d387ca421a6abf029b4c903db5697908240d2bffaa11a51b9ce9b496e2eff6914993f0d1f6c2abda388788ab46467d1a68af75d60d12c21719a1f28126b4319243568499d6dcd06015fa5a059b4cab3fe6206267e30f880cf929f4799ebe117633cad6d99677bcba28cec3bc5359d1f9519b396f07b46713d137ecdf36c10d9b7e3d97b362aea7166ab1fbeecd21ad6c199da08c4b32e111716641b6aaacc4e7f4919832f465b2f91783865d7956b0cb79e08659688fe3432c3c1a32656cbb6c6caa3cffa594dc23d8328e0f2a665012816ec9cc4c73d932c62ed3257ffcc56494dacf8c8f354ba99179b8fe32219339d6427d2f74c818e78f58fc4238931eac922463ba0febcc73d03aad8e0b9ffbb1b3a132b634b91066c65fa7be58c502bb4317c1b16a62dc559d2c580d273d8a91c403b14436779626c5d020c4a0826d588d06629310bf2fd061fba6830c3beb6451870c0f5630d3504c9618a316a8c2db6c8d98544bcab309a4e09e6117fcfeac1f6a3d11837a6b39b060ebd6960a50881cc1105a92981ad180230272952360315331ec0288f4bd7fdcbff4afed061a55fbcdc492bf3f406f17e095ff1afb281ca65f47a2fd6be546c65d7c32f4c82f779bfbc5ed1a6802bd68119117a597b35af3c5445a5e5ae5feebc7a2e49d787cefe72f00aa3d15de360a2abb8ac0df5769d4f77aec49d74e5d6b158fcba99c799174ba96712e882d7dc5cf203e6cb9a740b4972d4c14a2e4b59e5f5c782ac2cb8b32a66d70ebcc682e0e223985bfd893acb7bd82dad6effb41d2dd0860235b821e612b6c6483356d1074a82d9284c735b05e9430b5cd7887d6b1e0a34ad541e0d75a88e8e92b4d311e7d692870dc2d15515765a0b1c570b3d712575672fa4a22cd61e24d598c828aeb2d977d056533a1752c9683f30590d1a7e4b1da40439633463312c56823cc588ce3254b0d9699656131e59bac16187a1580bdb6e8afd6f1a355f2c2464abd546205578a02438aed2d63ad5d231b272b940aa2057075687cadcd1520d5b16c5652b52656ef5683d7196acc5ac0ed59071e8c2b1055f3d55ff82d08abbc98b2156f421f0aacddb9aa557a587f8aab1d8ac154ddcad02a8af5ca454f456f2aa9a56992d52c4144f2a47a3e67546d7cefca89748ee950a6f9792a03e54fe53e5c936aa787743b94e86753fa9bfb963f535d3a80aa675e8e954c62827b297b1f7ce52d3cf804a562a459d4a3b1be9293616f17524986e16a44da3e0d48103c2928f09f14c51be5f48ca336e4c4945e1ddc1a8aab736d513257544a21e643d143affb1ba8645ea3b50a56d9a4a1041f73d417a8e81281d94a3d5017a0aa09fe81382d3f41921fa7d6587bc4f88ef0a49eca3d7453d050004278ea96c64ef9573b29daa9a4413ac4d21d274686b244e68d7b389c8926dc138810236a6fdef8604dd76ee2c9b65e016d363989fda6b4e31c24d451b2f69a40c2bcd33ee62fa266b60a484cb1daf749919cb851319f8690a621674aa4c1dac8f097f0f71512f4cee03a5d6f63594b888e42496c641fed2cf6926da58c0c8784af27e5349599a8c212a9c6cc3a540a95de4a5b7afa4946b27ca1283e75d324f4cbd1049c382654933abb6e525dca64024a872f42492a92b8492085ff0d2376f684245b9dd514890aa0c290d4117e5210d5eed240e4b7c547f5c66f28f9dcc2d91e9fd79e23c07aeca4759e5e3e8e658bfe11c2e588a23722b23146bd066168d2b4cd7d19b8d97523235b168461f25d288bef0a8a9173f51f222d409b7d45804215c8ab0c0cc514c1b95fa28435f1144e058fc089706b38d124006e92233dea63443f6849c882e055210fba3183a1e302b40439d6db5086e98a7cd0d302feaa191a0f0242fa66e5885a2f60190aa1f8a1213fb8291425651748845a430b1080f81eca0ed4725a41b12aebc830f6ca510578c1d4a09a4ca4b410af0c4e81c26dba902ddae1fa046c75d24063a069a80734116d003e3c529ff2b5fd43fbb373227f21e1610fd9a61aa1f9e172a83f11b264c7dce491d0faf2131b9f48e98143e670f35c7c7872aa0f84545529ef32b9473dbb4ac5e7b20583f8f593ecaa1e9cdbed03d0e6222479c5f3edcf2ddfd2e1e45f909f3c605243678693f9b0f0236a959dee815f33bb1180bc770a3500ced64283d9d967355c3b00b047a75a8cdacceaa029299d3dcd4b13a4f17ac0744502fc8e7d75ffc9ce48d905399c4ad4e72dece1b8e509bef41c8ab26a238e846454717628028e23737e71c303a100383306652700b09744df5fbc401bd522abb377c878106e9d6afb0dc833cf59b796a58636c4c5c806d2d44e64d9a1aa889b1d0f226360bbd4ac6bba8f474d6baf4fb9ac00f05e355169f986a4541ee4d3cf0bce1a6267eec3495c7a3a68cd54688d0ddddf79a0417b7533d8d1f4a6752bdfb4cde759dd99a51c27c331a8473665d575a08caeb6d4d194572f4b325ada7f664557203cc7ea057598e519bf03199cf4fe62d2a97e0c4e30edc18840e11c30d75df00614d120f4c1d6755518224d61f3013813e05fc4a15c4bec423f997bfd50c72f4e33e765e394ca74bbac051b975ca25542e87706745cab08cc0b88e023d96f8b265d2dbf3102c5b19ca394b56a04039694024b62cf56fc58598584e80b23ff223962e8ef542c2a267f057ee2c584af0fb35e15c8553342b5d4ebe05653b385cabd92d66156151b312a8ee1ccc54b60ce18a89c44d614f980ff029bed8acc53152a488a558dd1a1490df7a928ed2c1165170fcf8ca20ed85b1427696062819d45a64fc9758689ebe176a13bd1abf72744c98ee4e1e83d149b6679a69351ef779266e035604c7016f509807dce312e5e3361259578efc4abe1d3c894a21d471278f171f24bb212de49088410c9135152e120b1567823def26a0474f37e648dc09d02119c4a13c2300e27d24592242b88a448b14112c8a2f12220e6b3a43d1332f086c0b36b90bbd0274213ef3c22420c4e0a48334e797904a16192205afdb7440435c8287fa0f66f0fd755c8c1f74f7ec63e7644eb47c04abd50f63889961e8cd4f4a3ca4ec010785fd06b8eeea783c1da2868903acf34c2474b229420e78ab0b51cb5fd72038f50040070fb77738e018b31d1bc7296e037162d6906d3b77ba0d893f68f1ad5f9134353298cb86971e1ec8d0fbe81e19e259ae4334a1c4f8659e686f8c94fe9a418ec3719a315c8ee3861c0b7850c18f505717f37b8f22f69c41985dd874810b9b9632116f80f7062d718bb5c59e53cdc0b1cd58ae15f9d90562b73b123455e6a50e0a9ca550814f8bc2d2296ffacfc51dc37378a1af66c513f499fe027662960c4dc571780997b838d12ed505182555f6bf849a1c3e80912d83c911e2b9314233f14e2445708e09888c41d4610d4aa22421212c4d041311b9b0803ddc690fc2f33ca1efbda2183ce2a073077991b5b0ead5dfe61ccead9c03884332106ed3f6850d93abbee1a9924bd83414c5bc865ec3d070c7593962185aa7c282f931c0d85cdf5b5c0b52bf74e161282cb02afdbdb1853aa3cfb0a2ac7f9813bfdcb002652e1e004a491f9908fd2e3be1161a934421905098840b74e1907c9521940ef6931d41cb330fb036eeaf83068e6209e0c7cd705c17b7b34c82ce6fee8054b3dd3809f1fe32412986c56822943ffb03fe3a92e07524b6200d4ce758817e322b202a48e380049734cf807c58ad280cad928501383a79e01b0ec50801d512f2800000000
theorem X1080_2valid : pressureTable 1024 100000000 250000 7508600 205000 4350 200 fourthR twoThirds X1080_2 = true :=
  PressureRows.sound (by decide) rfl (by decide +kernel)
theorem X1080_2pay {L : Layers (rat 100000000 14194000)} {Q : ℚ} (H : Pressure L (rat 100000000 250000) (rat 100000000 7508600) (rat 100000000 205000) Q)
    (hq : rat 200 4350 ≤ Q) : PayTable L 1024 100000000 X1080_2 :=
  pressureTable.pay fourthRoots twoThirdsValid (by decide) (by decide) (by decide) (by decide) X1080_2valid H hq
def X1080_3 : ℕ → ℕ := entry 34 0x3524fc614d48ed668f5222b307d481c57e751e91d53d47249c2751a77349d4610c4c7515f8512d44e62fc351125d9ad43a8380b50c0ae2ad4259330f506af6aad40fadce35011988bd3f8e8ee34fb4e0f4d3e155ed74f550ecad3c9031d74ef25678d3affc8a34e8ce47ad3964c8274e24df23d37bfbf474dba67ddd36112b5b4d4d9c18d34597b474cde9601d3299120b4c6d6d09d30d048a74bfa3657d2eff6fa74b85051cd2d26d04f4b0dead9d2b46ad9b4a94f79bd295f45234a1a3a29d2770cfab499dc028d257b81c7491f9644d237f8c4f489fc844d217d1cc7481e6128d1f745db7479b6b39d1d6576f74716f01fd1b508df74690f8edd1935c5f346098e31d1715402b4580b7ffd14ef1c0744f67dfbd12c37747446ae762d10926e1f43ddfb14d0e5c1b63434fbf9cd0c20989342c03b31d09dffdfb422f73c3d079a62cf419d6efdd054fdd33410a3248d0300825b4075c2d5d00ac668f3fe0259acfe539d433f495f5acfbf639233eb174a8cf9944c173e1869e8cf72de75f3d7e4355cf4c31b8f3ce30500cf253f8a33c46b2d5cefe08dff3ba9509bced68ea773b0ae1f7ceaed1c673a6b6a70ce86d31a739caed6dce5e9379b39296e39ce3613b333886f003ce0d548ff37e375e0cde456d1b373f02cecdbb1b34f369999b1cd91a270335f33d59cd67ed34b354bf080cd3dfc2df34a3b5cbcd13d003333fa8fcccce969567335071c3ccbeb9fa332a5081bcc93b4abb31f847f3cc685a0ef314a33d5cc3caac43309ace39cc10a76772fea1988cbe4509172f38181ecbb7a6d732e84cc48cb8aaaca72dd03845cb5d5cf8f2d1a5e48cb2fbdee32c634076cb01ce31b2baae0eacad38e48f2af141b2caa4feb5b2a3664cfca761ff73297a4c3bca46f28a728bcf9e3ca1776e9727fe6faac9e7ad8b7273eaf69c9b796e5f267dbaf1c987336bb25bb9407c956838cf24f83c69c92587b832433b5cdc8f44059b236e01dfc8c2addb722a72244c890d0a5b21df1897c85ea91e72115e66ec82c37a9f204b8d55c7f97caa71f800ed3c7c67880b1eb36c66c7932b8bb1de5a788c75f9628b1d16c1a9c72bb8b2f1c46bc34c6f7938471b75988ec6c326f5b1aa35815c68e735db19cffc23c6597911b18fb860ac6243865f1825f717c5eeb1acb174f5091c5b8e5373167793bbc582d3557159ec1d2c54c7c56314c4dc0ec515e086b13e9e3a1c4df0032b130dd9bac4a7dba571230bf81c4707328b1152961cc438c704b10735ea9c400d78130f931a46c3c8a4e470eb1ca08c3902f73b0dcf6f04c357777330cec0a48c31e7d2670c079ce0c2e540cf70b2227d1c2abc2af70a3bac20c2720306b09542acbc2380214b086ba4cfc1fdc018307821b24c1c33d4e706978ebec18879f4305ab7a08c14d3186f04bdcc16c111a301303cf05f1c0d5ce7a302df27f4c099b408701ee3279c05d53c1f00fc25d6c020adbc30009025ebfe3c20aeff14c861bfa690c2afe1f782fbf6919f66fd291212bf2b5db8afc319652beed5c1aefb390536beaf152eefa3f5f02be708904ef944a3f7be31b7ad2f848d453bdf2a136ef74bf054bdb345b12f64df833bd73a52a2f54eec29bd33bfaf6f44ecc6abcf3954def34d992abcb32612af24b529cbc727209af147f8edbc31793def0438c4abbf03bbaaef3e0cddbbaeb98a2ee377acfbb6cf2b62ed2fd647bb2ae7486ec271f6abae89749aeb1d5659baa602c22ea127b36ba6329b9ae9068e1dba200c37ae7f98f2db9dcaa436e6eb7e81b99903e2ee5dc5c2fb955191c2e4cc2850b910e9f4ae3bae2f8b8cc76716e2a88c3bb887be972e195242ab842c269ee080aad4b7fd81ecedf6b2046b7b7fd23ede54848eb77234116dd3cd7b5b72c26b7edc2419c4b6e5d5196db0a4ac2b69f3f372d9ef6ab4b6586512ad8d3799eb61146ac2d7b67780b5c9e403ad698645bb5823d19ad579402fb53a51ed2d4590af6b4f2227d2d337c4adb4a9aec82d2156d4db460f6ccad0f204ceb417fa882cfcd8b27b3ceb9f86cea8004db385351a6cd816433b33b6bea6cc59b6cab2f15e652cb30f804b2a70c866ca0727d0b25c7649ac8dc4619b2119ba9ac7b052cbb1c67ca16c6834dd1b17b192b6c5553715b12f7141ac4260e7cb0e384dd6c2f5d3edb09753f86c1c4874cb04ade8aec092287baffe248debf5eb75cafb125f9abe2a33d0af63e2c5abcf49db4af165ae96bbbdf4e5aec88e5c2ba863940ae7a7d146b94d6a9eae2c2708eb81388daaddd8c2f6b6d893c8ad8eac7dab59c8b41ad3f87e92b45f6f18acf01e666b3213f20aca06fea2b1e1fb2bac507c68eb0a1a30aac0043d6aaf60368cabafc626aae1db57eab5f034c6acda1facab0dfb3a6ab9574e1aabcade36aa4fb4e7aa6b1b39ea908df86aa19432f6a7c0f484a9c725b56a677f3a7a974c2bcea52ddcb2a9221a372a3e2af69a8cf2c146a2966b8ca87bf844ea14910dca8287eb829ffa9f16a7d4bf5da9eab15f8a780ba24e9d5a753ea72c6efc69c08bca2a6d7ddd269ab5ebdda68306956996202a7a62de932a980d00b5a5d88597a96b6e5bca582dbb1a955fb172a52ceb6da94076387a4d6b4b7292adfbaba480377ae91537990a42973a468ff7dce3a3d2691ee8e9b254fa37b17d528d3d5280a3237fb228bde6421a2cba0a028a7e59daa2737a88e891d3351a21b0d56287baf02ca1c258f0e86579010a1695d42284f3129fa1101a326838d777ba0b68faa28226be44a05cbd90e80bee699a002a3ce67f55f0179fa84249a7debda599f4d98e927c80a4fa9ef2a793a7b144f939e976e2ee79a6d9ba9e3beca0e783843079de022cea76c88b0e9d84109d67557b1629d27b5f1a73e5b5949ccb12afa727297359c6e26bae70fe55d29c10f1f726f88f0fa9bb37447a6e1268399b55ad8f26c9abb189af79dafa6b21e9209a99448ba69a7f1d99a3aa2046682cd4c799dbb5fb266b09170997c8050e65332755991d00e5a63b495f798bd3799e6234dcd6985d244d260b3fb7197fcc6dee5f31f143979c1f2de5daebdc7973b2d18a5c2a607796d9f07d25aa4d8c9967869392591e26349616972a25796482d95b47a2ca560d3e259552121d65483078f94ef5ed8652f7a3d8948c6038e516b126f9429161aa4fdd52c193c5805864e4e643793619ecc24cbe463992fd714fe4b2cf82f9298f7bd6499a797e923431eda4806c98991cf1fb924671e7b29169c0f8244dbd35991041582643448bdb909e1d2ee41ac10959037d7d52401260e28fd1454ae3e777c1a8f6a6566a3cdb61958f0337fd63b3e10a68e9bbce46399f88a18e33f3f0237ffc8d78dcbdcf46365ed0978d6377c4e34bc9f2f8cfac434e331933e98c91c216e31748e108c28713ce2fceaceb8bbed17862e278fbe8b54e29aa2c7f35ce8aeaa47462ad59e5c8a8016d5a292ac8a68a15398d6277eb3ea89aa0c6b625d15f64893e8f3da2422ca4b88d2c1d262272f3d78866a3f7220c1db3d87fa357861f0f7faf878d762321d5be05d872065c261ba6fc7586b30421e19f0d3248645510c61839639285d74c4b61680ace68568f5a8a14c6ae4584fa4ced2130b66d2848b51e12114ed5ad841c044c60f90f9f483ac63f660dd1d2c2833c70a4e0c115f2f82cc2a1e60a4f9e53825b9027e088c8f4081eaa285e06c83107817960fc6050282b78107cb4ee033b835d8095e13fe017332028023a2919ffa98dac7fb10f055fdde95607f3e265b9fc12481f7ecae8549fa44a4e77e5754af5f875aab37de36b2a5f6a5587d7d6f2b839f4d3ad3b7cfa95785f300a7df7c85a8c4df12c475a7c1065249ef568a987b9aca529ed7f70847b24d808deba6f8047aae8e00de9cd1ffd7a37ebf35e7f1e74f79c0f1979e6154cd779499ea51e4374f7078d1f2d19e257edf07859edd29e077272c77e18f5c5de94f9f37768d722ddcb1651376efc4d8ddacc67547676582fdd8e5ff7c75fc90d91d6fe2c4e75826e849d514ec887507f0e1dd32a3ee6748d179edd13e221e7411e2691cf5094e4739650ecdcd6195e7731a62d55cb7123d3729e17cd5c97f3d5072216f7e1c78be10171a4698fdc5970d86712705aa5c3a0c17b70a94373dc1a8fb76702b22911bfafba0a6faca2a6dbdb4fbc76f2dc3581bbb8bf366eae84469b9bb02dd6e2ee5139b7bbc53d6daee55e9b5bb04d46d2e84c65b3b8c0186cadc2e7db1b4f57c6c2c9f5f5afafa36f6bab19c7dada8c85a6b2931bb1aba062a16aa6e6d15a99670a36a2438a1da78af0bb69a126c29a57de13d691db0c79a36f40776899d6445a15f0cb4681596ca59f4d44386790f1ea19d39e541670be73259b24ee07668676305990e5cbd66009e70596f62f91657a5f7c994dc64a964f3b8de592c0fa26646caa1c990a3ee2163e532bd18e853eae635d524418c64e9db62d50833d8a42edad624c540d1881f482461c3354f185f9f73a6139ab76d83d2f8de60afb5ffd81aa4afc6025546417f7feb775f9a861b17d53d82a5f0f4a9a97b260ee75e83a156978f68d7c5df789c1576c551ac5d6b034a5749259335cde0d5fd725da1c45c50a76d9702729095bc2d0dcd6deeeca65b34891556bb4ea325aa5cf7c169791f3f5a16a3741673b89535987045dd64fc25eb58f6f197562baf27b58666a7c56077ec6c57d56e6615e33111f5743fcab15bec5de956b2149f959a3d014561fb5949575964e0558cded8d550d198254f98fb8552beeb245465c77b9506ed6e253d1856894e1cd9cf533cc8c254bc8f0f052a790c8d4973193f5211dcb89471b4fa8517babcb144c1910950e4fd3654265da35504dd02d5400827ef4fb623ded3da876ed4f1df77693b46c3d64e854a1cd38e30b434dec1af5d367d49bd4d526921534157bbc4cb833bbd31ab9daa4c1d79ddd2f3fabe04b823a9b12cd1a2a44ae6750352a617e2d4a4a2821d27ef3a9e49ad52fd1257ad40a490ff49792304466e48720bedd208b8db547d397f891e10a5b7473497aad1b938a34469509f1d191436d845f4edb651692a73a455441dad140ed6da44b3053cd1188c120441136b2d0f00615b436ed50d90c75b2c242cbdf18109e8b0724228539610759556f41843144d04c79c9e40df76da5023380cb403a23060ff9cfca33f94346f4fd040ab43eeda9b58fa68a56e3e4681710f7cac71f3d9eba310f52a69f53cf6527ccf28787fb3c4d48d24efe21b163ba39ba64ed3a1d073af949644ea8f87673a4e506d4e7e253a639a2af188e5327b0d38f663b28e27ff6b738496c7c4dfcabf92379bc7abcdd12ce5c36ed736a4da581ba3363e6dd50d79a9fc2358eb4fc0d4da52dd34de46e14d2172ce1342d21794cf512582337b42a94cc88343732c8a8470c9bc5036321550184c6ed7075316137d18c41b8ba330ac5d158c14698262ff6bd74cbe6e8c192f40566bcbb935d462e8925628b8b501232dd127ac0b5d36cce2d185a848b2ee950a2c5ebb100b0066e352ba446598ad1aec482ae8f9524aa2c02cf2a2cd0ce8a739a4e2296fc9860a443c52328b1e0108a14a55ae27f310e549e4d481c2733585809b4c8d732672b29749848161e25b11baa4953fd1e724ee8f6dc9233afea242b0991c8f239e872366859608c0f8b5922a0fec7088f7632521da703a485db11cd2112d4c9c82ba823c204a271007f959e561f80616347c6c4ee21eb57dcf8793e7b751de976110760c0a531d1c438c872d4e0581c4ddf48c6f98e0d51b7e41e506c57ed691aad638fc6911e5df19db3bfc465c6a7f91907c255862760f3e1832ed2fc5f1ff4bb175cb27945bc42ec016850766c5862908d15abe05d454fae9f414d130da0518d06eb13f4eb5304e18af0a1317011404a9da4ef123762150471ba5861155fcc60439267261072bdd18400198810f8d8fd0c3c68df4e0ea65aeb438c7d6a00dbd04618351e0cc90cd16df0c316b009e0be3750cc2dae1ddf0af2f1d5029e6b85e09ffb5a882614054a090989290223511a60810295641e48b41d0713432dc1a4d771406126cac416417464050d18d481222148c0402812000deb8caf02f1749ac0997a76201d7d22e80519bd0200b02424000000000
theorem X1080_3valid : pressureTable 1024 100000000 250000 7508600 205000 5800 200 fourthR twoThirds X1080_3 = true :=
  PressureRows.sound (by decide) rfl (by decide +kernel)
theorem cap1080 {L : Layers (rat 100000000 14194000)} {Q : ℚ} (H : Pressure L (rat 100000000 250000) (rat 100000000 7508600) (rat 100000000 205000) Q) : Q < rat 200 5800 :=
  pressureTable.cap fourthRoots twoThirdsValid (by decide) (by decide) (by decide) (by decide) X1080_3valid (by decide +kernel) H
end Iris71.Certificate.Data
end
end

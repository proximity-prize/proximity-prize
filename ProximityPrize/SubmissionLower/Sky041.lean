-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky036
set_option linter.all false
set_option Elab.async false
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
-- [ag1 esp_quinticrows_nat: coarseCheck]
private theorem cc_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem cc_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem cc_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem cc_div (a b : ℕ) : Nat.div a b = a / b := rfl

private def coarseLoopFast (n lim S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4 : ℕ)
    (R P «X» U V : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l, _, _, acc => Nat.beq l n && Nat.ble (Nat.add acc 1) lim
  | rem + 1, l, hdr, args, acc =>
    let r := Nat.land hdr 2047
    let t := Nat.land (Nat.shiftRight hdr 11) 3
    let q := Nat.land args 34359738367
    let ok :=
      match t with
      | 0 => true
      | 1 =>
        let w := Nat.sub (R (Nat.add l 1)) (R l)
        Nat.ble kv2 (Nat.add ss2 (Nat.mul k (Nat.mul w w)))
      | 2 =>
        let w := Nat.sub (R (Nat.add l 1)) (R l)
        Nat.ble kv2 (Nat.add ss2 (Nat.mul k (Nat.mul w w)))
      | _ =>
        let w := Nat.sub (R r) (R (Nat.sub r 1))
        Nat.ble 1 q && Nat.ble (Nat.add ss2 (Nat.mul k (Nat.mul w w))) kv2
    let c :=
      match t with
      | 0 => Nat.sub («X» r) («X» l)
      | 1 =>
        let num := Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))
        Nat.div (Nat.add num (Nat.sub S 1)) S
      | 2 => Nat.mul (Nat.sub r l) t0s
      | _ =>
        let m := Nat.sub r l
        let u := Nat.sub (U r) (U l)
        let w := Nat.sub (V r) (V l)
        let su := Nat.mul S u
        let qn :=
          Nat.add
            (Nat.add
              (Nat.add
                (Nat.add
                  (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul t2v m) S) (Nat.mul k u)))
                  (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) s2))
                (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
              (Nat.mul k2 w))
            (Nat.mul ks4 (Nat.sub su w))
        let den := Nat.mul (Nat.mul 4 q) s2
        Nat.div (Nat.add qn (Nat.sub den 1)) den
    Nat.ble (Nat.add l 1) r && Nat.ble r n && ok &&
    coarseLoopFast n lim S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4 R P «X» U V rem r
      (Nat.shiftRight hdr 13) (Nat.shiftRight args 35) (Nat.add acc c)

def coarseCheck (n S M T₀ s v T k p : ℕ) (R P «X» U V : ℕ → ℕ) : Bool :=
  let bl := Nat.land p 15
  let s2 := Nat.mul S S
  let ss2 := Nat.mul s s2
  let kv2 := Nat.mul (Nat.add k v) s2
  let t2v := Nat.add (Nat.mul 2 T₀) v
  let t0s := Nat.add T₀ s
  let k2 := Nat.mul k k
  let ks4 := Nat.mul (Nat.mul 4 k) s
  coarseLoopFast n (Nat.mul n M) S T₀ s v T k s2 ss2 kv2 t2v t0s k2 ks4 R P «X» U V bl 0
    (Nat.shiftRight p 4) (Nat.shiftRight p (Nat.add 4 (Nat.mul bl 13))) 0

private theorem coarseLoopFast_sound {n lim S T₀ s v T k : ℕ} {R P «X» U V : ℕ → ℕ}
    {f : ℕ → ℚ} (hS : 0 < S)
    (h0 : ∀ l r, l < r → r ≤ n → segment l r f ≤ rat S (diff «X» l r))
    (h1 : ∀ l r, l < r → r ≤ n → (k + v) * (S * S) ≤ s * (S * S) + k * (cell R l * cell R l) →
      segment l r f ≤ rat S (ceiling ((r - l) * (T₀ + v) * S + T * diff P l r) S))
    (h2 : ∀ l r, l < r → r ≤ n → (k + v) * (S * S) ≤ s * (S * S) + k * (cell R l * cell R l) →
      segment l r f ≤ rat S ((r - l) * (T₀ + s)))
    (h3 : ∀ l r q, l < r → r ≤ n → 0 < q → s * (S * S) + k * (cell R (r - 1) * cell R (r - 1)) ≤ (k + v) * (S * S) →
      segment l r f ≤ rat S (ceiling (2 * q * S * ((2 * T₀ + v) * (r - l) * S + k * diff U l r) +
        (r - l) * (v * v + q * q) * (S * S) + 2 * v * k * (S * diff U l r) + k * k * diff V l r +
        4 * k * s * (S * diff U l r - diff V l r)) (4 * q * (S * S))))
    (rem l hdr args acc : ℕ)
    (h : coarseLoopFast n lim S T₀ s v T k (Nat.mul S S) (Nat.mul s (Nat.mul S S))
      (Nat.mul (Nat.add k v) (Nat.mul S S)) (Nat.add (Nat.mul 2 T₀) v) (Nat.add T₀ s)
      (Nat.mul k k) (Nat.mul (Nat.mul 4 k) s) R P «X» U V rem l hdr args acc = true) :
    (∑ j ∈ Finset.range n, f j) - (∑ j ∈ Finset.range l, f j) + rat S acc < rat S lim := by
  induction rem generalizing l hdr args acc with
  | zero =>
    unfold coarseLoopFast at h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with ⟨rfl, hacc⟩
    rw [sub_self, zero_add]
    have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
    rw [rat, rat, div_lt_div_iff_of_pos_right hS']
    have hlt : acc < lim := by change acc + 1 ≤ lim at hacc; omega
    exact_mod_cast hlt
  | succ rem ih =>
    unfold coarseLoopFast at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨hlr, hrn⟩, hok⟩, hrec⟩
    set r := Nat.land hdr 2047
    set q := Nat.land args 34359738367
    have hlt : l < r := by change l + 1 ≤ r at hlr; omega
    have hih := ih r _ _ _ hrec
    clear hrec
    generalize Nat.land (Nat.shiftRight hdr 11) 3 = tv at hok hih
    match tv with
    | 0 =>
      change (∑ j ∈ Finset.range n, f j) - (∑ j ∈ Finset.range r, f j) +
        rat S (Nat.add acc (Nat.sub («X» r) («X» l))) < rat S lim at hih
      have hseg := h0 l r hlt hrn
      unfold segment diff at hseg
      rw [cc_add, cc_sub, rat_add] at hih
      linarith only [hih, hseg]
    | 1 =>
      change Nat.ble (Nat.mul (Nat.add k v) (Nat.mul S S))
        (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l))))) = true at hok
      change (∑ j ∈ Finset.range n, f j) - (∑ j ∈ Finset.range r, f j) +
        rat S (Nat.add acc (Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))) (Nat.sub S 1)) S)) < rat S lim at hih
      have hp : (k + v) * (S * S) ≤ s * (S * S) + k * (cell R l * cell R l) := by
        rw [Nat.ble_eq] at hok; simp only [cc_add, cc_mul, cc_sub] at hok; exact hok
      have hc : Nat.div (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.sub r l) (Nat.add T₀ v)) S) (Nat.mul T (Nat.sub (P r) (P l)))) (Nat.sub S 1)) S =
          ceiling ((r - l) * (T₀ + v) * S + T * diff P l r) S := by
        unfold ceiling diff; simp only [cc_add, cc_mul, cc_sub, cc_div]; congr 1; omega
      have hseg := h1 l r hlt hrn hp
      rw [← hc] at hseg
      unfold segment at hseg
      rw [cc_add, rat_add] at hih
      linarith only [hih, hseg]
    | 2 =>
      change Nat.ble (Nat.mul (Nat.add k v) (Nat.mul S S))
        (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R (Nat.add l 1)) (R l)) (Nat.sub (R (Nat.add l 1)) (R l))))) = true at hok
      change (∑ j ∈ Finset.range n, f j) - (∑ j ∈ Finset.range r, f j) +
        rat S (Nat.add acc (Nat.mul (Nat.sub r l) (Nat.add T₀ s))) < rat S lim at hih
      have hp : (k + v) * (S * S) ≤ s * (S * S) + k * (cell R l * cell R l) := by
        rw [Nat.ble_eq] at hok; simp only [cc_add, cc_mul, cc_sub] at hok; exact hok
      have hseg := h2 l r hlt hrn hp
      unfold segment at hseg
      rw [cc_add, cc_mul, cc_sub, cc_add, rat_add] at hih
      linarith only [hih, hseg]
    | _ + 3 =>
      change (Nat.ble 1 q && Nat.ble (Nat.add (Nat.mul s (Nat.mul S S)) (Nat.mul k (Nat.mul (Nat.sub (R r) (R (Nat.sub r 1))) (Nat.sub (R r) (R (Nat.sub r 1))))))
        (Nat.mul (Nat.add k v) (Nat.mul S S))) = true at hok
      change (∑ j ∈ Finset.range n, f j) - (∑ j ∈ Finset.range r, f j) +
        rat S (Nat.add acc (
          let m := Nat.sub r l
          let u := Nat.sub (U r) (U l)
          let w := Nat.sub (V r) (V l)
          let su := Nat.mul S u
          let qn :=
            Nat.add
              (Nat.add
                (Nat.add
                  (Nat.add
                    (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 T₀) v) m) S) (Nat.mul k u)))
                    (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) (Nat.mul S S)))
                  (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
                (Nat.mul (Nat.mul k k) w))
              (Nat.mul (Nat.mul (Nat.mul 4 k) s) (Nat.sub su w))
          let den := Nat.mul (Nat.mul 4 q) (Nat.mul S S)
          Nat.div (Nat.add qn (Nat.sub den 1)) den)) < rat S lim at hih
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hok
      simp only [cc_add, cc_mul, cc_sub] at hok
      have hqpos : 0 < q := by omega
      have hpost : s * (S * S) + k * (cell R (r - 1) * cell R (r - 1)) ≤ (k + v) * (S * S) := by
        have hr1 : r - 1 + 1 = r := by omega
        have hcR : cell R (r - 1) = R r - R (r - 1) := by
          unfold cell diff; rw [hr1]
        rw [hcR]; exact hok.2
      have hdenpos : 0 < 4 * q * (S * S) := by positivity
      have hc : (let m := Nat.sub r l
          let u := Nat.sub (U r) (U l)
          let w := Nat.sub (V r) (V l)
          let su := Nat.mul S u
          let qn :=
            Nat.add
              (Nat.add
                (Nat.add
                  (Nat.add
                    (Nat.mul (Nat.mul (Nat.mul 2 q) S) (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 2 T₀) v) m) S) (Nat.mul k u)))
                    (Nat.mul (Nat.mul m (Nat.add (Nat.mul v v) (Nat.mul q q))) (Nat.mul S S)))
                  (Nat.mul (Nat.mul (Nat.mul 2 v) k) su))
                (Nat.mul (Nat.mul k k) w))
              (Nat.mul (Nat.mul (Nat.mul 4 k) s) (Nat.sub su w))
          let den := Nat.mul (Nat.mul 4 q) (Nat.mul S S)
          Nat.div (Nat.add qn (Nat.sub den 1)) den) =
          ceiling (2 * q * S * ((2 * T₀ + v) * (r - l) * S + k * diff U l r) +
            (r - l) * (v * v + q * q) * (S * S) + 2 * v * k * (S * diff U l r) + k * k * diff V l r +
            4 * k * s * (S * diff U l r - diff V l r)) (4 * q * (S * S)) := by
        unfold ceiling diff
        dsimp only
        simp only [cc_add, cc_mul, cc_sub, cc_div]
        congr 1; omega
      have hseg := h3 l r q hlt hrn hqpos hpost
      rw [← hc] at hseg
      unfold segment at hseg
      rw [cc_add, rat_add] at hih
      linarith only [hih, hseg]

theorem coarseCheck.sound {M p : ℕ} {L : Layers (rat S M)} {z : ℚ}
    (H : Quad n S R P U V) (hX : PayTable L n S «X»)
    (F : CoarseFit (rat S s) (rat S v) (rat S T) (rat S k))
    (hM : Coarse L (rat S T₀) (rat S s) z (rat S T))
    (h : coarseCheck n S M T₀ s v T k p R P «X» U V = true) :
    rat S T₀ + rat S v < z := by
  by_contra! hz
  have hS := H.roots.scale
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hpre_of : ∀ w : ℕ, (k + v) * (S * S) ≤ s * (S * S) + k * (w * w) →
      rat S k * (1 - rat S w ^ 2) ≤ rat S s - rat S v := fun w hw => by
    have hh := Nat.cast_le (α := ℚ) |>.mpr hw
    push_cast at hh; unfold rat; field_simp; linarith only [hh]
  have hpost_of : ∀ w : ℕ, s * (S * S) + k * (w * w) ≤ (k + v) * (S * S) →
      rat S s - rat S v ≤ rat S k * (1 - rat S w ^ 2) := fun w hw => by
    have hh := Nat.cast_le (α := ℚ) |>.mpr hw
    push_cast at hh; unfold rat; field_simp; linarith only [hh]
  apply (L.integrate_density (rat_nonneg _ _) H.roots.count).not_gt
  unfold coarseCheck at h
  dsimp only at h
  have hres := coarseLoopFast_sound hS
    (fun l r hlr hr => hX.segment hlr.le hr)
    (fun l r hlr hr ht => by
      obtain ⟨h₁, _⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (hpre_of _ ht)
      rw [← rat_add] at h₁
      refine h₁.trans (le_trans ?_ (rat_ceil hS))
      unfold rat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlr.le]
      field_simp; exact le_rfl)
    (fun l r hlr hr ht => by
      obtain ⟨_, h₂⟩ := H.pre_segment hM F (rat_nonneg _ _) hz hlr hr (hpre_of _ ht)
      apply h₂.trans_eq
      rw [← rat_add]
      unfold rat
      rw [Nat.cast_mul, Nat.cast_sub hlr.le, mul_div_assoc])
    (fun l r q hlr hr hq ht => by
      have hseg := H.post_segment hM F (rat_nonneg _ _) hz (rat_pos hS hq) hlr hr (hpost_of _ ht)
      refine hseg.trans ?_
      have hq' : 0 < (q : ℚ) := by exact_mod_cast hq
      have hden : 0 < 4 * q * (S * S) := by positivity
      have hh := Nat.cast_le (α := ℚ) |>.mpr (show S * diff U l r ≤ (S * diff U l r - diff V l r) + diff V l r by omega)
      simp only [Nat.cast_add, Nat.cast_mul] at hh
      have hkw := mul_le_mul_of_nonneg_left hh (show 0 ≤ (k : ℚ) * s by positivity)
      apply le_trans _ (rat_ceil hden)
      unfold quadSum rat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hlr.le, Nat.cast_ofNat]
      field_simp
      linarith only [hkw])
    _ 0 _ _ 0 h
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, rat, Nat.cast_zero, zero_div, add_zero] at hres ⊢
  have hm : ((Nat.mul n M : ℕ) : ℚ) / (S : ℚ) = (n : ℚ) * ((M : ℚ) / (S : ℚ)) := by
    change ((n * M : ℕ) : ℚ) / (S : ℚ) = _
    rw [Nat.cast_mul, mul_div_assoc]
  rwa [hm] at hres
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

import ProximityPrize.SubmissionLower.BookLayerEdge7059
import ProximityPrize.SubmissionLower.BookPersistentBill7064
import ProximityPrize.SubmissionLower.BookShellCountVolume7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace Koala7054.Layer.Persistent
noncomputable section
open Koala7014.Bezout4Cap
open Koala7054.Roof

def coreCount (d u : ℕ) (C : Cap4) : ℕ :=
  if C.1 ≤ d ∧ C.2.2.2 ≤ u then Slim.count (spaceLeft d u C) else 0

namespace Shell

/-- Substitute the two parities of the width in the exact lattice formula.
    In both chambers the quadratic correction is 6 f (4d - f) and the
    remaining affine correction has nonnegative coefficients. -/
private lemma lattice (d f : ℕ) (ht : f ≤ 2*d) :
    volume d f ≤ 24 * (count4 d (min d f) (f/2) f : ℚ) := by
  have hc : Chamber4 (d,min d f,f/2,f) := by
    simp only [Chamber4]
    omega
  -- Keep the natural quotient opaque when pushing casts through the count.
  generalize hk : f / 2 = k at hc ⊢
  have h := congrArg (Int.cast : ℤ → ℚ) (card_count4_eq hc)
  have hd : 0 ≤ (d:ℚ) := Nat.cast_nonneg d
  have hf : 0 ≤ (f:ℚ) := Nat.cast_nonneg f
  have ht' : (f:ℚ) ≤ 2*d := by exact_mod_cast ht
  have hs : 0 ≤ (f:ℚ)*(4*(d:ℚ)-f) := mul_nonneg hf (by linarith)
  have hp : (f:ℚ) = 2*(k:ℚ) ∨ (f:ℚ) = 2*(k:ℚ)+1 := by
    exact_mod_cast (show f = 2*k ∨ f = 2*k+1 by omega)
  unfold volume
  rcases le_or_gt f d with hl|hl
  · rw [min_eq_right hl] at h ⊢
    rw [ite_eq_left (Nat.cast_le.mpr hl)]
    push_cast at h
    rcases hp with hr|hr <;> rw [hr] at h hf hs ⊢ <;> linarith only [h,hd,hf,hs]
  · rw [min_eq_left hl.le] at h ⊢
    rw [ite_eq_right (not_le.mpr (Nat.cast_lt.mpr hl))]
    push_cast at h
    rcases hp with hr|hr <;> rw [hr] at h hf hs ⊢ <;> linarith only [h,hd,hf,hs]

private lemma packed (d f : ℕ) :
    clipped d f ≤ 24 * (Slim.count (packCap d f) : ℚ) := by
  have he : packCap d f = (d,min d (min (2*d) f),min (2*d) f / 2,min (2*d) f) := by
    have h₁ : min d f = min d (min (2*d) f) := by omega
    have h₂ : min d (f/2) = min (2*d) f / 2 := by omega
    unfold packCap
    rw [h₁,h₂]
  have h := lattice d (min (2*d) f) (min_le_left _ _)
  rw [he]
  unfold clipped
  rw [show min (2*(d:ℚ)) (f:ℚ) = ((min (2*d) f : ℕ):ℚ) by
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat]]
  exact h

private lemma inner_lattice_bound {a b : ℚ} {d u : ℕ} {C : Cap4}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a ≤ (d:ℚ)-C.1) (hf : b ≤ (u:ℚ)-C.2.2.2) :
    clipped a b ≤ 24 * (coreCount d u C : ℚ) := by
  have h₁ : C.1 ≤ d := Nat.cast_le.mp (sub_nonneg.mp (ha.trans he))
  have h₂ : C.2.2.2 ≤ u := Nat.cast_le.mp (sub_nonneg.mp (hb.trans hf))
  rw [coreCount,ite_eq_left (And.intro h₁ h₂)]
  apply le_trans _ (packed (d-C.1) (u-C.2.2.2))
  exact clipped_mono ha hb (by rw [Nat.cast_sub h₁]; exact he)
    (by rw [Nat.cast_sub h₂]; exact hf)

private lemma outer_lattice_bound {P : Cap4} (hc : Chamber4 P) :
    24 * (Slim.count P : ℚ) ≤ power (addCap4 P ray4) := by
  have h : 6*(Slim.count P:ℚ) ≤ (J4 (addCap4 P ray4):ℚ) := by exact_mod_cast padded hc
  have hc' := chamber4_add hc chamber4_ray4
  have ht : (addCap4 P ray4).2.2.2 ≤ 2*(addCap4 P ray4).1 := by
    unfold Chamber4 at hc'
    omega
  exact le_trans (by linarith only [h]) (J_bound hc' ht le_rfl le_rfl)

/-- Compare increments of the positive-part cube. The actual contraction
    can stop before m-l, when one coordinate has reached zero. -/
private lemma increment {m l x q r : ℚ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : r ≤ m-l) (hp : q+r ≤ m-x) :
    (q+r)^3-q^3 ≤ gap m x ^ 3 - gap l x ^ 3 := by
  have hq' : q+r ≤ gap m x := hp.trans (le_max_right _ _)
  have hl : 0 ≤ gap l x := le_max_left _ _
  rcases le_total (gap l x) q with h|h
  · linarith only [pow_le_pow_left₀ (add_nonneg hq hr) hq' 3,pow_le_pow_left₀ hl h 3]
  have h₁ : gap l x + r ≤ gap m x := by
    have hb : gap l x ≤ m-x-r := max_le (by linarith only [hp,hq]) (by linarith only [ht])
    exact (le_sub_iff_add_le.mp hb).trans (le_max_right _ _)
  have h₂ := pow_le_pow_left₀ (add_nonneg hl hr) h₁ 3
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h 2) hr
  have h₄ := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  linarith only [h₂,h₃,h₄]

lemma shell_volume {D w e f m l x z : ℚ}
    (hw : 0 < w) (hD : w ≤ D) (he : 0 ≤ e) (hf : 0 ≤ f) (ht : f ≤ 2*e)
    (hlm : l ≤ m) (hp : share D w e f / volume D w ≤ m-x) (hz : 0 ≤ z)
    (hi : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b → a ≤ e-(m-l)*D → b ≤ f-(m-l)*w → clipped a b ≤ z) :
    volume e f ≤ z + volume D w * (gap m x ^ 3 - gap l x ^ 3) := by
  obtain ⟨r,hr,hr',ha,hb,hs⟩ := stop_time (hw.trans_le hD) hw he hf (sub_nonneg.mpr hlm)
  let a := e-r*D
  let b := f-r*w
  have h₁ : a + r*D = e := sub_add_cancel _ _
  have h₂ : b + r*w = f := sub_add_cancel _ _
  have hi' : clipped a b ≤ z := by
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    rcases hs with h|h|h
    · apply hi a b ha hb
      · exact le_of_eq (by unfold a; rw [h])
      · exact le_of_eq (by unfold b; rw [h])
    · rw [show a = 0 from h]
      simpa [clipped,volume,min_eq_left hb] using hz
    · rw [show b = 0 from h]
      have h₀ : 0 ≤ 2*a := by linarith
      simpa [clipped,volume,min_eq_right h₀,ha] using hz
  have ht' : w ≤ 2*D := by linarith
  have hv := volume_pos hw ht'
  let q := share D w a b / volume D w
  have hq : volume D w * q = share D w a b := by
    unfold q
    rw [mul_comm,div_mul_cancel₀ _ hv.ne']
  have hq' : 0 ≤ q := div_nonneg (share_nn hw.le ht' ha hb) hv.le
  have hpay : q+r ≤ m-x := by
    apply le_trans _ hp
    apply (le_div_iff₀ hv).mpr
    have hlin : share D w e f = share D w a b + r*share D w D w := by
      rw [←h₁,←h₂]
      unfold share
      ring
    rw [hlin,←hq,←eq_share]
    exact le_of_eq (by ring)
  have houter : b+r*w ≤ 2*(a+r*D) := by rw [h₁,h₂]; exact ht
  have h := advance hw hD (show 0 ≤ a from ha) hr houter hq
  rw [h₁,h₂] at h
  exact h.trans (add_le_add hi' (mul_le_mul_of_nonneg_left (increment hq' hr hr' hpay) hv.le))

end Shell

theorem shell_count {D w d u : ℕ} {C : Cap4} {m l x : ℚ}
    (hc : Chamber4 C) (hf : leCap4 C (Slim.box D w))
    (hw : 0 < w) (hD : w ≤ D)
    (hu : 0 < u) (hd : u ≤ d) (hdd : d ≤ D) (huw : u ≤ w)
    (hm : 1 + stake (Slim.box D w) ray4 ≤ m)
    (hl : 0 ≤ l) (hlm : l ≤ m)
    (hD₀ : (D:ℚ) - d + 2 ≤ (m-l) * D)
    (hw₀ : (w:ℚ) - u + 2 ≤ (m-l) * w)
    (hx : x ≤ stake (Slim.box D w) C) :
    24 * (Slim.count (spaceLeft D w C) : ℚ) ≤
      24 * (coreCount d u C : ℚ) +
        power (Slim.box D w) * (gap m x ^ 3 - gap l x ^ 3) := by
  let P := addCap4 (spaceLeft D w C) ray4
  have hch : Chamber4 (spaceLeft D w C) := pack_ch _ _
  have hP : Chamber4 P := chamber4_add hch chamber4_ray4
  have hpay : stake (Slim.box D w) P ≤ m-x := by
    unfold P
    rw [(stake_linear _).add]
    linarith only [space_price hf hD hw,hm,hx]
  have he : (P.1:ℚ) = (D:ℚ)-C.1+2 := by
    have h : C.1 ≤ D := hf.1
    change ((D-C.1+2:ℕ):ℚ) = _
    rw [Nat.cast_add,Nat.cast_sub h,Nat.cast_ofNat]
  have ht : (P.2.2.2:ℚ) ≤ (w:ℚ)-C.2.2.2+2 := by
    have h : C.2.2.2 ≤ w := hf.2.2.2
    rw [←Nat.cast_sub h]
    have h' : P.2.2.2 ≤ w-C.2.2.2+2 :=
      Nat.add_le_add_right (min_le_right (2*(D-C.1)) (w-C.2.2.2)) 2
    exact_mod_cast h'
  apply (Shell.outer_lattice_bound hch).trans
  refine Shell.shell_volume (D := (D:ℚ)) (w := (w:ℚ)) (e := (P.1:ℚ)) (f := (P.2.2.2:ℚ))
    (m := m) (l := l) (x := x) (by exact_mod_cast hw) (by exact_mod_cast hD)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (twice hP) hlm hpay (by positivity) ?_
  intro a b ha hb ha' hb'
  exact Shell.inner_lattice_bound ha hb (by linarith only [ha',he,hD₀]) (by linarith only [hb',ht,hw₀])

end
end Koala7054.Layer.Persistent

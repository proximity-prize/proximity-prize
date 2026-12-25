import ProximityPrize.SubmissionLower.Sky072

set_option Elab.async true

section VolumeSky073
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem reach (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hb : Bounds (plan q b v m u l) P k S h)
    (hd : h ≤ depth q m u l k a μ ν)
    (hl : ∀ z ∈ Γ, lost₄ (frame r B V F w) (raw f z) (label z) q ≤ μ)
    (hm : ∀ z ∈ Γ, lost P (frame r B V F w) q (raw f z) (label z) ≤ ν)
    (hc : fits P (plan q b v m u l) q S h a k (fee q b v S l E)) :
    let n := b+3*v
    let c := S+v*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,hq,hr,ht⟩ := train (layout hh ho) hi hu hv he hprofile hb hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have he' := (cancel_seed P h₁).trans
    (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P ≤ E by omega)))
  have hn : 2 ≤ b+3*v := by have : 4 ≤ b := hb.regular.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
  intro z hz₀
  exact cancel_zero h₁ (hz z hz₀)
    (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr ht
      (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissLayer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
theorem layer_floor (b w h : ℕ) :
    cols b w*h ≤ layers b w h + d₀*weights b w := by
  rw [layers,cols,weights,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),← Nat.left_distrib]
  exact Nat.mul_le_mul_left _ (by omega)
theorem column_exact {i h H : ℕ} (w : ℕ) (hh : d₀*i + H ≤ h) :
    (min i w + 1)*(h-H-d₀*i) + d₀*(i*(min i w + 1)) + (min i w + 1)*H =
      (min i w + 1)*h := by
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),← Nat.left_distrib,← Nat.left_distrib]
  congr 1
  omega
theorem column_top (b w h H : ℕ) :
    (min b w+1)*(h-H-d₀*b) + d₀*(b*(min b w+1)) + (min b w+1)*H ≤
      (min b w+1)*h + (w+1)*(d₀*b+H-h) := by
  rw [← Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),← Nat.left_distrib,← Nat.left_distrib]
  have he : h-H-d₀*b + d₀*b + H = h+(d₀*b+H-h) := by omega
  rw [he,mul_add]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem layer_ceiling_one {b w h H : ℕ} (hh : d₀*b + H ≤ h+d₀) :
    layers b w (h-H) + d₀*weights b w + cols b w*H ≤
      cols b w*h + (w+1)*(d₀*b+H-h) := by
  rw [layers,cols,weights,mul_sum,sum_mul,sum_mul,
    ← sum_add_distrib,← sum_add_distrib,sum_range_succ,sum_range_succ]
  conv_rhs => rw [add_assoc]
  refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi => column_exact w ?_))
    (column_top ..)
  have hi' := Nat.mul_le_mul_left d₀ (mem_range.mp hi)
  rw [Nat.mul_succ] at hi'
  omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem layer_ceiling {b w h H : ℕ} (hh : d₀*b + H ≤ h+d₀+d₀) :
    layers b w (h-H) + d₀*weights b w + cols b w*H ≤
      cols b w*h + (w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)) := by
  cases b with
  | zero =>
    have ht := column_top 0 w h H
    have ha := Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
    simp only [layers,cols,weights,sum_range_succ,sum_range_zero,zero_add]
    linarith only [ht,ha]
  | succ b =>
    have hc : d₀*b + H ≤ h+d₀ := by
      rw [Nat.mul_succ] at hh
      omega
    have hl := layer_ceiling_one (w:=w) hc
    have ht := column_top (b+1) w h H
    have hs : d₀*(b+1)+H-h-d₀ = d₀*b+H-h := by
      rw [Nat.mul_succ]
      omega
    rw [hs]
    simp only [layers,cols,weights,sum_range_succ] at hl ⊢
    linarith only [hl,ht]
theorem layers_cut {b w h x H : ℕ} (hb : 4 ≤ b) (hw : 1 ≤ w)
    (hh : d₀*b+x ≤ h+d₀+d₀) (hx : 4*d₀+x ≤ H) :
    layers (b-4) (w-1) (h-H) + d₀*weights (b-4) (w-1) +
      cols (b-4) (w-1)*(4*d₀+x) ≤
        cols (b-4) (w-1)*h + w*((d₀*b+x-h)+(d₀*b+x-h-d₀)) := by
  have he : d₀*(b-4)+(4*d₀+x) = d₀*b+x := by
    rw [← add_assoc,Nat.mul_comm 4,← Nat.mul_add,Nat.sub_add_cancel hb]
  have hl := layer_ceiling (w := w-1) (show d₀*(b-4)+(4*d₀+x) ≤ h+d₀+d₀ by rwa [he])
  rw [Nat.sub_add_cancel hw,he] at hl
  exact (Nat.add_le_add_right (Nat.add_le_add_right
    (layers_mono (Nat.sub_le_sub_left hx _)) _) _).trans hl
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissStage -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
structure Stage extends Plate where
  l : ℕ
  k : ℕ
  ν : ℕ
  f₄ : ℕ
  p₄ : ℕ
  miss : ℕ
  upper : ℕ
  lower : ℕ
namespace Stage
variable (d : Stage)
def scheme (q : I → ℕ) := Miss.plan q d.B d.w d.m d.u d.l
def altitude (q : I → ℕ) (a : ℕ) := Miss.depth q d.m d.u d.l d.k a d.μ d.ν
def omitted := (sites + d.ν)/(d.ν+1)
def allFees (j n : ℕ) := d.total j + n*d.f₄
def subFees (j n : ℕ) := d.small j + n*d.p₄
structure Safe : Prop where
  base : d.toPlate.Safe
  short : d.l ≤ 4
  low : 4 ≤ d.k
  high : d.k ≤ 128
  width : d.w ≤ 64
  miss : d.miss ≤ 100000
  upper : d.upper ≤ 1000000
  depth : d.m*target+(d.u+d.l)*sites+d.k*21100 ≤ 80000000
  rate : (10000+89000*(d.jet-1))*(d.s+d.w)+10000*(d.dropped+d.omitted) ≤ 10000*339970
structure Match : Prop where
  base : d.toPlate.Match
  full : area d.B d.w (d.m+d.l) = d.f+d.f₄
  small : area (d.B-4) (d.w-1) (d.m+d.l-4) + d.v+d.y = d.F+d.p₄
  rank : area d.B d.w d.l = d.miss
  upper : (d.w+1)*tri d.k = d.upper
  lower : d.w*tri (d.k-4) = d.lower
def Budget (r a m b j n x h : ℕ) : Prop :=
  d.s*(d.allFees j n + d₀*d.H + a*d.upper) + (d.s+d.B)*(n*d.miss) +
    r*(d.c*h + d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀)) + m*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.subFees j n + d₀*d.t + d.c*(4*d₀+x) + a*d.lower)
def Accounts (a m b j n x h : ℕ) : Prop :=
  d₀*d.B+x ≤ h+d₀+d₀ ∧ d.Budget d.s a m b j n x h ∧ d.Budget (d.s-1) a m b j n x h
theorem full_at (hm : d.Match) (i : ℕ) :
    area d.B d.w (need i d.m d.u d.l) =
      d.f + (if 5 ≤ i then d.e else 0) + if i = 4 then d.f₄ else 0 := by
  by_cases hi : i = 4
  · simpa [hi,need,alt] using hm.full
  · simpa [hi,need,alt] using d.toPlate.fee_at hm.base i
theorem sub_at (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) + (if i = 4 then d.p₄ else 0) ≤
    area (d.B-4) (d.w-1) (need i d.m d.u d.l - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) := by
  by_cases he : i = 4
  · simpa [he,need,alt] using hm.small.ge
  · simpa [he,need,alt] using d.toPlate.sub_at hm.base hi
theorem max_at (hs : d.Safe) (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (need i d.m d.u d.l) +
    area (d.B-4) (d.w-1) (need i d.m d.u d.l - i) ≤ 10000000 := by
  by_cases he : i = 4
  · have hu := hs.base.2.2.2.2.1
    have hl := hs.short
    have hh : need i d.m d.u d.l = d.m+d.l := by simp [need,he,alt]
    rw [hh]
    refine (Nat.add_le_add (Plan.area_mono (Nat.add_le_add_left (show d.l ≤ d.u by omega) d.m))
      (Plan.area_mono (show d.m+d.l-i ≤ d.m+d.u-5 by omega))).trans ?_
    exact d.toPlate.max_at hs.base hm.base (i := 5) le_rfl
  · simpa [he,need,alt] using d.toPlate.max_at hs.base hm.base hi
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissFee -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
theorem full (hm : d.Match) (q : I → ℕ) :
    (d.scheme q).fullFee = d.allFees (cnt q 5) (quartic q) := by
  simp only [Scheme.fullFee,scheme,Miss.plan,d.full_at hm,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rfl
theorem sum_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144)
    (hs : d.Safe) (hm : d.Match) {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    (∑ i, area d.B d.w (need (q i) d.m d.u d.l)) +
    (∑ i, area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l - q i)) ≤
      262144 * 10000000 := by
  rw [← hi]
  exact Plate.sum_abstract _ _ (fun i => d.max_at hs hm (hq i))
theorem sum_bound (hs : d.Safe) (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.scheme q).fullFee + (d.scheme q).subFee q ≤ 262144*10000000 := by
  simp only [Scheme.fullFee,Scheme.subFee,scheme,Miss.plan]
  exact d.sum_generic (by rw [IRSProfile.card_index]) hs hm hq
theorem sub_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p +
      (univ.filter fun i => q i = 4).card * d.p₄ ≤
      (∑ i, area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y := by
  have hh := sum_le_sum (s := univ) fun i _ => d.sub_at hm (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem small (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.subFees (cnt q 5) (quartic q) ≤ (d.scheme q).subFee q + cnt q 3*d.v + cnt q 4*d.y := by
  simp only [subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
  exact d.sub_generic (by rw [IRSProfile.card_index]) hm hq
theorem interior (hs : d.Safe) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {a H x h r : ℕ}
    (hd : d₀*d.B+x ≤ h+d₀+d₀) (hh : 4*d₀+x ≤ H)
    (hb : d.Budget r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h) :
    d.s*((d.scheme q).fullFee + a*d.upper) + (d.s+d.B)*(quartic q*d.miss) +
      r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*((d.scheme q).subFee q + a*d.lower) := by
  have hc := layers_cut hs.base.1 hs.base.2.2.1 hd hh
  rw [hm.base.2.2.1,hm.base.2.2.2.1] at hc
  have hl := layer_floor d.B d.w h
  rw [hm.base.1,hm.base.2.1] at hl
  have hm' := d.small hm hq
  rw [d.full hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    Nat.mul_le_mul_left d.s hl]
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
theorem error_bound {q : I → ℕ} (hs : d.Safe) (hm : d.Match)
    (hq : ∀ i, q i ≤ 5) {a E : ℕ} (ha : a ≤ 21100) (hE : 2130706434 ≤ E) :
    d.B*((d.scheme q).fullFee + (d.scheme q).subFee q + a*d.upper + quartic q*d.miss)
      + (d.w+1)*d.k*(d.k*100000000) < 1000000*E := by
  have hn : quartic q ≤ 262144 := by
    have hh := count_four q
    have hl := cnt_le q 4
    unfold sites at *
    omega
  have hx := Nat.mul_le_mul hs.base.2.1 (Nat.add_le_add
    (Nat.add_le_add (d.sum_bound hs hm hq) (Nat.mul_le_mul ha hs.upper))
    (Nat.mul_le_mul hn hs.miss))
  have hy := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hs.width 1) hs.high)
    (Nat.mul_le_mul_right 100000000 hs.high)
  exact (Nat.add_le_add hx hy).trans_lt (by omega)
theorem combine {s E e L M F G b α β c τ : ℕ} (hs : 1 ≤ s)
    (he : e ≤ E) (ht : b*(F+G+α+c)+τ < 1000000*E)
    (h₀ : s*(F+α) + (s+b)*c + s*M + 1000000 ≤ s*L + s*(G+β))
    (h₁ : s*(F+α) + (s+b)*c + (s-1)*M + 1000000 ≤ s*L + (s-1)*(G+β)) :
    (s*E-e)*M + (s*E+b)*F + ((s*E+b)*α+τ) + (s*E+b+b*E)*c <
       s*E*L + (s*E-e-b)*G + (s*E-e)*β := by
  have h₂ : e ≤ s*E := he.trans (Nat.le_mul_of_pos_left E hs)
  have h₃ : (s*E-e)*G ≤ (s*E-e-b)*G + b*G := by
    rw [Nat.sub_mul (s*E-e) b G]
    omega
  have h₅ := Nat.mul_le_mul_left (E-e) h₀
  have h₆ := Nat.mul_le_mul_left e h₁
  zify [hs,h₂,he] at h₅ h₆ h₃ ht ⊢
  linarith only [h₃,ht,h₅,h₆]
theorem fee_eq (hm : d.Match) (S a : ℕ) :
    Congruence.fee d.k d.w S a = S*(a*d.upper)+(d.w+1)*d.k*(d.k*100000000) := by
  rw [Congruence.fee,← hm.upper]
  ring
theorem rebate_eq (hm : d.Match) (S a : ℕ) :
    Congruence.rebate d.k d.w S a = S*(a*d.lower) := by
  rw [Congruence.rebate,← hm.lower]
  ring
theorem budget (hs : d.Safe) (hm : d.Match) {q : I → ℕ}
    (hq : ∀ i, q i ≤ 5) {a E h : ℕ} {P : Panel}
    (ha : a ≤ 21100) (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hH : 4*d₀ ≤ ht P)
    (hc : d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h) :
    fits P (d.scheme q) q (d.s*E) h a d.k (Miss.fee q d.B d.w (d.s*E) d.l E) := by
  have hh : 4*d₀+(ht P-4*d₀) ≤ ht P := by omega
  change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
    (d.s*E+d.B)*(d.scheme q).fullFee + Congruence.fee d.k d.w (d.s*E+d.B) a +
    Miss.fee q d.B d.w (d.s*E) d.l E <
    d.s*E*layers d.B d.w h + (d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
    Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
  rw [d.fee_eq hm,d.rebate_eq hm,Miss.fee,hm.rank]
  exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE)
    (d.interior hs hm hq hc.1 hh hc.2.1) (d.interior hs hm hq hc.1 hh hc.2.2)
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem gap : sites ≤ (d.ν+1)*d.omitted := by
  have hh := Nat.div_add_mod (sites + d.ν) (d.ν+1)
  have ht : (sites+d.ν) % (d.ν+1) < d.ν+1 := Nat.mod_lt _ (Nat.succ_pos d.ν)
  unfold omitted
  omega
theorem discard {A : I → Frame} {g : K → Polynomial L} (hh : Exact A P q)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves g Γ P) :
    (bad d.ν P A q g Γ).card ≤ d.omitted*E := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.ν)
  rw [← Nat.mul_assoc]
  exact (bad_price hi hu hv he hh hf d.ν).trans
    (Nat.mul_le_mul_right _ ((cnt_le q 4).trans d.gap))
theorem retain {A : I → Frame} {g : K → Polynomial L} (hh : Exact A P q)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves g Γ P) (hk : cnt q 5 ≤ d.hi) :
    ∃ Δ ⊆ Γ, Γ.card-Δ.card ≤ (d.dropped+d.omitted)*E ∧
      (∀ z ∈ Δ, lost₄ A (g z) (label z) q ≤ d.μ) ∧
      (∀ z ∈ Δ, lost P A q (g z) (label z) ≤ d.ν) := by
  let Λ := Γ.filter fun z => ¬d.μ < lost₄ A (g z) (label z) q
  let Δ := Λ.filter fun z => ¬d.ν < lost P A q (g z) (label z)
  have hΛ : Λ ⊆ Γ := filter_subset ..
  have hΔ : Δ ⊆ Λ := filter_subset ..
  have h₁ : (bad₄ d.μ A q g Γ).card + Λ.card = Γ.card :=
    card_filter_add_card_filter_not _
  have h₂ : (bad d.ν P A q g Λ).card + Δ.card = Λ.card :=
    card_filter_add_card_filter_not _
  refine ⟨Δ,hΔ.trans hΛ,?_,fun _ hz => le_of_not_gt (mem_filter.mp (hΔ hz)).2,
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2⟩
  have ht := d.toPlate.discard hh hi hu hv he hf hk
  have hs := d.discard hh hi hu hv he (Γ := Λ) (g := g) (fun z hz => hf z (hΛ hz))
  rw [add_mul]
  omega
theorem bounds (hs : d.Safe) (ha : a ≤ 21100) (hE : 2130706434 ≤ E)
    (hx : ht P ≤ 900000) (q : I → ℕ) :
    Bounds (d.scheme q) P d.k (d.s*E) (d.altitude q a) := by
  have hg : d.k ≤ d.s*E := hs.high.trans ((show 128 ≤ E by omega).trans
    (Nat.le_mul_of_pos_left _ hs.base.2.2.2.1))
  refine ⟨⟨hs.base.1,hs.base.2.2.1⟩,hs.base.2.2.2.2.2.1,hs.low,hs.high.trans
    (by decide),hg.trans (Nat.le_add_right ..),hx,?_⟩
  have hn : quartic q ≤ sites := by have := count_four q; have := cnt_le q 4; omega
  have he := hs.depth
  rw [add_mul,← add_assoc] at he
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left d.u ((Nat.sub_le ..).trans (cnt_le q 5))) _)
    (Nat.mul_le_mul_left d.l ((Nat.sub_le ..).trans hn))) (Nat.mul_le_mul_left d.k ha)).trans he
theorem price (hs : d.Safe) (hm : d.Match)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hq : ∀ i, q i ≤ 5) (hk : cnt q 5 ≤ d.hi) (hx : ht P ≤ 900000)
    (hc : d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
      (ht P-4*d₀) (d.altitude q a)) : Γ.card ≤ 339972*E := by
  obtain ⟨Δ,hΔ,hcost,hl,hr⟩ := d.retain hprofile hi hu.le hv he hz hk
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hd := d.budget hs hm hq ha hE (show degreeOf 3 P ≤ E by omega) (quartic_ht hu) hc
  have ht := reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
    (fun z hz' => hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
  exact (show Γ.card ≤ Γ.card - Δ.card + Δ.card by omega).trans
    (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissMotion -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def Motion (a m n j x : ℕ) : Prop :=
  m ≤ sites ∧ n ≤ x ∧ x ≤ 131073+j ∧ x ≤ n+5349+2*a ∧
    m+j+n ≤ d₀+5349+2*a+2*x
def Valid : Prop :=
  ∀ (a m n j t x h : ℕ),
    d.lo ≤ j → j ≤ d.hi → a ≤ 21100 → Motion a m n j x → t+j = n →
    d.m*target+d.u*j+d.l*t+d.k*a ≤ h+d.u*d.μ+d.l*d.ν →
    d.Accounts a m n j t x h
theorem lower_bound (q : I → ℕ) (a : ℕ) :
    d.m*target+d.u*cnt q 5+d.l*quartic q+d.k*a ≤ d.altitude q a+d.u*d.μ+d.l*d.ν := by
  rw [altitude,Miss.depth,Nat.mul_sub,Nat.mul_sub]
  omega
theorem motion {a m n j x b : ℕ} (hm : m ≤ sites) (hn : n ≤ x)
    (ho : d₀+3*x < m+j+n+n)
    (hb : b ≤ a+5349) (hr : m+j+n ≤ d₀+b+a+2*x) :
    Motion a m n j x := by
  unfold Motion
  unfold sites d₀ at *
  omega
theorem cap {m n j H : ℕ} (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ sites)
    (ho : d₀+3*(H-4*d₀) < m+j+n+n) : H ≤ 900000 := by
  unfold sites d₀ at *
  omega
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissOne -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionOne : Stage := ⟨⟨84,22,61,164,232,0,0,95,1702,80339,1551,69740,31855,270756,28622,1067,1045,244970⟩,2,26,93,2369,2112,47,8073,5566⟩
theorem motionOne_safe : motionOne.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionOne_match : motionOne.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionOne_valid : motionOne.Valid := by
  simp only [Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionOne]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
def motionThreshold : Stage := ⟨⟨80,22,58,154,238,0,95,175,1610,72749,1463,62832,28474,240097,25487,1001,979,216502⟩,2,26,65,2230,1980,47,8073,5566⟩
theorem motionThreshold_safe : motionThreshold.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionThreshold_match : motionThreshold.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionThreshold_valid : motionThreshold.Valid := by
  simp only [Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionThreshold]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissBridge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionBridge : Stage := ⟨⟨72,20,52,212,268,0,175,700,1323,53858,1190,45780,20888,274526,18470,810,790,245560⟩,2,26,81,1826,1600,43,7371,5060⟩
theorem motionBridge_safe : motionBridge.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionBridge_match : motionBridge.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionBridge_valid : motionBridge.Valid := by
  simp only [Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionBridge]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissTwo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionTwo : Stage := ⟨⟨74,19,53,180,269,0,700,5000,1310,54360,1178,46246,21020,229850,18582,798,779,205333⟩,2,26,178,1800,1577,41,7020,4807⟩
theorem motionTwo_safe : motionTwo.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionTwo_match : motionTwo.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionTwo_valid : motionTwo.Valid := by
  simp only [Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionTwo]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissThree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionThree : Stage := ⟨⟨57,17,35,239,292,80,5000,262144,891,28938,782,23647,7770,207426,6545,425,408,180999⟩,2,26,180,1008,833,37,6318,4301⟩
theorem motionThree_safe : motionThree.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionThree_match : motionThree.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionThree_valid : motionThree.Valid := by
  simp only [Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionThree]
  intro a m n j t x h hlo hhi ha hv ht hh
  omega
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzMissMoving -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem schedules (j : ℕ) (hj : j ≤ sites) :
    ∃ d : Stage, d.Safe ∧ d.Match ∧ d.Valid ∧ d.lo ≤ j ∧ j ≤ d.hi := by
  by_cases hs : j ≤ 95
  · exact ⟨motionOne,motionOne_safe,motionOne_match,motionOne_valid,Nat.zero_le _,hs⟩
  by_cases h₁ : j ≤ 175
  · exact ⟨motionThreshold,motionThreshold_safe,motionThreshold_match,motionThreshold_valid,
      (lt_of_not_ge hs).le,h₁⟩
  by_cases h₀ : j ≤ 700
  · exact ⟨motionBridge,motionBridge_safe,motionBridge_match,motionBridge_valid,
      (lt_of_not_ge h₁).le,h₀⟩
  by_cases h₂ : j ≤ 5000
  · exact ⟨motionTwo,motionTwo_safe,motionTwo_match,motionTwo_valid,
      (lt_of_not_ge h₀).le,h₂⟩
  exact ⟨motionThree,motionThree_safe,motionThree_match,motionThree_valid,
    (lt_of_not_ge h₂).le,hj⟩
theorem moving (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (hord : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hn : cnt q 4 ≤ ht P-4*d₀)
    (hr : cnt q 3+cnt q 5+cnt q 4 ≤ d₀+B.natDegree+a+2*(ht P-4*d₀)) :
    Γ.card ≤ 339972*E := by
  obtain ⟨e,hs,hm,hv',hl,hj⟩ := schedules (cnt q 5) (cnt_le q 5)
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hc := motion (cnt_le q 3) hn hord hh.upper hr
  have hx := cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
  exact e.price hs hm hh ho hΓ hg hi hu hv hprofile hz he hE hq hj hx
    (hv' _ _ _ _ _ _ _ hl hj ha hc (count_four q) (e.lower_bound q a))
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzShared -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
abbrev Poly := Polynomial L
structure Standard (P : Panel) where
  Q : Poly
  N : L → Poly
  nonzero : Q ≠ 0
  degQ : Q.natDegree ≤ 2*(ht P-4*d₀)
  primitive : ∀ d : Poly, d ∣ Q → d ∣ N 0 → d ∣ N 1 → IsUnit d
  affine : ∀ z, N z = N 0 + Polynomial.C z * (N 1 - N 0)
  identity : ∀ z, Q*sample 0 z (tip P) = N z*sample 0 z (crown P)
theorem standard (C : Centered P) : Nonempty (Standard P) := by
  let G := GCDMonoid.gcd C.D (GCDMonoid.gcd (-C.N 0) (-C.N 1))
  have h₀ : G ∣ C.D := gcd_dvd_left _ _
  have h₁ : G ∣ -C.N 0 := (gcd_dvd_right ..).trans (gcd_dvd_left ..)
  have h₂ : G ∣ -C.N 1 := (gcd_dvd_right ..).trans (gcd_dvd_right ..)
  obtain ⟨Q,hq⟩ := h₀
  obtain ⟨U,hu⟩ := h₁
  obtain ⟨V,hv⟩ := h₂
  have hG := left_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
  have hn := right_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
  let N := fun z : L => U + Polynomial.C z * (V-U)
  have hU : N 0 = U := by simp [N]
  have hV : N 1 = V := by simp [N]
  have he (z : L) : -C.N z = G * N z := by
    rw [C.affine z]
    unfold N
    linear_combination (1-Polynomial.C z)*hu + Polynomial.C z*hv
  refine ⟨⟨Q,N,hn,(Polynomial.natDegree_le_of_dvd
    (show Q ∣ C.D by rw [hq]; exact dvd_mul_left ..) C.nonzero).trans C.degD,
    ?_,fun z => by rw [hU,hV],?_⟩⟩
  · intro d hd h₁ h₂
    rw [hU] at h₁
    rw [hV] at h₂
    have h : G*d ∣ G := dvd_gcd (by rw [hq]; exact mul_dvd_mul_left _ hd)
      (dvd_gcd (by rw [hu]; exact mul_dvd_mul_left _ h₁)
        (by rw [hv]; exact mul_dvd_mul_left _ h₂))
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hG).mp (by rw [mul_one]; exact h))
  · intro z
    apply mul_left_cancel₀ hG
    rw [← mul_assoc,← mul_assoc,← he,← hq,neg_mul]
    exact eq_neg_of_add_eq_zero_left (C.identity z)
namespace Standard
variable (D : Standard P)
theorem pair (hne : z ≠ y) {d : Poly} (hd : d ∣ D.Q)
    (hz : d ∣ D.N (label z)) (hy : d ∣ D.N (label y)) : IsUnit d := by
  rw [D.affine] at hz hy
  have hu : IsUnit (Polynomial.C (label z-label y)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne hne))).map Polynomial.C
  have hl : d ∣ D.N 1 - D.N 0 := by
    apply hu.dvd_mul_left.mp
    rw [map_sub,sub_mul]
    simpa only [add_sub_add_left_eq_sub] using dvd_sub hz hy
  have h₀ := (dvd_add_left (dvd_mul_of_dvd_right hl _)).mp hz
  exact D.primitive _ hd h₀ ((dvd_sub_left h₀).mp hl)
end Standard
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedRegular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Standard
variable (D : Standard P)
def regular (z : K) := IsRelPrime D.Q (D.N (label z)) ∧ sample 0 (label z) (crown P) ≠ 0
theorem thin (Γ : Finset K) :
    (Γ.filter fun z => ¬IsRelPrime D.Q (D.N (label z))).card ≤ D.Q.natDegree := by
  let Δ := Γ.filter fun z => ¬IsRelPrime D.Q (D.N (label z))
  let J := fun i : Δ => GCDMonoid.gcd D.Q (D.N (label i.val))
  have hp : Pairwise fun i j : Δ => IsCoprime (J i) (J j) := by
    intro i j hi
    apply IsRelPrime.isCoprime
    intro d hd he
    exact D.pair (fun h => hi (Subtype.ext h)) (hd.trans (gcd_dvd_left ..))
      (hd.trans (gcd_dvd_right ..)) (he.trans (gcd_dvd_right ..))
  have hd : (∏ i, J i) ∣ D.Q :=
    Fintype.prod_dvd_of_coprime hp (fun i => gcd_dvd_left ..)
  have hdeg := Polynomial.natDegree_le_of_dvd hd D.nonzero
  have hn (i : Δ) : J i ≠ 0 := ne_zero_of_dvd_ne_zero D.nonzero (gcd_dvd_left ..)
  rw [Polynomial.natDegree_prod _ _ (fun i _ => hn i)] at hdeg
  have h₁ (i : Δ) : 1 ≤ (J i).natDegree := by
    by_contra! hz
    have h : IsUnit (J i) := by
      have he := Polynomial.eq_C_of_natDegree_eq_zero (show (J i).natDegree = 0 by omega)
      have hn' := hn i
      rw [he] at hn' ⊢
      exact (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
    exact (mem_filter.mp i.property).2 (gcd_isUnit_iff_isRelPrime.mp h)
  have h₂ := (sum_le_sum (s := univ) (fun i _ => h₁ i)).trans hdeg
  simpa [Δ] using h₂
theorem get_root (h : D.regular z) :
    ∃ W : Root P (label z), W.Q = D.Q ∧ W.N = D.N (label z) := by
  have hd : D.Q ∣ sample 0 (label z) (crown P) := by
    apply h.1.dvd_of_dvd_mul_left
    rw [← D.identity]
    exact dvd_mul_right ..
  obtain ⟨R,hR⟩ := hd
  have hr := right_ne_zero_of_mul (hR.symm.trans_ne h.2)
  have hl : R*D.Q = sample 0 (label z) (crown P) := by rw [hR,mul_comm]
  have hn : R*D.N (label z) = sample 0 (label z) (tip P) := by
    apply mul_left_cancel₀ D.nonzero
    rw [D.identity,hR]
    ring
  have hq : R.natDegree+D.Q.natDegree ≤ ht P-4*d₀ := by
    rw [← Polynomial.natDegree_mul hr D.nonzero,hl]
    exact (sample_degree (f := 0) (by simp) _ _).trans (crown_ht P)
  have hu : R.natDegree+(D.N (label z)).natDegree ≤ d₀+(ht P-4*d₀) := by
    by_cases he : D.N (label z) = 0
    · rw [he,Polynomial.natDegree_zero]
      omega
    rw [← Polynomial.natDegree_mul hr he,hn]
    exact (sample_degree (f := 0) (by simp) _ _).trans
      ((tip_ht P).trans (by unfold d₀; omega))
  exact ⟨⟨D.Q,D.N (label z),R,D.nonzero,hr,h.1,hl,hn,hq,hu⟩,rfl,rfl⟩
end Standard
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedLink -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
structure Link (P : Panel) (z y : K) where
  W : Root P (label z)
  Y₀ : Root P (label y)
  same : Y₀.Q = W.Q
  b : Poly
  f : Poly
  g : Poly
  d : Poly
  bn : b ≠ 0
  gluing : b*(f*W.N-g*Y₀.N) = W.Q*d
namespace Link
variable {U : Root P (label z)} {T : Root P (label y)}
def join (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) : Link P z y where
  W := U
  Y₀ := T
  same := hs
  b := Sheet.lift B
  f := Sheet.lift (F y)
  g := Sheet.lift (F z)
  d := Sheet.lift (F z)*datum B V w y - Sheet.lift (F y)*datum B V w z
  bn := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  gluing := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero U.r_ne T.r_ne) U.q_ne)
    unfold wedge rawTip rawLead at hw
    rw [← U.low,← T.low,← U.lead,← T.lead,hs] at hw
    linear_combination hw
variable (J : Link P z y)
def drift (u v : Poly) := J.d + J.b*(J.f*u-J.g*v)
def up (u : Poly) := J.f*J.W.adjust u
def down (v : Poly) := J.g*J.Y₀.adjust v
theorem agree (u v : Poly) : J.b*(J.up u-J.down v) = J.W.Q*J.drift u v := by
  unfold drift up down Root.adjust
  rw [J.same]
  linear_combination J.gluing
def near (A : Frame) (z : K) : Poly := Polynomial.C (A.c (label z))
def At (A : Frame) : Prop :=
  Polynomial.X - Polynomial.C A.α ∣ J.drift (near A z) (near A y)
theorem at_join (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (i : I) :
    (join h hs hw).At (frame r B V F w i) := by
  unfold At drift near
  dsimp only [join]
  have hh := dvd_sub (dvd_mul_of_dvd_right (touching h y i) (Sheet.lift (F z)))
    (dvd_mul_of_dvd_right (touching h z i) (Sheet.lift (F y)))
  convert hh using 1
  ring
theorem base_at (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (i : I) :
    IsCoprime (Polynomial.X-Polynomial.C (frame r B V F w i).α) (join h hs hw).b :=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun hd => lift_clean h.sites i (Polynomial.dvd_iff_isRoot.mp hd)
structure Size (a b : ℕ) : Prop where
  base : J.b.natDegree = b
  up : J.f.natDegree ≤ a
  down : J.g.natDegree ≤ a
  bias : J.d.natDegree ≤ b+a
theorem join_size (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hz : z ∈ t) (hy : y ∈ t) :
    (join h hs hw).Size a B.natDegree := by
  have hd (z : K) : (datum B V w z).natDegree ≤ B.natDegree := by
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [lift_degree]
    exact (Polynomial.natDegree_mod_lt V (Nat.ne_of_gt h.width)).le
  have hf (z : K) (ht : z ∈ t) : (Sheet.lift (F z)).natDegree ≤ a := by
    rw [lift_degree,h.height z ht]
  refine ⟨lift_degree _,hf y hy,hf z hz,?_⟩
  rw [add_comm]
  exact (Polynomial.natDegree_sub_le ..).trans (max_le
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf z hz) (hd y)))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf y hy) (hd z))))
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedForm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
def blend (u v : Poly) :=
  (J.W.R*J.up u)*(J.Y₀.R*J.up u) + (J.W.R*J.up u)*(J.Y₀.R*J.down v) +
    (J.W.R*J.down v)*(J.Y₀.R*J.down v)
def form (u v : Poly) :=
  6*J.b*(J.f^3*(J.Y₀.R*J.Y₀.Q)*sample u (label z) (slope P) -
    J.g^3*(J.W.R*J.W.Q)*sample v (label y) (slope P)) -
  6*J.b*(J.f^2*(J.Y₀.R*J.up u)*sample u (label z) (mixed P) -
    J.g^2*(J.W.R*J.down v)*sample v (label y) (mixed P)) +
  2*J.drift u v*J.blend u v
def phase := J.b*(J.f^3*J.Y₀.R*J.W.I₀ - J.g^3*J.W.R*J.Y₀.I₀)
theorem compare (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.W.Q*J.form u v = J.phase := by
  unfold form phase blend
  rw [J.W.identity hu hv u,J.Y₀.identity hu hv v,J.same]
  have he := J.agree u v
  have h := congrArg (fun t => 2*J.W.R*J.Y₀.R*(J.up u^2 + J.up u*J.down v + J.down v^2)*t) he
  dsimp only [up,down] at h ⊢
  linear_combination -h
theorem offset (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.form 0 0 = J.form u v := by
  apply mul_left_cancel₀ J.W.q_ne
  rw [J.compare hu hv,J.compare hu hv]
theorem phase_of_form (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.form 0 0 = 0) :
    J.f^3*J.Y₀.R*J.W.I₀ = J.g^3*J.W.R*J.Y₀.I₀ := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show J.phase = 0 by rw [← J.compare hu hv 0 0,h,mul_zero])).resolve_left J.bn
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedTerms -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
theorem up_zero : J.up 0 = J.f*J.W.N := by rw [up,Root.adjust,mul_zero,add_zero]
theorem down_zero : J.down 0 = J.g*J.Y₀.N := by rw [down,Root.adjust,mul_zero,add_zero]
theorem drift_zero : J.drift 0 0 = J.d := by rw [drift,mul_zero,mul_zero,sub_zero,mul_zero,add_zero]
variable {J}
theorem deg_mul {A B : Poly} {n m : ℕ} (ha : A.natDegree ≤ n)
    (hb : B.natDegree ≤ m) : (A*B).natDegree ≤ n+m :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
theorem deg_both {A B : Poly} {n : ℕ} (ha : A.natDegree ≤ n)
    (hb : B.natDegree ≤ n) : (A-B).natDegree ≤ n :=
  (Polynomial.natDegree_sub_le ..).trans (max_le ha hb)
theorem deg_more {A B : Poly} {n : ℕ} (ha : A.natDegree ≤ n)
    (hb : B.natDegree ≤ n) : (A+B).natDegree ≤ n :=
  Polynomial.natDegree_add_le_of_degree_le ha hb
theorem deg_pow {A : Poly} {n : ℕ} (ha : A.natDegree ≤ n)
    (m : ℕ) : (A^m).natDegree ≤ m*n := by
  rw [Polynomial.natDegree_pow]
  exact Nat.mul_le_mul_left _ ha
theorem deg_cross {M N R : Poly} (h : J.Size a b)
    (hm : (R*J.W.Q).natDegree ≤ ht P-4*d₀)
    (hn : (R*N).natDegree ≤ a+(d₀+(ht P-4*d₀)))
    (he : J.b*(M-N) = J.W.Q*J.d ∨ J.b*(N-M) = J.W.Q*J.d) :
    (R*M).natDegree ≤ a+(d₀+(ht P-4*d₀)) := by
  by_cases h₀ : R*M = 0
  · rw [h₀,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hh : (J.b*(R*M)).natDegree ≤ b+(a+(d₀+(ht P-4*d₀))) := by
    have hd := (deg_mul hm h.bias).trans
      (show ht P-4*d₀+(b+a) ≤ b+(a+(d₀+(ht P-4*d₀))) by omega)
    have hs := deg_mul h.base.le hn
    rcases he with he|he
    · rw [show J.b*(R*M) = J.b*(R*N) + (R*J.W.Q)*J.d by linear_combination R*he]
      exact deg_more hs hd
    · rw [show J.b*(R*M) = J.b*(R*N) - (R*J.W.Q)*J.d by linear_combination -R*he]
      exact deg_both hs hd
  rw [Polynomial.natDegree_mul J.bn h₀,h.base] at hh
  omega
theorem terms (h : J.Size a b) :
    let n := a+(d₀+(ht P-4*d₀))
    (J.W.R*J.up 0).natDegree ≤ n ∧ (J.Y₀.R*J.down 0).natDegree ≤ n ∧
      (J.Y₀.R*J.up 0).natDegree ≤ n ∧ (J.W.R*J.down 0).natDegree ≤ n := by
  have h₁ : (J.W.R*J.up 0).natDegree ≤ a+(d₀+(ht P-4*d₀)) := by
    rw [J.up_zero,mul_left_comm]
    exact deg_mul h.up (Polynomial.natDegree_mul_le.trans J.W.degN)
  have h₂ : (J.Y₀.R*J.down 0).natDegree ≤ a+(d₀+(ht P-4*d₀)) := by
    rw [J.down_zero,mul_left_comm]
    exact deg_mul h.down (Polynomial.natDegree_mul_le.trans J.Y₀.degN)
  have he := J.agree 0 0
  rw [J.drift_zero] at he
  have had : (J.Y₀.R*J.W.Q).natDegree ≤ ht P-4*d₀ := by
    rw [← J.same]
    exact Polynomial.natDegree_mul_le.trans J.Y₀.degQ
  exact ⟨h₁,h₂,deg_cross h had h₂ (Or.inl he),
    deg_cross h (Polynomial.natDegree_mul_le.trans J.W.degQ) h₁ (Or.inr he)⟩
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedHeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J}
theorem coeff_slope (h : 4*d₀ ≤ ht P) (z : L) :
    (sample 0 z (slope P)).natDegree ≤ 3*d₀+(ht P-4*d₀) :=
  (sample_degree (f := 0) (by simp) _ _).trans
    ((ht_partial 1 (Or.inr rfl) P).trans (by omega))
theorem coeff_mixed (h : 4*d₀ ≤ ht P) (z : L) :
    (sample 0 z (mixed P)).natDegree ≤ 2*d₀+(ht P-4*d₀) :=
  (sample_degree (f := 0) (by simp) _ _).trans ((mixed_ht P).trans (by omega))
theorem form_degree (h : J.Size a b) (hh : 4*d₀ ≤ ht P) :
    (J.form 0 0).natDegree ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b := by
  have h₆ : ((6 : Poly)*J.b).natDegree ≤ b :=
    (deg_mul (show (6 : Poly).natDegree ≤ 0 by simp) h.base.le).trans (by omega)
  have h₂ : ((2 : Poly)*J.drift 0 0).natDegree ≤ b+a := by
    rw [J.drift_zero]
    exact (deg_mul (show (2 : Poly).natDegree ≤ 0 by simp) h.bias).trans (by omega)
  obtain ⟨h₁,h₃,h₄,h₅⟩ := terms h
  unfold form blend
  apply deg_more
  · apply deg_both
    · exact (deg_mul h₆ (deg_both
        (deg_mul (deg_mul (deg_pow h.up 3) (Polynomial.natDegree_mul_le.trans J.Y₀.degQ))
          (coeff_slope hh (label z)))
        (deg_mul (deg_mul (deg_pow h.down 3) (Polynomial.natDegree_mul_le.trans J.W.degQ))
          (coeff_slope hh (label y))))).trans (by omega)
    · exact (deg_mul h₆ (deg_both
        (deg_mul (deg_mul (deg_pow h.up 2) h₄) (coeff_mixed hh (label z)))
        (deg_mul (deg_mul (deg_pow h.down 2) h₅) (coeff_mixed hh (label y))))).trans (by omega)
  · exact (deg_mul h₂ (deg_more (deg_more (deg_mul h₁ h₄)
      (deg_mul h₁ h₃)) (deg_mul h₅ h₃))).trans (by omega)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} {A : Frame} {n s r m : ℕ}
abbrev knot (A : Frame) := Polynomial.X - Polynomial.C A.α
theorem product {d Q R : Poly} (hq : d^n ∣ Q) (hr : d^r ∣ R) : d^(n+r) ∣ Q*R := by
  rw [pow_add]
  exact mul_dvd_mul hq hr
theorem transferred {d R u v : Poly} (hb : IsCoprime d J.b)
    (hu : d^s ∣ R*J.up u ∨ d^s ∣ R*J.down v)
    (hr : d^r ∣ R) (hd : d ∣ J.drift u v) (hs : s ≤ r+1) :
    d^s ∣ R*J.up u ∧ d^s ∣ R*J.down v := by
  have hh : d^s ∣ R*J.up u - R*J.down v := by
    apply hb.pow_left.dvd_of_dvd_mul_left
    rw [← mul_sub,mul_left_comm,J.agree,← mul_assoc]
    exact (pow_dvd_pow _ hs).trans (product (dvd_mul_of_dvd_left hr _)
      (show d^1 ∣ _ by rwa [pow_one]))
  rcases hu with hu|hu
  · exact ⟨hu,(dvd_sub_right hu).mp hh⟩
  · exact ⟨(dvd_sub_left hu).mp hh,hu⟩
theorem local_terms (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R) (hs : s ≤ r+1) :
    let u := near A z
    let v := near A y
    knot A^s ∣ J.W.R*J.up u ∧ knot A^s ∣ J.Y₀.R*J.down v ∧
      knot A^s ∣ J.Y₀.R*J.up u ∧ knot A^s ∣ J.W.R*J.down v := by
  have h₁ : knot A^s ∣ J.W.R*J.up (near A z) := by
    rw [up,mul_left_comm]
    exact dvd_mul_of_dvd_right (J.W.cross A hu hv ht) _
  have h₂ : knot A^s ∣ J.Y₀.R*J.down (near A y) := by
    rw [down,mul_left_comm]
    exact dvd_mul_of_dvd_right (J.Y₀.cross A hu hv ht) _
  exact ⟨h₁,h₂,(transferred hb (Or.inr h₂) hr' hat hs).1,
    (transferred hb (Or.inl h₁) hr hat hs).2⟩
theorem local_bound (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^(n+1+1) ∣ A.shift P) (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R) (hs : s ≤ r+1)
    (hm : m ≤ r+(n+1)) (hm' : m ≤ s+n) (hm'' : m ≤ 1+(s+s)) :
    knot A^m ∣ J.form 0 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := local_terms hat hb hu hv ht hr hr' hs
  have h₅ (z : K) : knot A^(n+1) ∣ sample (near A z) (label z) (slope P) :=
    A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
  have h₆ (z : K) : knot A^n ∣ sample (near A z) (label z) (mixed P) :=
    A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
  rw [J.offset hu hv (near A z) (near A y),form,blend]
  apply dvd_add
  · apply dvd_sub
    · refine (pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
      · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr' _) _) (h₅ z)
      · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr _) _) (h₅ y)
    · refine (pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
      · exact product (dvd_mul_of_dvd_right h₃ _) (h₆ z)
      · exact product (dvd_mul_of_dvd_right h₄ _) (h₆ y)
  · exact (pow_dvd_pow _ hm'').trans (product
      (by rw [pow_one]; exact dvd_mul_of_dvd_right hat _)
      (dvd_add (dvd_add (product h₁ h₃) (product h₁ h₂)) (product h₄ h₂)))
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedIndex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J}
theorem index {A : I → Frame} {q : I → ℕ} (hh : Exact A P q)
    (ha : Function.Injective fun i => (A i).α) (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.Size a b) (hat : ∀ i, J.At (A i)) (hb : ∀ i, IsCoprime (knot (A i)) J.b)
    (hn : J.form 0 0 ≠ 0) :
    2*cnt q 3+cnt q 4+2*cnt q 5 ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b := by
  unfold cnt
  rw [← Root.unit_sum]
  refine (divisibility_bound ha hn _ ?_).trans (form_degree h (quartic_ht hu))
  intro i
  have h₀ (h₄ : 4 ≤ q i) := (pow_dvd_pow _ h₄).trans (hh.vanish i)
  have h₁ (h₄ : 4 ≤ q i) : knot (A i)^1 ∣ J.W.R := by
    rw [pow_one]; exact J.W.trace₄ (A i) hu.le hv (h₀ h₄)
  have h₂ (h₄ : 4 ≤ q i) : knot (A i)^1 ∣ J.Y₀.R := by
    rw [pow_one]; exact J.Y₀.trace₄ (A i) hu.le hv (h₀ h₄)
  by_cases h₅ : 5 ≤ q i
  · have he : Root.units (q i) = 5 := by unfold Root.units; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₅).trans (hh.vanish i)
    rw [he]
    exact local_bound (n := 3) (hat i) (hb i) hu.le hv ht ((A i).tip_dvd₅ hv ht)
      (h₁ (by omega)) (h₂ (by omega)) (by decide) (by decide) (by decide) (by decide)
  by_cases h₄ : 4 ≤ q i
  · have he : Root.units (q i) = 3 := by unfold Root.units; split_ifs <;> omega
    rw [he]
    exact local_bound (n := 2) (hat i) (hb i) hu.le hv (h₀ h₄)
      ((A i).tip_dvd₃ hv ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (h₀ h₄)))
      (h₁ h₄) (h₂ h₄) (by decide) (by decide) (by decide) (by decide)
  by_cases h₃ : 3 ≤ q i
  · have he : Root.units (q i) = 2 := by unfold Root.units; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₃).trans (hh.vanish i)
    rw [he]
    exact local_bound (n := 1) (r := 0) (hat i) (hb i) hu.le hv ht
      ((A i).tip_dvd₃ hv ht) (by rw [pow_zero]; exact one_dvd _)
      (by rw [pow_zero]; exact one_dvd _) (by decide) (by decide) (by decide) (by decide)
  · have he : Root.units (q i) = 0 := by unfold Root.units; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedPlan -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionShared : Stage := ⟨⟨100,24,73,86,169,80,0,262144,2225,123950,2052,109720,50525,179300,46072,1428,1404,163048⟩,2,30,175,3125,2832,51,11625,8424⟩
theorem motionShared_safe : motionShared.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionShared_match : motionShared.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionShared_valid {a b m n j t x h : ℕ} (ha : a ≤ 21100)
    (hb : a+931 ≤ b) (hb' : b ≤ a+5349)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (ht : t+j=n) (hx : n+b ≤ x)
    (ho : d₀+3*x < m+j+n+n) (hi : 2*m+n+2*j ≤ 3*d₀+2*x+3*a+b)
    (hh : motionShared.m*target+motionShared.u*j+motionShared.l*t+motionShared.k*a ≤
      h+motionShared.u*motionShared.μ+motionShared.l*motionShared.ν) :
    motionShared.Accounts a m n j t x h := by
  simp only [Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionShared] at *
  have hz : 131071*100+x-h-131071 = 0 := by omega
  rw [hz]
  by_cases hc : 131071*100+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc]
    exact ⟨by omega, by linarith, by linarith⟩
  · have hd : (131071*100+x-h)+h = 131071*100+x := Nat.sub_add_cancel (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
variable {f : Decoders}
open Miss.Stage
theorem price (h : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact (frame r B V F w) P q) (hp : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (ht : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hn : cnt q 4 + B.natDegree ≤ Pressure.ht P-4*d₀)
    (hr : 2*cnt q 3+cnt q 4+2*cnt q 5 ≤ 3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree) :
    Γ.card ≤ 339972*E := by
  have ha : a ≤ 21100 := by have := h.lower; have := h.cap; omega
  have hm := Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
  have hj : cnt q 5 ≤ cnt q 4 := by have := Miss.count_four q; omega
  exact motionShared.price motionShared_safe motionShared_match h ho hΓ hg hi hu hv hh hp he hE
    hq (cnt_le q 5) hm (motionShared_valid ha h.lower h.upper (cnt_le q 3) (cnt_le q 4) hj
      (Miss.count_four q) hn ht hr (motionShared.lower_bound q a))
theorem compatible (h : Input r g t B V F a w)
    (hh : Exact (frame r B V F w) P q) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (hc : ¬2*cnt q 3+cnt q 4+2*cnt q 5 ≤ 3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree)
    (hw : wedge B V F w P z y = 0) (hz : z ∈ t) (hy : y ∈ t)
    (U : Root P (label z)) (T : Root P (label y)) (hs : T.Q = U.Q) :
    (Link.join h hs hw).form 0 0 = 0 := by
  by_contra hn
  exact hc (Link.index hh hg.injective hu hv (Link.join_size h hs hw hz hy)
    (Link.at_join h hs hw) (Link.base_at h hs hw) hn)
end Shared
end Axis
end Pressure
end Quartz71
end
end
end VolumeSky073

section VolumeSky074
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
open Forced
variable {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem prelarge (hg : GridData A f Γ) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 100*E ∧
      ∀ z ∈ Δ, sample 0 (label z) (crown P) ≠ 0 ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  let Q := crown P * tip P
  let Δ := Γ.filter fun z => ¬ sample (f z) (label z) Q = 0
  let Ω := Γ.filter fun z => sample (f z) (label z) Q = 0
  have hs : Ω ⊆ Γ := filter_subset ..
  have hsize : Ω.card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  have ht : tip P ≠ 0 := fun hz => crown_ne hb (by rw [crown,hz,map_zero])
  have h₀ : degreeOf 0 Q ≤ 2 := by
    refine (degreeOf_mul_le ..).trans ?_
    have hh := (degree0 _).trans (crown_fixed hu).le
    have h₁ := tip_exact hu hb
    omega
  have h₁ : degreeOf 1 Q = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_mul_le ..).trans ?_
    have hh := (degree1 _).trans (crown_fixed hu).le
    rw [tip_low hv]
    omega
  have h₂ : degreeOf 3 Q ≤ 2*E := by
    have hh := crown_seed P
    have hn : degreeOf 3 (tip P) ≤ E := (degreeOf_pderiv_le ..).trans
      ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans he))
    exact (degreeOf_mul_le ..).trans (by omega)
  have hc := hg.values hs (mul_ne_zero (crown_ne hb) ht) h₁ h₀ h₂
    (by decide) (by decide) (fun _ h => (mem_filter.mp h).2)
  refine ⟨Δ,filter_subset ..,by omega,?_⟩
  intro z hz
  have ha := (mem_filter.mp hz).2
  change sample (f z) (label z) (crown P * tip P) ≠ 0 at ha
  rw [map_mul,sample_fixed (crown_fixed hu) (f z) 0] at ha
  exact ⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
theorem keep (D : Standard P) (hg : GridData A f Γ)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P ≤ E)
    (hE : 2130706434 ≤ E) (hx : ht P-4*d₀ ≤ 305835) :
    ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card + 500*E ∧
      ∀ z ∈ Δ, D.regular z ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  obtain ⟨Λ,hΛ,hs,hg'⟩ := prelarge hg hu hv hb he hE
  let Δ := Λ.filter fun z => IsRelPrime D.Q (D.N (label z))
  have ht : Δ.card+(Λ.filter fun z => ¬IsRelPrime D.Q (D.N (label z))).card = Λ.card :=
    card_filter_add_card_filter_not _
  have he' := (D.thin Λ).trans D.degQ
  refine ⟨Δ,Subset.trans (filter_subset ..) hΛ,by omega,?_⟩
  intro z hz
  obtain ⟨hz,hd⟩ := mem_filter.mp hz
  exact ⟨⟨hd,(hg' z hz).1⟩,(hg' z hz).2⟩
theorem chosen (D : Standard P) (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hf : Solves f Γ P)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hc : 205733*1476+2052*min (Pressure.ht P-4*d₀) 273050 <
      cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
    (hx : cnt q 4 ≤ Pressure.ht P-4*d₀) (hm : Frequent A f Γ q E) :
    ∃ (z : K) (_ : z ∈ Γ) (W : Root P (label z)),
      W.Q = D.Q ∧ W.N = D.N (label z) ∧ W.I₀ ≠ 0 ∧ W.flow ≠ 0 ∧ sample (f z) (label z) (tip P) ≠ 0 := by
  have hlim : Pressure.ht P-4*d₀ ≤ 305835 := by
    have ht₁ := cnt_le q 3
    have ht₂ := cnt_le q 4
    have ht₃ := cnt_le q 5
    unfold sites d₀ at *
    omega
  obtain ⟨Δ,hΔ,hsize,hlarge⟩ := keep D hg hu.le hv.le hb
    (by omega : degreeOf 3 P ≤ E) hE hlim
  obtain ⟨i,h₄,hm⟩ := hm Δ hΔ hsize
  have hd := (pow_dvd_pow _ h₄).trans (hh.vanish i)
  have hr := Flank.ready hi hu.le hv hd
  obtain ⟨z,hz,hmiss,hline⟩ := line_at P hu.le he (fun z hz => hf z (hΔ hz)) i hr hm
  obtain ⟨hcrown,htip⟩ := hlarge z hz
  obtain ⟨W,hQ,hN⟩ := D.get_root hcrown
  have hflow : W.flow ≠ 0 := fun h0 => htip (W.same hu.le hv.le hlim hd hr h0
    (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
  refine ⟨z,hΔ hz,W,hQ,hN,?_,hflow,htip⟩
  intro h0
  have hn : sample 0 (label z) (erase P (negBias P)) ≠ 0 := by
    intro hn
    exact hflow (by rw [Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedFinish -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
def EqualMoments (h : Input r g t B V F a w) (P : Panel) : Prop :=
  ∀ {z y : K} (hz : z ∈ t) (hy : y ∈ t) (hw : wedge B V F w P z y = 0)
    (U : Root P (label z)) (T : Root P (label y)) (hs : T.Q = U.Q),
      (Link.join h hs hw).form 0 0 = 0
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
def tangent (u v : Poly) :=
  J.b*(J.f^2*J.Y₀.R*(2*sample u (label z) (mixed P)) -
    J.g^2*J.W.R*(2*sample v (label y) (mixed P))) -
  J.drift u v*((J.W.R*J.up u)*J.Y₀.R + (J.Y₀.R*J.down v)*J.W.R)
def central (W : Root P (label z)) :=
  2*W.Q*sample 0 (label z) (mixed P) - W.R*W.N^2
theorem central_eq (W : Root P (label z)) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (u : Poly) :
    central W = 2*W.Q*sample u (label z) (mixed P) - W.R*(W.adjust u)^2 := by
  unfold central Root.adjust
  linear_combination -W.Q*(W.mixed_eq hu hv u)
def other := J.b*(J.f^2*J.Y₀.R*(central J.W) - J.g^2*J.W.R*(central J.Y₀))
theorem other_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.W.Q * J.tangent u v = J.other := by
  unfold other tangent
  rw [central_eq J.W hu hv u,central_eq J.Y₀ hu hv v,J.same]
  have he := J.agree u v
  have h := congrArg (fun t => J.W.R*J.Y₀.R*(J.up u + J.down v)*t) he
  dsimp only [up,down] at h ⊢
  linear_combination h
theorem tangent_at (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.tangent 0 0 = J.tangent u v := by
  apply mul_left_cancel₀ J.W.q_ne
  rw [J.other_eq hu hv,J.other_eq hu hv]
def initial (u v : Poly) :=
  6*J.b*(J.f^3*J.Y₀.R*sample u (label z) (slope P) -
    J.g^3*J.W.R*sample v (label y) (slope P)) -
  6*J.drift u v*J.g^2*J.W.R*sample v (label y) (mixed P)
theorem expanded (u v : Poly) :
    J.b*(J.form u v + 3*J.up u*J.tangent u v) =
      J.W.Q*(J.b*J.initial u v -
        J.drift u v^2*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v)) := by
  unfold form tangent blend initial
  rw [J.same]
  linear_combination (-6*J.b*J.g^2*J.W.R*sample v (label y) (mixed P) -
    J.drift u v*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v))*(J.agree u v)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedDen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
structure Balance where
  Z₀ : Poly
  T : Poly
  divisor : J.b*Z₀ = J.W.R*J.Y₀.R
  first : J.W.Q*T = 3*J.f*J.tangent 0 0
  second : ∀ u v, J.W.adjust u*T =
    J.initial u v - J.drift u v^2*Z₀*(J.up u+2*J.down v)
theorem balance (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.form 0 0 = 0) (hd : J.b ∣ J.W.R*J.Y₀.R) :
    Nonempty J.Balance := by
  obtain ⟨Z₀,hz⟩ := hd
  have hc (u v : Poly) : J.W.adjust u*(3*J.f*J.tangent 0 0) =
      J.W.Q*(J.initial u v - J.drift u v^2*Z₀*(J.up u+2*J.down v)) := by
    apply mul_left_cancel₀ J.bn
    have hv' := J.expanded u v
    rw [← J.offset hu hv,← J.tangent_at hu hv,h,hz] at hv'
    unfold up at *
    linear_combination hv'
  have hd : J.W.Q ∣ 3*J.f*J.tangent 0 0 := by
    have he := hc 0 0
    rw [Root.adjust,mul_zero,add_zero] at he
    exact (isRelPrime_iff_isCoprime.mp J.W.primitive).dvd_of_dvd_mul_left
      (he.symm ▸ dvd_mul_right _ _)
  obtain ⟨T,ht⟩ := hd
  refine ⟨⟨Z₀,T,hz.symm,ht.symm,?_⟩⟩
  intro u v
  apply mul_left_cancel₀ J.W.q_ne
  rw [mul_left_comm,← ht,hc]
theorem three_ne : (3 : Poly) ≠ 0 := by
  have hs : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
  exact Polynomial.C_ne_zero.mpr hs
theorem Balance.nonzero {J : Link P z y} (K₀ : J.Balance)
    (hf : J.f ≠ 0) (ht : J.tangent 0 0 ≠ 0) : K₀.T ≠ 0 := by
  have hh := mul_ne_zero (mul_ne_zero three_ne hf) ht
  rw [← K₀.first] at hh
  exact right_ne_zero_of_mul hh
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedRadius -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
def radius (W : Root P (label z)) := max W.Q.natDegree (W.N.natDegree-d₀)
theorem radius_le (W : Root P (label z)) :
    W.R.natDegree + radius W ≤ ht P-4*d₀ := by
  have h₁ := W.degQ
  have h₂ := W.degN
  unfold radius
  omega
theorem radius_eq (W : Root P (label z)) :
    W.N.natDegree ≤ d₀ + radius W ∧ W.Q.natDegree ≤ radius W := by
  unfold radius
  omega
theorem radius_right (h : J.Size a b) (hf : J.f ≠ 0) (he : J.f.natDegree = a) :
    J.Y₀.R.natDegree + radius J.W ≤ ht P-4*d₀ := by
  have h₁ := J.Y₀.degQ
  rw [J.same] at h₁
  unfold radius
  by_cases hn : J.W.N = 0
  · rw [hn,Polynomial.natDegree_zero]
    omega
  have h₂ := (terms h).2.2.1
  rw [J.up_zero,Polynomial.natDegree_mul J.Y₀.r_ne (mul_ne_zero hf hn),
    Polynomial.natDegree_mul hf hn,he] at h₂
  omega
theorem tangent_deg (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.tangent 0 0).natDegree ≤ 2*d₀+2*(ht P-4*d₀)+2*a+b-u := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  obtain ⟨h₁,h₃,_,_⟩ := terms h
  unfold tangent
  rw [J.drift_zero]
  apply deg_both
  · exact (deg_mul h.base.le (deg_both
      (deg_mul (deg_mul (deg_pow h.up 2) hv) (deg_mul h₂ (coeff_mixed hh (label z))))
      (deg_mul (deg_mul (deg_pow h.down 2) hu) (deg_mul h₂ (coeff_mixed hh (label y)))))).trans
        (by omega)
  · exact (deg_mul h.bias (deg_more (deg_mul h₁ hv) (deg_mul h₃ hu))).trans (by omega)
theorem initial_deg (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.initial 0 0).natDegree ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b-u := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  unfold initial
  rw [J.drift_zero]
  apply deg_both
  · exact (deg_mul (deg_mul h₆ h.base.le) (deg_both
      (deg_mul (deg_mul (deg_pow h.up 3) hv) (coeff_slope hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 3) hu) (coeff_slope hh (label y))))).trans
        (by omega)
  · exact (deg_mul (deg_mul (deg_mul (deg_mul h₆ h.bias) (deg_pow h.down 2)) hu)
      (coeff_mixed hh (label y))).trans (by omega)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
theorem Balance.alt (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hs : J.Y₀.R.natDegree + u ≤ ht P-4*d₀)
    (hr : J.W.R.natDegree + u ≤ ht P-4*d₀) :
    (J.W.N*C₀.T).natDegree ≤ 3*d₀+2*(ht P-4*d₀)+3*a+b-u := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hu : J.W.R.natDegree ≤ ht P-4*d₀-u := by omega
  have hv : J.Y₀.R.natDegree ≤ ht P-4*d₀-u := by omega
  obtain ⟨h₁,h₃,_,_⟩ := terms h
  have he := C₀.second 0 0
  rw [Root.adjust,mul_zero,add_zero,J.drift_zero,mul_assoc] at he
  rw [he]
  apply deg_both (initial_deg h hh hs hr)
  by_cases hz : C₀.Z₀*(J.up 0+2*J.down 0) = 0
  · rw [hz,mul_zero,Polynomial.natDegree_zero]
    omega
  have hd : (J.b*(C₀.Z₀*(J.up 0+2*J.down 0))).natDegree ≤
      (a+(d₀+(ht P-4*d₀)))+(ht P-4*d₀-u) := by
    rw [← mul_assoc,C₀.divisor,
      show (J.W.R*J.Y₀.R)*(J.up 0+2*J.down 0) =
        (J.W.R*J.up 0)*J.Y₀.R + 2*((J.Y₀.R*J.down 0)*J.W.R) by ring]
    exact deg_more (deg_mul h₁ hv) ((deg_mul h₂ (deg_mul h₃ hu)).trans (by omega))
  rw [Polynomial.natDegree_mul J.bn hz,h.base] at hd
  exact (deg_mul (deg_pow h.bias 2) (le_refl _)).trans (by unfold d₀ at *; omega)
theorem Balance.bound (h : J.Size a b) (hh : 4*d₀ ≤ ht P)
    (hf : J.f ≠ 0) (he : J.f.natDegree = a) (hT : C₀.T ≠ 0) :
    C₀.T.natDegree + 2*radius J.W ≤ 2*d₀+2*(ht P-4*d₀)+3*a+b := by
  have hs := radius_right h hf he
  have hr := radius_le J.W
  have h₃ : (3 : Poly).natDegree ≤ 0 := by simp
  have h₁ := deg_mul (deg_mul h₃ h.up) (tangent_deg h hh hs hr)
  rw [← C₀.first,Polynomial.natDegree_mul J.W.q_ne hT] at h₁
  have h₂ := C₀.alt h hh hs hr
  unfold radius at *
  by_cases hn : J.W.N = 0
  · rw [hn,Polynomial.natDegree_zero] at *
    omega
  rw [Polynomial.natDegree_mul hn hT] at h₂
  omega
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedBias -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable (W : Root P (label z))
def cleared (Q : Panel) : Poly :=
  ∑ d ∈ Q.support, Polynomial.C (Q.coeff d)*(-W.N)^(d 0)*Polynomial.X^(d 2)*
    Polynomial.C (label z)^(d 3)*W.Q^(4-d 0)
theorem clear_factor {Q : Panel}
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) :
    sample 0 (label z) (erase P Q) = W.R^4*cleared W Q := by
  unfold erase Map2.lift cleared
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := degreeOf_le_iff.mp h₀ _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
  have hh : sample 0 (label z) (stem P) = W.R*(-W.N) := by
    rw [stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
    rfl
  rw [erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,← W.lead,
    mul_pow,mul_pow,show W.R^4=W.R^(d 0)*W.R^(4-d 0) by rw [← pow_add,Nat.add_sub_of_le hx]]
  simp only [sample,insert_C,insert_X,insert_Z]
  ring
theorem clear_degree {Q : Panel}
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) :
    (cleared W Q).natDegree ≤ ht Q + 4*radius W := by
  unfold cleared
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hx := degreeOf_le_iff.mp h₀ _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
  have he := height_index hd
  rw [grade,hz,add_zero] at he
  have hN := (radius_eq W).1
  have hQ := (radius_eq W).2
  have hn : (-W.N).natDegree ≤ d₀+radius W := by rwa [Polynomial.natDegree_neg]
  have h := deg_mul (deg_mul (deg_mul
    ((Polynomial.natDegree_C_mul_le (Q.coeff d) _).trans (deg_pow hn (d 0)))
    (Polynomial.natDegree_X_pow (R := L) (d 2)).le)
    (deg_pow (Polynomial.natDegree_C (label z)).le (d 3))) (deg_pow hQ (4-d 0))
  refine h.trans ?_
  rw [Nat.mul_add,Nat.mul_zero,add_zero,Nat.mul_comm (d 0) d₀]
  have hi : d 0 * radius W + (4-d 0)*radius W = 4*radius W := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hx]
  omega
def force := W.I₀ * W.velocity - 6 * cleared W (negBias P)
theorem force_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    W.flow = W.R^4 * force W := by
  rw [Root.flow,clear_factor W ((bias_degree (by decide) P).trans ((degree0 _).trans hu))
    (bias_low hv),force]
  ring
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedForce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable (W : Root P (label z))
theorem force_degree (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) :
    (force W).natDegree ≤ 4*d₀+(ht P-4*d₀)+4*radius W := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hN := (radius_eq W).1
  have hQ := (radius_eq W).2
  have hR := radius_le W
  have hh := quartic_ht hu
  have hI : W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*radius W := by
    unfold Root.I₀
    apply deg_more
    · exact deg_both
        ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label z))).trans (by omega))
        ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label z))).trans (by omega))
    · exact (deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
  have hV : W.velocity.natDegree ≤ d₀+2*radius W := by
    unfold Root.velocity
    apply deg_both
    · exact (deg_mul hN ((Polynomial.natDegree_derivative_le W.Q).trans
        ((Nat.sub_le ..).trans hQ))).trans (by omega)
    · exact (deg_mul hQ ((Polynomial.natDegree_derivative_le W.N).trans
        ((Nat.sub_le ..).trans hN))).trans (by omega)
  have hb := clear_degree W ((bias_degree (by decide) P).trans ((degree0 _).trans hu.le)) (bias_low hv)
  have hx := neg_weight P (by omega)
  exact deg_both ((deg_mul hI hV).trans (by omega)) ((deg_mul h₆ hb).trans (by omega))
theorem fourth_order {f : Poly} (hf : f ≠ 0) (s : L) :
    (f^4).rootMultiplicity s = 4 * f.rootMultiplicity s := by
  rw [show f^4=(f*f)*(f*f) by ring]
  have hh := mul_ne_zero hf hf
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hh hh),
    Polynomial.rootMultiplicity_mul hh]
  omega
theorem force_good (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    {A : Frame} {n : ℕ} (hg : W.Good A) (ht : xVar^n ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ force W := by
  by_cases hn : force W = 0
  · rw [hn]; exact dvd_zero _
  have hd := W.flow_good A hu hv hg ht (Polynomial.pow_rootMultiplicity_dvd W.R A.α)
  have hs := mul_ne_zero (pow_ne_zero 4 W.r_ne) hn
  rw [force_eq W hu hv,← Polynomial.le_rootMultiplicity_iff hs,
    Polynomial.rootMultiplicity_mul hs,fourth_order W.r_ne] at hd
  rw [← Polynomial.le_rootMultiplicity_iff hn]
  omega
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
variable {A : Frame} {n s r m : ℕ}
theorem Balance.good (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hg : J.W.Good A)
    (hq : xVar^(n+1+1) ∣ A.shift P) (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R) (hs : s ≤ r+1)
    (hm : m ≤ r+n) (hm' : m ≤ 1+(s+r)) :
    knot A^m ∣ C₀.T := by
  obtain ⟨h₁,h₂,_,_⟩ := local_terms hat hb hu hv ht hr hr' hs
  have h₆ (z : K) : knot A^n ∣ sample (near A z) (label z) (mixed P) :=
    A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
  have hc : IsCoprime (knot A) J.W.Q :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => J.W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd))
  apply hc.pow_left.dvd_of_dvd_mul_left
  rw [C₀.first,J.tangent_at hu hv (near A z) (near A y),tangent]
  apply dvd_mul_of_dvd_right
  apply dvd_sub
  · refine (pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
    · exact product (dvd_mul_of_dvd_right hr' _) (dvd_mul_of_dvd_right (h₆ z) _)
    · exact product (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (h₆ y) _)
  · exact (pow_dvd_pow _ hm').trans (product (by rw [pow_one]; exact hat)
      (dvd_add (product h₁ hr') (product h₂ hr)))
theorem back (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f) (hg : ¬J.W.Good A) : ¬J.Y₀.Good A := by
  intro hy
  have hs : knot A ∣ J.down (near A y) :=
    dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hy) _
  have ht : knot A ∣ J.up (near A z)-J.down (near A y) := by
    apply hb.dvd_of_dvd_mul_left
    rw [J.agree]
    exact dvd_mul_of_dvd_right hat _
  exact hg (Polynomial.dvd_iff_isRoot.mp (hf.dvd_of_dvd_mul_left ((dvd_sub_left hs).mp ht)))
theorem Balance.bad (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hv : degreeOf 1 P ≤ 1) (hg : ¬J.W.Good A)
    (hq : xVar^(n+1+1) ∣ A.shift P)
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R)
    (hm : m ≤ r+(n+1)) (hm' : m ≤ 2+(r+r)) :
    knot A^m ∣ C₀.T := by
  have h₅ (z : K) : knot A^(n+1) ∣ sample (near A z) (label z) (slope P) :=
    A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
  have h₆ (z : K) : knot A^n ∣ sample (near A z) (label z) (mixed P) :=
    A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
  have hc : IsCoprime (knot A) (J.W.adjust (near A z)) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => hg (Polynomial.dvd_iff_isRoot.mp hd))
  have hZ : knot A^(r+r) ∣ C₀.Z₀ := by
    apply hb.pow_left.dvd_of_dvd_mul_left
    rw [C₀.divisor]
    exact product hr hr'
  apply hc.pow_left.dvd_of_dvd_mul_left
  rw [C₀.second _ (near A y),initial]
  apply dvd_sub
  · refine (pow_dvd_pow _ hm).trans (dvd_sub ?_ ?_)
    · exact dvd_mul_of_dvd_right (dvd_sub
        (product (dvd_mul_of_dvd_right hr' _) (h₅ z))
        (product (dvd_mul_of_dvd_right hr _) (h₅ y))) _
    · rw [show r+(n+1) = 1+r+n by omega]
      have hd : knot A ^ 1 ∣ 6*J.drift (near A z) (near A y)*J.g^2 := by
        rw [pow_one]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hat _) _
      exact product (product hd hr) (h₆ y)
  · exact (pow_dvd_pow _ hm').trans
      (dvd_mul_of_dvd_left (product (pow_dvd_pow_of_dvd hat 2) hZ) _)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedJoint -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
variable {A : Frame} {n s r m : ℕ}
def Balance.joint := C₀.T^2*force J.W
theorem Balance.joint_bound (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^(n+1+1) ∣ A.shift P) (ht : xVar^s ∣ A.shift (tip P))
    (hr : knot A^r ∣ J.W.R) (hr' : knot A^r ∣ J.Y₀.R)
    (hs : s ≤ r+1) (hn : n ≤ 1+s)
    (hm : m ≤ (r+n)*2 + (n+1+1)) (hm' : m ≤ (s+(n+1))*2) :
    knot A^m ∣ C₀.joint := by
  by_cases hg : J.W.Good A
  · have hd := C₀.good hat hb hu hv hg hq ht hr hr' hs le_rfl (by omega : r+n ≤ 1+(s+r))
    exact (pow_dvd_pow _ hm).trans (product
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _) (force_good J.W hu hv hg hq))
  · have hy := back hat hb hf hg
    have hd := C₀.bad hat hb hv hg hq (J.W.irregular A hu hv ht hg) (J.Y₀.irregular A hu hv ht hy)
      le_rfl (by omega : s+(n+1) ≤ 2+(s+s))
    refine (pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_left ?_ _)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd _
def mass (n : ℕ) := (if 2 ≤ n then 2 else 0)+(if 3 ≤ n then 3 else 0)+
    (if 4 ≤ n then 3 else 0)+(if 5 ≤ n then 4 else 0)
theorem mass_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, mass (q i) = 2*(univ.filter fun i => 2 ≤ q i).card +
      3*(univ.filter fun i => 3 ≤ q i).card + 3*(univ.filter fun i => 4 ≤ q i).card +
      4*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [mass,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm 2,mul_comm 3,mul_comm 4]
theorem Balance.joint_point (hat : J.At A) (hb : IsCoprime (knot A) J.b)
    (hf : IsCoprime (knot A) J.f) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^n ∣ A.shift P) : knot A^mass n ∣ C₀.joint := by
  have h₀ (h₄ : 4 ≤ n) := (pow_dvd_pow _ h₄).trans hq
  have h₁ (h₄ : 4 ≤ n) : knot A^1 ∣ J.W.R := by
    rw [pow_one]; exact J.W.trace₄ A hu hv (h₀ h₄)
  have h₂ (h₄ : 4 ≤ n) : knot A^1 ∣ J.Y₀.R := by
    rw [pow_one]; exact J.Y₀.trace₄ A hu hv (h₀ h₄)
  by_cases h₅ : 5 ≤ n
  · have he : mass n = 12 := by unfold mass; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₅).trans hq
    rw [he]
    exact C₀.joint_bound (n := 3) hat hb hf hu hv ht (A.tip_dvd₅ hv ht)
      (h₁ (by omega)) (h₂ (by omega)) (by decide) (by decide) (by decide) (by decide)
  by_cases h₄ : 4 ≤ n
  · have he : mass n = 8 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact C₀.joint_bound (n := 2) hat hb hf hu hv (h₀ h₄)
      (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans (h₀ h₄)))
      (h₁ h₄) (h₂ h₄) (by decide) (by decide) (by decide) (by decide)
  have h₃ (d : Poly) : knot A^0 ∣ d := by rw [pow_zero]; exact one_dvd _
  by_cases h₃' : 3 ≤ n
  · have he : mass n = 5 := by unfold mass; split_ifs <;> omega
    have ht := (pow_dvd_pow _ h₃').trans hq
    rw [he]
    exact C₀.joint_bound (n := 1) hat hb hf hu hv ht
      (A.tip_dvd₃ hv ht) (h₃ _) (h₃ _) (by decide) (by decide) (by decide) (by decide)
  by_cases h₂' : 2 ≤ n
  · have he : mass n = 2 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact C₀.joint_bound (n := 0) (s := 0) hat hb hf hu hv ((pow_dvd_pow _ h₂').trans hq)
      (by rw [pow_zero]; exact one_dvd _) (h₃ _) (h₃ _)
      (by decide) (by decide) (by decide) (by decide)
  · have he : mass n = 0 := by unfold mass; split_ifs <;> omega
    rw [he]
    exact h₃ _
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedLimit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J} (C₀ : J.Balance) {u : ℕ}
include C₀ in
theorem Balance.limit {A : I → Frame} {q : I → ℕ} (hh : Exact A P q)
    (ha : Function.Injective fun i => (A i).α) (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (h : J.Size a b) (hat : ∀ i, J.At (A i)) (hb : ∀ i, IsCoprime (knot (A i)) J.b)
    (hf : ∀ i, IsCoprime (knot (A i)) J.f) (hfn : J.f ≠ 0) (he : J.f.natDegree = a)
    (hn : J.tangent 0 0 ≠ 0) (hw : J.W.flow ≠ 0) :
    2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤ 8*d₀+5*(ht P-4*d₀)+6*a+2*b := by
  have hT := C₀.nonzero hfn hn
  rw [force_eq J.W hu.le hv] at hw
  have hJ : C₀.joint ≠ 0 := mul_ne_zero (pow_ne_zero _ hT) (right_ne_zero_of_mul hw)
  unfold cnt
  rw [← mass_sum]
  refine (divisibility_bound ha hJ _ (fun i =>
    C₀.joint_point (hat i) (hb i) (hf i) hu.le hv (hh.vanish i))).trans ?_
  have ht' := C₀.bound h (quartic_ht hu) hfn he hT
  exact (deg_mul (deg_pow (le_refl _) 2) (force_degree J.W hu hv)).trans (by omega)
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedExtra -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def Extra : Prop := d.F+d.v ≤ area (d.B-4) (d.w-1) (d.m-1)
def offset (q : I → ℕ) := cnt q 3-(sites-cnt q 2)
theorem extra_at (hm : d.Match) (he : d.Extra) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) + (if i = 4 then d.p₄ else 0) + d.v ≤
    area (d.B-4) (d.w-1) (need i d.m d.u d.l - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) +
      (if 2 ≤ i then d.v else 0) := by
  by_cases h : 2 ≤ i
  · rw [if_pos h]; exact Nat.add_le_add_right (d.sub_at hm hi) _
  have hx : d.F + d.v ≤ area (d.B-4) (d.w-1) (d.m-i) :=
    he.trans (Plan.area_mono (by omega))
  have hn : need i d.m d.u d.l = d.m := by simp [need,alt,show i ≠ 4 by omega,show ¬ 5 ≤ i by omega]
  rw [hn]
  split_ifs <;> omega
theorem extra_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) (he : d.Extra)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p +
      (univ.filter fun i => q i = 4).card * d.p₄ + sites * d.v ≤
      (∑ i, area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y + (univ.filter fun i => 2 ≤ q i).card * d.v := by
  have hh := sum_le_sum (s := univ) fun i _ => d.extra_at hm he (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem extra_small (hm : d.Match) (he : d.Extra) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.subFees (cnt q 5) (quartic q) ≤ (d.scheme q).subFee q + offset q*d.v + cnt q 4*d.y := by
  have hx : d.subFees (cnt q 5) (quartic q) + sites*d.v ≤
      (d.scheme q).subFee q + cnt q 3*d.v + cnt q 4*d.y + cnt q 2*d.v := by
    simp only [subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
    exact d.extra_generic (by rw [IRSProfile.card_index]) hm he hq
  have h₀ : cnt q 3+cnt q 2 ≤ offset q+sites := by have := cnt_le q 2; unfold offset; omega
  have h₁ := Nat.mul_le_mul_right d.v h₀
  rw [add_mul,add_mul] at h₁
  omega
theorem extra_interior (hs : d.Safe) (hm : d.Match) (he : d.Extra)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {a H x h r : ℕ}
    (hd : d₀*d.B+x ≤ h+d₀+d₀) (hh : 4*d₀+x ≤ H)
    (hb : d.Budget r a (offset q) (cnt q 4) (cnt q 5) (quartic q) x h) :
    d.s*((d.scheme q).fullFee + a*d.upper) + (d.s+d.B)*(quartic q*d.miss) +
      r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*((d.scheme q).subFee q + a*d.lower) := by
  have hc := layers_cut hs.base.1 hs.base.2.2.1 hd hh
  rw [hm.base.2.2.1,hm.base.2.2.2.1] at hc
  have hl := layer_floor d.B d.w h
  rw [hm.base.1,hm.base.2.1] at hl
  have hm' := d.extra_small hm he hq
  rw [d.full hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    Nat.mul_le_mul_left d.s hl]
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedCoupon -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
theorem extra_budget (hs : d.Safe) (hm : d.Match) (hex : d.Extra) {q : I → ℕ}
    (hq : ∀ i, q i ≤ 5) {a E h : ℕ} {P : Panel}
    (ha : a ≤ 21100) (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hH : 4*d₀ ≤ ht P)
    (hc : d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h) :
    fits P (d.scheme q) q (d.s*E) h a d.k (Miss.fee q d.B d.w (d.s*E) d.l E) := by
  have hh : 4*d₀+(ht P-4*d₀) ≤ ht P := by omega
  change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
    (d.s*E+d.B)*(d.scheme q).fullFee + Congruence.fee d.k d.w (d.s*E+d.B) a +
    Miss.fee q d.B d.w (d.s*E) d.l E <
    d.s*E*layers d.B d.w h + (d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
    Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
  rw [d.fee_eq hm,d.rebate_eq hm,Miss.fee,hm.rank]
  exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE)
    (d.extra_interior hs hm hex hq hc.1 hh hc.2.1) (d.extra_interior hs hm hex hq hc.1 hh hc.2.2)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem extra_price (hs : d.Safe) (hm : d.Match) (hex : d.Extra)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hq : ∀ i, q i ≤ 5) (hk : cnt q 5 ≤ d.hi) (hx : ht P ≤ 900000)
    (hc : d.Accounts a (offset q) (cnt q 4) (cnt q 5) (quartic q)
      (ht P-4*d₀) (d.altitude q a)) : Γ.card ≤ 339972*E := by
  obtain ⟨Δ,hΔ,hcost,hl,hr⟩ := d.retain hprofile hi hu.le hv he hz hk
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hd := d.extra_budget hs hm hex hq ha hE (show degreeOf 3 P ≤ E by omega) (quartic_ht hu) hc
  have ht := reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
    (fun z hz' => hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
  exact (show Γ.card ≤ Γ.card - Δ.card + Δ.card by omega).trans
    (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedSchedule -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable (d : Stage)
def motionJoint : Stage := ⟨⟨85,23,62,76,193,25,0,262144,1788,85696,1633,74612,34084,126964,30705,1127,1104,114103⟩,2,50,150,2495,2231,49,30600,24863⟩
theorem motionJoint_safe : motionJoint.Safe := by
  exact ⟨by unfold Plate.Safe; decide +kernel,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide⟩
theorem motionJoint_match : motionJoint.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionJoint_extra : motionJoint.Extra := by unfold Extra; decide +kernel
theorem joint_count {x m v n j a b : ℕ} (hb : a+931 ≤ b)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (hx : n+b ≤ x)
    (hi : 2*v+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b) :
    2*sites+3*(m-(sites-v))+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b := by
  unfold sites d₀ at *
  omega
theorem motionJoint_valid {a b m n j t x h : ℕ} (ha : a ≤ 21100)
    (hb : a+931 ≤ b) (hb' : b ≤ a+5349)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (ht : t+j=n) (hx : n+b ≤ x)
    (ho : d₀+3*x < sites+j+n+n)
    (hi : 2*sites+3*m+3*n+4*j ≤ 8*d₀+5*x+6*a+2*b)
    (hh : motionJoint.m*target+motionJoint.u*j+motionJoint.l*t+motionJoint.k*a ≤
      h+motionJoint.u*motionJoint.μ+motionJoint.l*motionJoint.ν) :
    motionJoint.Accounts a m n j t x h := by
  simp only [Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionJoint] at *
  have hz : 131071*85+x-h-131071 = 0 := by omega
  rw [hz]
  by_cases hc : 131071*85+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc]
    exact ⟨by omega, by linarith, by linarith⟩
  · have hd : (131071*85+x-h)+h = 131071*85+x := Nat.sub_add_cancel (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
end Stage
end Miss
end Pressure
end Quartz71
end
end

/- QuartzSharedRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
variable {f : Decoders}
open Miss.Stage
theorem joint_price (h : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact (frame r B V F w) P q) (hp : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) (hq : ∀ i, q i ≤ 5)
    (ht : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4)
    (hn : cnt q 4 + B.natDegree ≤ Pressure.ht P-4*d₀)
    (hr : 2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree) :
    Γ.card ≤ 339972*E := by
  have ha : a ≤ 21100 := by have := h.lower; have := h.cap; omega
  have hm := Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
  have hj : cnt q 5 ≤ cnt q 4 := by have := Miss.count_four q; omega
  have hs := joint_count h.lower (cnt_le q 3) (cnt_le q 4) hj hn hr
  have hm' : offset q ≤ sites := (Nat.sub_le ..).trans (cnt_le q 3)
  have ht' := lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (cnt_le q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
  exact motionJoint.extra_price motionJoint_safe motionJoint_match motionJoint_extra h ho hΓ hg hi hu hv hh hp he hE
    hq (cnt_le q 5) hm (motionJoint_valid ha h.lower h.upper hm' (cnt_le q 4) hj
      (Miss.count_four q) hn ht' hs (motionJoint.lower_bound q a))
theorem tangent_zero (h : Input r g t B V F a w)
    (hh : Exact (frame r B V F w) P q) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (hc : ¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
    (hw : wedge B V F w P z y = 0) (hz : z ∈ t) (hy : y ∈ t)
    (U : Root P (label z)) (T : Root P (label y)) (hs : T.Q = U.Q)
    (hf : U.flow ≠ 0) (hm : EqualMoments h P) (hd : Sheet.lift B ∣ U.R*T.R) :
    (Link.join h hs hw).tangent 0 0 = 0 := by
  obtain ⟨C₀⟩ := (Link.join h hs hw).balance hu.le hv (hm hz hy hw U T hs) hd
  have hf' : Sheet.lift (F y) ≠ 0 := by
    intro hs
    have he := lift_clean (h.safe y hy) 0
    rw [hs,Polynomial.eval_zero] at he
    exact he rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height y hy]
  by_contra hn
  refine hc (C₀.limit hh hg.injective hu hv (Link.join_size h hs hw hz hy)
    (Link.at_join h hs hw) (Link.base_at h hs hw) ?_ hf' he hn hf)
  intro i
  exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hd => lift_clean (h.safe y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedAvoid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem no_common_root {Q R : Poly} (hh : ∀ x : L, Q.eval x = 0 → R.eval x ≠ 0) :
    IsCoprime Q R := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hd hd'
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra he
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root d he
  have h : Polynomial.X-Polynomial.C x ∣ d := Polynomial.dvd_iff_isRoot.mpr hx
  exact hh x (Polynomial.dvd_iff_isRoot.mp (h.trans hd))
    (Polynomial.dvd_iff_isRoot.mp (h.trans hd'))
theorem regular_at {Q R : Poly} (hc : IsCoprime Q R) {x : L} (hx : Q.eval x = 0) :
    R.eval x ≠ 0 := by
  intro h
  exact Polynomial.not_isUnit_X_sub_C _
    (hc.isRelPrime (Polynomial.dvd_iff_isRoot.mpr hx) (Polynomial.dvd_iff_isRoot.mpr h))
theorem few {Q : Poly} {R : K → Poly} (Γ : Finset K) (hn : Q ≠ 0)
    (hc : IsCoprime Q (R z))
    (hd : ∀ x : L, ∃ f : Poly, f.natDegree ≤ 2 ∧ ∀ y, f.eval (label y) = (R y).eval x) :
    (Γ.filter fun y => ¬IsCoprime Q (R y)).card ≤ 2*Q.natDegree := by
  let S := Q.roots.toFinset
  let T := fun x : L => Γ.filter fun y => (R y).eval x = 0
  have he : (Γ.filter fun y => ¬IsCoprime Q (R y)) ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    by_contra h
    apply hb
    apply no_common_root
    intro x hx ht
    exact h (mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hn).mpr hx),mem_filter.mpr ⟨hy,ht⟩⟩)
  have hl (x : L) (hx : x ∈ S) : (T x).card ≤ 2 := by
    obtain ⟨f,hf,hh⟩ := hd x
    have hn' : f ≠ 0 := by
      intro h
      apply regular_at hc ((Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
      rw [← hh,h,Polynomial.eval_zero]
    refine (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn'
      label.injective.injOn ?_).trans hf
    intro y hy
    rw [hh]; exact (mem_filter.mp hy).2
  have hS : S.card ≤ Q.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  exact ((card_le_card he).trans card_biUnion_le).trans
    ((sum_le_sum hl).trans (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
def line (f : K → Poly) (x : L) : Poly :=
  Polynomial.C ((f 0).eval x) + Polynomial.X*Polynomial.C ((f 1-f 0).eval x)
theorem line_at (f : K → Poly) (hf : ∀ y, f y = f 0 + Polynomial.C (label y)*(f 1-f 0))
    (x : L) (y : K) : (line f x).eval (label y) = (f y).eval x := by
  conv_rhs => rw [hf y]
  rw [line,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
theorem line_deg (f : K → Poly) (x : L) : (line f x).natDegree ≤ 1 := by
  exact Link.deg_more (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedTriangle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
def trinomial (u v : Poly) := u^2+u*v+v^2
def triangle (D : Standard P) (F : Decoders) (z y : K) :=
  trinomial (Sheet.lift (F y)*D.N (label z)) (Sheet.lift (F z)*D.N (label y))
theorem degree_two (D : Standard P) (h : Input r g t B V F a w) (z : K) (x : L) :
    ∃ f : Poly, f.natDegree ≤ 2 ∧ ∀ y, f.eval (label y) = (triangle D F z y).eval x := by
  let U := fun y => Sheet.lift (F y)*D.N (label z)
  let W := fun y => Sheet.lift (F z)*D.N (label y)
  have hu (y : K) : U y = U 0 + Polynomial.C (label y)*(U 1-U 0) := by
    unfold U
    conv_lhs => rw [h.affine y,map_add,map_mul,lift_C,map_sub]
    change (Sheet.lift (F 0) + Polynomial.C (label y) * _)*_ = _
    ring
  have hw (y : K) : W y = W 0 + Polynomial.C (label y)*(W 1-W 0) := by
    unfold W
    conv_lhs => rw [D.affine]
    rw [show label (0:K) = 0 from map_zero _,show label (1:K) = 1 from map_one _]
    ring
  refine ⟨trinomial (line U x) (line W x),?_,?_⟩
  · exact Link.deg_more (Link.deg_more (Link.deg_pow (line_deg U x) 2)
      (Link.deg_mul (line_deg U x) (line_deg W x))) (Link.deg_pow (line_deg W x) 2)
  · intro y
    change _ = (trinomial (U y) (W y)).eval x
    simp only [trinomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      line_at _ hu,line_at _ hw]
theorem triangle_few (D : Standard P) (h : Input r g t B V F a w)
    (hz : z ∈ t) (hQ : Sheet.lift B ∣ D.Q) (hc : IsRelPrime D.Q (D.N (label z)))
    (Γ : Finset K) :
    (Γ.filter fun y => ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card ≤
    2*B.natDegree := by
  have hd : IsCoprime (Sheet.lift B) (D.N (label z)) :=
    (isRelPrime_iff_isCoprime.mp hc).of_isCoprime_of_dvd_left hQ
  have hh := ((h.clean z hz).map Sheet.lift).mul_right hd
  have h₃ : IsUnit (3 : Poly) := by
    have hs : (3 : L) ≠ 0 := by
      change ((3 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  rw [← lift_degree B]
  refine few (z := z) Γ ((map_ne_zero_iff _ lift_inj).mpr h.nonzero) ?_
    (degree_two D h z)
  rw [triangle,show ∀ u, trinomial u u = 3*u^2 by intro u; unfold trinomial; ring]
  exact ((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hh.pow_right
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedFactor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Link
variable {U : Root P (label z)} {T : Root P (label y)}
theorem prime_join (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) :
    IsCoprime (join h hs hw).b (join h hs hw).d := by
  dsimp only [join]
  convert (datum_pair h hne).neg_right using 1
  ring
theorem root_divides (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) :
    Sheet.lift B ∣ U.Q := by
  have hc := prime_join h hs hw hne
  apply hc.dvd_of_dvd_mul_right
  change (join h hs hw).b ∣ (join h hs hw).W.Q * (join h hs hw).d
  rw [← gluing]
  exact dvd_mul_right _ _
theorem factors {J : Link P z y} (hd : IsCoprime J.b J.d)
    (ht : IsCoprime J.b (trinomial (J.up 0) (J.down 0))) (hf : J.form 0 0 = 0) :
    J.b ∣ J.W.R*J.Y₀.R := by
  have h₂ : IsUnit (2 : Poly) := by
    have hs : (2 : L) ≠ 0 := by
      change ((2 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (2 : L) = 2 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  have hb : J.b ∣ 6*J.b := dvd_mul_left _ _
  have hh : J.b ∣ 2*J.drift 0 0*J.blend 0 0 := by
    have hl : J.b ∣ J.form 0 0 := by rw [hf]; exact dvd_zero _
    unfold form at hl
    exact (dvd_add_right (dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hb _))).mp hl
  rw [J.drift_zero] at hh
  have hu : IsCoprime J.b 2 := (isCoprime_zero_left.mpr h₂).of_isCoprime_of_dvd_left (dvd_zero _)
  have hp := (hu.mul_right hd).dvd_of_dvd_mul_left hh
  apply ht.dvd_of_dvd_mul_right
  rw [show J.W.R*J.Y₀.R*trinomial (J.up 0) (J.down 0) = J.blend 0 0 by
    unfold trinomial blend; ring]
  exact hp
theorem factors_join (D : Standard P) (h : Input r g t B V F a w) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0) (hne : z ≠ y) (hz : z ∈ t) (hy : y ∈ t)
    (hu : U.N = D.N (label z)) (ht : T.N = D.N (label y))
    (hc : IsCoprime (Sheet.lift B) (triangle D F z y)) (hm : EqualMoments h P) :
    Sheet.lift B ∣ U.R*T.R := by
  refine factors (prime_join h hs hw hne) ?_ (hm hz hy hw U T hs)
  rw [up_zero,down_zero]
  dsimp only [join]
  rw [hu,ht]
  exact hc
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSharedSet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
variable {f : Decoders}
def Paired (h : Input r g t B V F a w) (D : Standard P) (U : Root P (label z))
    (y : K) : Prop :=
  y ∈ t ∧ z ≠ y ∧ ∃ (T : Root P (label y)) (_ : T.N = D.N (label y)) (hs : T.Q = U.Q)
    (hw : wedge B V F w P z y = 0),
    (Link.join h hs hw).form 0 0 = 0 ∧ (Link.join h hs hw).tangent 0 0 = 0
theorem many (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hg : GridData (frame r B V F w) (raw f) Γ)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Exact (frame r B V F w) P q) (hx : ht P-4*d₀ ≤ 305835)
    (hc : ¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
    (hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0) (hm : EqualMoments h P)
    (D : Standard P) (hz : z ∈ Γ) (U : Root P (label z))
    (hQ : U.Q = D.Q) (hN : U.N = D.N (label z)) (hf : U.flow ≠ 0)
    (hl : 339972*E < Γ.card) :
    Sheet.lift B ∣ D.Q ∧ ∃ Δ ⊆ Γ, Γ.card ≤ Δ.card+501*E ∧ ∀ y ∈ Δ, Paired h D U y := by
  obtain ⟨Λ,hΛ,hL,hg'⟩ := keep D hg hu.le hv.le hb (by omega : degreeOf 3 P ≤ E) hE hx
  have hD : Sheet.lift B ∣ D.Q := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Λ.erase z).card by
      by_cases ht : z ∈ Λ
      · rw [card_erase_of_mem ht]; omega
      rw [erase_eq_of_notMem ht]; omega)
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨T,ht,_⟩ := D.get_root (hg' y hy).1
    rw [← hQ]
    exact Link.root_divides h (U := U) (T := T) (ht.trans hQ.symm)
      (hw z (hΓ hz) y (hΓ (hΛ hy))) hne.symm
  have hu' := U.primitive
  rw [hQ,hN] at hu'
  let S := Λ.filter fun y => IsCoprime (Sheet.lift B) (triangle D F z y)
  have hS : S.card+(Λ.filter fun y => ¬IsCoprime (Sheet.lift B) (triangle D F z y)).card =
      Λ.card := card_filter_add_card_filter_not _
  have hl' := triangle_few D h (hΓ hz) hD hu' Λ
  have hx' : S.card ≤ (S.erase z).card+1 := by
    by_cases h : z ∈ S
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  refine ⟨hD,S.erase z,Subset.trans (erase_subset ..) (Subset.trans (filter_subset ..) hΛ),
    by have := h.cap; omega,?_⟩
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  obtain ⟨T,hq,hn⟩ := D.get_root (hg' y hy).1
  have hs := hq.trans hQ.symm
  have hw' := hw z (hΓ hz) y (hΓ (hΛ hy))
  have hd := Link.factors_join D h hs hw' hne.symm (hΓ hz) (hΓ (hΛ hy)) hN hn ht hm
  exact ⟨hΓ (hΛ hy),hne.symm,T,hn,hs,hw',hm (hΓ hz) (hΓ (hΛ hy)) hw' U T hs,
    tangent_zero h hh hg hu hv.le hc hw' (hΓ hz) (hΓ (hΛ hy)) U T hs hf hm hd⟩
end Shared
end Axis
end Pressure
end Quartz71
end
end
end VolumeSky074

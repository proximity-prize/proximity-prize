-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky072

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
theorem layer_ceiling {b w h H : ℕ} (hh : d₀*b + H ≤ h+d₀) :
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
theorem layers_cut {b w h x H : ℕ} (hb : 4 ≤ b) (hw : 1 ≤ w)
    (hh : d₀*b+x ≤ h+d₀) (hx : 4*d₀+x ≤ H) :
    layers (b-4) (w-1) (h-H) + d₀*weights (b-4) (w-1) +
      cols (b-4) (w-1)*(4*d₀+x) ≤
        cols (b-4) (w-1)*h + w*(d₀*b+x-h) := by
  have he : d₀*(b-4)+(4*d₀+x) = d₀*b+x := by
    rw [← add_assoc,Nat.mul_comm 4,← Nat.mul_add,Nat.sub_add_cancel hb]
  have hl := layer_ceiling (w := w-1) (show d₀*(b-4)+(4*d₀+x) ≤ h+d₀ by rwa [he])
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
  rate : (10000+89000*(d.jet-1))*(d.s+d.w)+10000*(d.dropped+d.omitted) ≤ 10000*299970
structure Match : Prop where
  base : d.toPlate.Match
  full : area d.B d.w (d.m+d.l) = d.f+d.f₄
  small : area (d.B-4) (d.w-1) (d.m+d.l-4) + d.v+d.y = d.F+d.p₄
  rank : area d.B d.w d.l = d.miss
  upper : (d.w+1)*tri d.k = d.upper
  lower : d.w*tri (d.k-4) = d.lower
def Budget (r a m b j n x h : ℕ) : Prop :=
  d.s*(d.allFees j n + d₀*d.H + a*d.upper) + (d.s+d.B)*(n*d.miss) +
    r*(d.c*h + d.w*(d₀*d.B+x-h) + m*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.subFees j n + d₀*d.t + d.c*(4*d₀+x) + a*d.lower)
def Accounts (a m b j n x h : ℕ) : Prop :=
  d₀*d.B+x ≤ h+d₀ ∧ d.Budget d.s a m b j n x h ∧ d.Budget (d.s-1) a m b j n x h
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
    (hd : d₀*d.B+x ≤ h+d₀) (hh : 4*d₀+x ≤ H)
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
      (ht P-4*d₀) (d.altitude q a)) : Γ.card ≤ 299972*E := by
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
  m ≤ sites ∧ n ≤ x ∧ x ≤ 131073+j ∧ x ≤ n+5304+2*a ∧
    m+j+n ≤ d₀+5304+2*a+2*x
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
    (hb : b ≤ a+5304) (hr : m+j+n ≤ d₀+b+a+2*x) :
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

/- QuartzMissTenth -/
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
def omittedTenth := (131073 + d.hi + d.ν) / (d.ν + 1)
structure SafeTenth : Prop where
  bLo : 4 ≤ d.B
  bHi : d.B ≤ 120
  wLo : 1 ≤ d.w
  wHi : d.w ≤ 32
  sLo : 10 ≤ d.s
  uLo : 5 ≤ d.u
  jet : d.jet ≤ 451
  fee : d.f + d.e + d.F + d.p ≤ 500000
  cols : d.C ≤ 3000
  short : d.l ≤ 4
  low : 4 ≤ d.k
  high : d.k ≤ 64
  miss : d.miss ≤ 1000
  upper : d.upper ≤ 50000
  lower : d.lower ≤ d.upper
  depth : d.m * target + (d.u + d.l) * sites + d.k * 21100 ≤ 80000000
  rate : (10000 + 89000 * (d.jet - 1)) * (d.s + 10 * d.w) +
      100000 * (d.dropped + d.omittedTenth) ≤ 100000 * 299971
def BudgetTenth (r a m b j n x h : ℕ) : Prop :=
  d.s * (d.allFees j n + d₀ * d.H + a * d.upper) + (d.s + 10 * d.B) * (n * d.miss) +
    r * (d.c * h + d.w * (d₀ * d.B + x - h) + m * d.v + b * d.y) + 1000000 ≤
  d.s * (d.C * h) + r * (d.subFees j n + d₀ * d.t + d.c * (4 * d₀ + x) + a * d.lower)
def AccountsTenth (a m b j n x h : ℕ) : Prop :=
  d₀ * d.B + x ≤ h + d₀ ∧ d.BudgetTenth d.s a m b j n x h ∧ d.BudgetTenth (d.s - 10) a m b j n x h
def ValidTenth : Prop :=
  ∀ (a m n j t x h : ℕ),
    d.lo ≤ j → j ≤ d.hi → a ≤ 21100 → Motion a m n j x → t + j = n →
    204995 * 1476 + 2052 * x < m * 1476 + n * 1452 + j * 1428 →
    d.m * target + d.u * j + d.l * t + d.k * a ≤ h + d.u * d.μ + d.l * d.ν →
    d.AccountsTenth a m n j t x h
theorem layers_le_cols (B w h : ℕ) : layers B w h ≤ cols B w * h := by
  rw [layers, cols, sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
theorem max_at_tenth (hs : d.SafeTenth) (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (need i d.m d.u d.l) +
    area (d.B - 4) (d.w - 1) (need i d.m d.u d.l - i) ≤ 500000 := by
  have h1 : need i d.m d.u d.l ≤ d.m + d.u := by
    have := hs.uLo; have := hs.short
    unfold need alt; split_ifs <;> omega
  have h2 : need i d.m d.u d.l - i ≤ d.m + d.u - 5 := by
    have := hs.uLo; have := hs.short
    unfold need alt; split_ifs <;> omega
  obtain ⟨_, _, _, _, _, he, _, _, _, hp⟩ := hm.base
  have ha : area d.B d.w (need i d.m d.u d.l) ≤ d.f + d.e :=
    (Plan.area_mono h1).trans he.le
  have hb : area (d.B - 4) (d.w - 1) (need i d.m d.u d.l - i) ≤ d.F + d.p :=
    (Plan.area_mono h2).trans (by omega)
  have hfee := hs.fee
  omega
theorem sum_bound_tenth (hs : d.SafeTenth) (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.scheme q).fullFee + (d.scheme q).subFee q ≤ 262144 * 500000 := by
  simp only [Scheme.fullFee, Scheme.subFee, scheme, Miss.plan, ← sum_add_distrib]
  refine (sum_le_sum fun i _ => d.max_at_tenth hs hm (hq i)).trans ?_
  rw [sum_const, card_univ, IRSProfile.card_index, smul_eq_mul]
theorem interior_tenth (hs : d.SafeTenth) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {a H x h r : ℕ}
    (hd : d₀ * d.B + x ≤ h + d₀) (hh : 4 * d₀ + x ≤ H)
    (hb : d.BudgetTenth r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h) :
    d.s * ((d.scheme q).fullFee + a * d.upper) + (d.s + 10 * d.B) * (quartic q * d.miss) +
      r * layers (d.B - 4) (d.w - 1) (h - H) + 1000000 ≤
    d.s * layers d.B d.w h + r * ((d.scheme q).subFee q + a * d.lower) := by
  have hc := layers_cut hs.bLo hs.wLo hd hh
  obtain ⟨hC, hH, hcc, htt, _⟩ := hm.base
  rw [hcc, htt] at hc
  have hl := layer_floor d.B d.w h
  rw [hC, hH] at hl
  have hm' := d.small hm hq
  rw [d.full hm]
  unfold BudgetTenth at hb
  linarith only [hb, Nat.mul_le_mul_left r hc, Nat.mul_le_mul_left r hm',
    Nat.mul_le_mul_left d.s hl]
theorem altitude_le_tenth (hs : d.SafeTenth) {a : ℕ} (ha : a ≤ 21100) (q : I → ℕ) :
    d.altitude q a ≤ 80000000 := by
  have hn : quartic q ≤ sites := by have := count_four q; have := cnt_le q 4; omega
  have he := hs.depth
  rw [add_mul, ← add_assoc] at he
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left d.u ((Nat.sub_le ..).trans (cnt_le q 5))) _)
    (Nat.mul_le_mul_left d.l ((Nat.sub_le ..).trans hn))) (Nat.mul_le_mul_left d.k ha)).trans he
theorem error_bound_tenth {q : I → ℕ} (hs : d.SafeTenth) (hm : d.Match)
    (hq : ∀ i, q i ≤ 5) {a E : ℕ} (ha : a ≤ 21100) (hE : 2130706434 ≤ E) :
    10 * d.B * ((d.scheme q).fullFee + (d.scheme q).subFee q + a * d.upper + quartic q * d.miss)
      + 10 * ((d.w + 1) * d.k * (d.k * 100000000))
      + 9 * (layers d.B d.w (d.altitude q a) + (d.scheme q).subFee q + a * d.lower) < 1000000 * E := by
  have hn : quartic q ≤ 262144 := by
    have hh := count_four q
    have hl := cnt_le q 4
    unfold sites at *
    omega
  have hsum := d.sum_bound_tenth hs hm hq
  have hL : layers d.B d.w (d.altitude q a) ≤ 3000 * 80000000 := by
    refine (layers_le_cols d.B d.w (d.altitude q a)).trans ?_
    rw [hm.base.1]
    exact Nat.mul_le_mul hs.cols (d.altitude_le_tenth hs ha q)
  have hx := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hs.bHi) (Nat.add_le_add
    (Nat.add_le_add hsum (Nat.mul_le_mul ha hs.upper))
    (Nat.mul_le_mul hn hs.miss))
  have hy := Nat.mul_le_mul_left 10 (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.add_le_add_right hs.wHi 1) hs.high)
    (Nat.mul_le_mul_right 100000000 hs.high))
  have hz := Nat.mul_le_mul_left 9 (Nat.add_le_add
    (Nat.add_le_add hL (show (d.scheme q).subFee q ≤ 262144 * 500000 by omega))
    (Nat.mul_le_mul ha (hs.lower.trans hs.upper)))
  exact (Nat.add_le_add (Nat.add_le_add hx hy) hz).trans_lt (by omega)
theorem combine_tenth {s E e L M F G b α β c τ : ℕ} (hs : 10 ≤ s)
    (he : e ≤ E)
    (ht : 10 * b * (F + G + α + c) + 10 * τ + 9 * (L + G + β) < 1000000 * E)
    (h₀ : s * (F + α) + (s + 10 * b) * c + s * M + 1000000 ≤ s * L + s * (G + β))
    (h₁ : s * (F + α) + (s + 10 * b) * c + (s - 10) * M + 1000000 ≤ s * L + (s - 10) * (G + β)) :
    let S := (s * E) / 10
    (S - e) * M + (S + b) * F + ((S + b) * α + τ) + (S + b + b * E) * c <
      S * L + (S - e - b) * G + (S - e) * β := by
  intro S
  have hdiv : 10 * S + (s * E) % 10 = s * E := Nat.div_add_mod (s * E) 10
  have hmod : (s * E) % 10 ≤ 9 := Nat.lt_succ_iff.mp (Nat.mod_lt (s * E) (by decide : 0 < 10))
  have hS : e ≤ S := by
    have h10 : 10 * e ≤ s * E := Nat.mul_le_mul hs he
    omega
  have hG : (S - e) * G ≤ (S - e - b) * G + b * G := by
    rw [Nat.sub_mul (S - e) b G]
    omega
  have h₅ := Nat.mul_le_mul_left (E - e) h₀
  have h₆ := Nat.mul_le_mul_left e h₁
  zify [hs, hS, he] at h₅ h₆ hG ht ⊢
  have hcomb : (s : ℤ) * E * (F + α) + ((s : ℤ) * E + 10 * b * E) * c +
      ((s : ℤ) * E - 10 * e) * M + 1000000 * E ≤
      (s : ℤ) * E * L + ((s : ℤ) * E - 10 * e) * (G + β) := by
    linarith only [h₅, h₆]
  have hE_eq : (s : ℤ) * E = 10 * (S : ℤ) + ((s * E) % 10 : ℤ) := by
    exact_mod_cast hdiv.symm
  rw [hE_eq] at hcomb
  have hmodZ : ((s * E) % 10 : ℤ) ≤ 9 := by exact_mod_cast hmod
  have hr : ((s * E) % 10 : ℤ) * ((L : ℤ) + G + β) ≤ 9 * ((L : ℤ) + G + β) :=
    mul_le_mul_of_nonneg_right hmodZ (by positivity)
  have hnonneg : (0 : ℤ) ≤ ((s * E) % 10 : ℤ) * ((M : ℤ) + F + α + c) :=
    mul_nonneg (by omega) (by positivity)
  linarith only [hG, ht, hcomb, hr, hnonneg]
theorem budget_tenth (hs : d.SafeTenth) (hm : d.Match) {q : I → ℕ}
    (hq : ∀ i, q i ≤ 5) {a E : ℕ} {P : Panel}
    (ha : a ≤ 21100) (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hH : 4 * d₀ ≤ ht P)
    (hc : d.AccountsTenth a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
      (ht P - 4 * d₀) (d.altitude q a)) :
    fits P (d.scheme q) q ((d.s * E) / 10) (d.altitude q a) a d.k
      (Miss.fee q d.B d.w ((d.s * E) / 10) d.l E) := by
  have hh : 4 * d₀ + (ht P - 4 * d₀) ≤ ht P := by omega
  change ((d.s * E) / 10 - degreeOf 3 P) * layers (d.B - 4) (d.w - 1) (d.altitude q a - ht P) +
    ((d.s * E) / 10 + d.B) * (d.scheme q).fullFee +
    Congruence.fee d.k d.w ((d.s * E) / 10 + d.B) a +
    Miss.fee q d.B d.w ((d.s * E) / 10) d.l E <
    (d.s * E) / 10 * layers d.B d.w (d.altitude q a) +
    ((d.s * E) / 10 - degreeOf 3 P - d.B) * (d.scheme q).subFee q +
    Congruence.rebate d.k d.w ((d.s * E) / 10 - degreeOf 3 P) a
  rw [d.fee_eq hm, d.rebate_eq hm, Miss.fee, hm.rank]
  exact combine_tenth hs.sLo he (d.error_bound_tenth hs hm hq ha hE)
    (d.interior_tenth hs hm hq hc.1 hh hc.2.1) (d.interior_tenth hs hm hq hc.1 hh hc.2.2)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P Q : Panel} {q : I → ℕ} {z : K}
  {b v m u k l S h E μ ν : ℕ}
theorem gap_tenth : 131073 + d.hi ≤ (d.ν + 1) * d.omittedTenth := by
  have hh := Nat.div_add_mod (131073 + d.hi + d.ν) (d.ν + 1)
  have ht : (131073 + d.hi + d.ν) % (d.ν + 1) < d.ν + 1 := Nat.mod_lt _ (Nat.succ_pos d.ν)
  unfold omittedTenth
  omega
theorem discard_tenth {A : I → Frame} {g : K → Polynomial L} (hh : Exact A P q)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves g Γ P) (hn : cnt q 4 ≤ 131073 + d.hi) :
    (bad d.ν P A q g Γ).card ≤ d.omittedTenth * E := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.ν)
  rw [← Nat.mul_assoc]
  exact (bad_price hi hu hv he hh hf d.ν).trans
    (Nat.mul_le_mul_right _ (hn.trans d.gap_tenth))
theorem retain_tenth {A : I → Frame} {g : K → Polynomial L} (hh : Exact A P q)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hf : Solves g Γ P)
    (hk : cnt q 5 ≤ d.hi) (hn : cnt q 4 ≤ 131073 + d.hi) :
    ∃ Δ ⊆ Γ, Γ.card - Δ.card ≤ (d.dropped + d.omittedTenth) * E ∧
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
  refine ⟨Δ, hΔ.trans hΛ, ?_, fun _ hz => le_of_not_gt (mem_filter.mp (hΔ hz)).2,
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2⟩
  have ht := d.toPlate.discard hh hi hu hv he hf hk
  have hs := d.discard_tenth hh hi hu hv he (Γ := Λ) (g := g) (fun z hz => hf z (hΛ hz)) hn
  rw [add_mul]
  omega
theorem bounds_tenth (hs : d.SafeTenth) (ha : a ≤ 21100) (hE : 2130706434 ≤ E)
    (hx : ht P ≤ 900000) (q : I → ℕ) :
    Bounds (d.scheme q) P d.k ((d.s * E) / 10) (d.altitude q a) := by
  have hg : d.k ≤ (d.s * E) / 10 := by
    have h1 := Nat.mul_le_mul hs.sLo hE
    have h2 := hs.high
    omega
  refine ⟨⟨hs.bLo, hs.wLo⟩, hs.jet, hs.low, hs.high.trans (by decide),
    hg.trans (Nat.le_add_right ..), hx, d.altitude_le_tenth hs ha q⟩
theorem rate_tenth {E n s w m D R : ℕ} (hE : 2130706434 ≤ E) (hn : n ≤ 451)
    (hc : (10000 + 89000 * (n - 1)) * (s + 10 * w) + 100000 * m ≤ 100000 * 299971)
    (hd : D ≤ m * E)
    (hr : 10000 * R ≤ 10000 * n + 10000 * ((s * E) / 10 + w * E + n) +
      89000 * (n - 1) * ((s * E) / 10 + w * E + n)) :
    D + R ≤ 299972 * E := by
  have hS : 10 * ((s * E) / 10) ≤ s * E := Nat.mul_div_le (s * E) 10
  have hl := Nat.mul_le_mul_right E hc
  have hmul : (10000 + 89000 * (n - 1)) * (10 * ((s * E) / 10)) ≤
      (10000 + 89000 * (n - 1)) * (s * E) := Nat.mul_le_mul_left _ hS
  have hx := Nat.mul_le_mul
    (show 10000 + 89000 * (n - 1) ≤ 10000 + 89000 * 450 by omega) hn
  have h10 := Nat.mul_le_mul_left 10 hr
  linarith only [hl, hmul, hx, h10, hn, hd, hE]
theorem price_tenth (hs : d.SafeTenth) (hm : d.Match)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hprofile : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hq : ∀ i, q i ≤ 5) (hk : cnt q 5 ≤ d.hi) (hn : cnt q 4 ≤ 131073 + d.hi)
    (hx : ht P ≤ 900000)
    (hc : d.AccountsTenth a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
      (ht P - 4 * d₀) (d.altitude q a)) : Γ.card ≤ 299972 * E := by
  obtain ⟨Δ, hΔ, hcost, hl, hr⟩ := d.retain_tenth hprofile hi hu.le hv he hz hk hn
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hd := d.budget_tenth hs hm hq ha hE (show degreeOf 3 P ≤ E by omega) (quartic_ht hu) hc
  have ht := reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
    (fun z hz' => hz z (hΔ hz')) he (d.bounds_tenth hs ha hE hx q) le_rfl hl hr hd
  exact (show Γ.card ≤ Γ.card - Δ.card + Δ.card by omega).trans
    (rate_tenth hE hs.jet hs.rate hcost ht)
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
def motionZero : Stage := ⟨⟨84,22,61,80,2028,0,0,10,1702,80339,1551,69740,31855,127788,28622,1067,1045,114686⟩,2,26,80,2369,2112,47,8073,5566⟩
theorem motionZero_safe : motionZero.SafeTenth := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩
theorem motionZero_match : motionZero.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionZero_valid : motionZero.ValidTenth := by
  simp only [ValidTenth,Motion,AccountsTenth,BudgetTenth,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionZero]
  intro a m n j t x h hlo hhi ha hv ht hcut hh
  rcases hv with ⟨hv1,hv2,hv3,hv4,hv5⟩
  by_cases hc : 131071*84+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc]
    exact ⟨by omega, by linarith, by linarith⟩
  · have hd : (131071*84+x-h)+h = 131071*84+x := Nat.sub_add_cancel (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
def motionOne : Stage := ⟨⟨80,21,58,150,2148,0,10,95,1551,69740,1407,60116,27555,225313,24626,966,945,202790⟩,2,26,80,2156,1911,45,7722,5313⟩
theorem motionOne_safe : motionOne.SafeTenth := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩
theorem motionOne_match : motionOne.Match := by
  exact ⟨by unfold Plate.Match; decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem motionOne_valid : motionOne.ValidTenth := by
  simp only [ValidTenth,Motion,AccountsTenth,BudgetTenth,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionOne]
  intro a m n j t x h hlo hhi ha hv ht hcut hh
  rcases hv with ⟨hv1,hv2,hv3,hv4,hv5⟩
  by_cases hc : 131071*80+x ≤ h
  · rw [Nat.sub_eq_zero_of_le hc]
    exact ⟨by omega, by linarith, by linarith⟩
  · have hd : (131071*80+x-h)+h = 131071*80+x := Nat.sub_add_cancel (by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
def motionThreshold : Stage := ⟨⟨80,21,58,127,214,6,95,175,1551,69740,1407,60116,27555,189640,24626,966,945,170429⟩,2,26,96,2156,1911,45,7722,5313⟩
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
def motionBridge : Stage := ⟨⟨76,19,55,132,231,0,175,700,1350,57380,1216,48963,22820,172250,20235,836,817,153767⟩,2,24,60,1880,1653,41,6000,3990⟩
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
def motionTwo : Stage := ⟨⟨74,19,53,180,237,10,700,5000,1310,54360,1178,46246,21020,229850,18582,798,779,205333⟩,2,26,180,1800,1577,41,7020,4807⟩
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
theorem schedules_tenth (j : ℕ) (hj : j ≤ 95) :
    ∃ d : Stage, d.SafeTenth ∧ d.Match ∧ d.ValidTenth ∧ d.lo ≤ j ∧ j ≤ d.hi := by
  by_cases h0 : j ≤ 10
  · exact ⟨motionZero,motionZero_safe,motionZero_match,motionZero_valid,Nat.zero_le _,h0⟩
  exact ⟨motionOne,motionOne_safe,motionOne_match,motionOne_valid,
    (lt_of_not_ge h0).le,hj⟩
theorem schedules_high (j : ℕ) (hlo : 95 < j) (hj : j ≤ sites) :
    ∃ d : Stage, d.Safe ∧ d.Match ∧ d.Valid ∧ d.lo ≤ j ∧ j ≤ d.hi := by
  by_cases h₁ : j ≤ 175
  · exact ⟨motionThreshold,motionThreshold_safe,motionThreshold_match,motionThreshold_valid,
      hlo.le,h₁⟩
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
    (hr : cnt q 3+cnt q 5+cnt q 4 ≤ d₀+B.natDegree+a+2*(ht P-4*d₀))
    (hcut : 204995*1476+2052*min (ht P-4*d₀) 275225 <
      cnt q 3*1476+cnt q 4*1452+cnt q 5*1428) :
    Γ.card ≤ 299972*E := by
  have ha : a ≤ 21100 := by have := hh.lower; have := hh.cap; omega
  have hc := motion (cnt_le q 3) hn hord hh.upper hr
  have hx := cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
  by_cases hlow : cnt q 5 ≤ 95
  · obtain ⟨e,hs,hm,hv',hl,hj⟩ := schedules_tenth (cnt q 5) hlow
    have hcut' : 204995*1476+2052*(ht P-4*d₀) <
        cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 := by
      rw [min_eq_left (by have := hc.2.2.1; omega)] at hcut
      exact hcut
    have hn' : cnt q 4 ≤ 131073+e.hi := by
      have := hc.2.1; have := hc.2.2.1; omega
    exact e.price_tenth hs hm hh ho hΓ hg hi hu hv hprofile hz he hE hq hj hn' hx
      (hv' _ _ _ _ _ _ _ hl hj ha hc (count_four q) hcut' (e.lower_bound q a))
  · obtain ⟨e,hs,hm,hv',hl,hj⟩ := schedules_high (cnt q 5) (lt_of_not_ge hlow) (cnt_le q 5)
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
    (hb : a+926 ≤ b) (hb' : b ≤ a+5304)
    (hm : m ≤ sites) (hn : n ≤ sites) (hj : j ≤ n) (ht : t+j=n) (hx : n+b ≤ x)
    (ho : d₀+3*x < m+j+n+n) (hi : 2*m+n+2*j ≤ 3*d₀+2*x+3*a+b)
    (hh : motionShared.m*target+motionShared.u*j+motionShared.l*t+motionShared.k*a ≤
      h+motionShared.u*motionShared.μ+motionShared.l*motionShared.ν) :
    motionShared.Accounts a m n j t x h := by
  simp only [Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
    d₀,target,motionShared] at *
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
    Γ.card ≤ 299972*E := by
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

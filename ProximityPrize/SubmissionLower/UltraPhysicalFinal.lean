import ProximityPrize.SubmissionLower.UltraFractionMixed
import ProximityPrize.SubmissionLower.UltraFractionLocalDirect
import ProximityPrize.SubmissionLower.BookRectMetricPoolRoute7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingUltraPhysicalFinal : CommRing Poly5 := inferInstance
open Absolute Tower
variable {u del} {M : P1.ModelAt 35561 u del} {Γ : Finset K} {F : P1.FamilyAt 178827 M Γ}
variable {C : Class4} {f r s g p₀ q₀ : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp} {γ : K}

private lemma scaledGap_pos (tt n k : ℕ) : 0 < scaledGap tt n k := by
  simp [scaledGap]

private lemma scaledGap_le (ht : 0 < tt) {n k : ℕ} (hm : n<4000) :
    scaledGap tt n k ≤ tt*4000 := by
  unfold scaledGap
  have hx : n-k+1 ≤ 4000 := by omega
  calc
    tt*(n-k)+1 ≤ tt*(n-k)+tt := Nat.add_le_add_left (by omega) _
    _ = tt*(n-k+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ tt*4000 := Nat.mul_le_mul_left _ hx

abbrev pointLayerFrac (hp : (liftIdeal (mark M F γ)).IsPrime) (ss tt : ℕ) :
    Layer (liftIdeal (mark M F γ)) :=
  push (push (push (push (push (start hp) (basic 4) tt) (basic 3) tt)
    (basic 2) ss) (basic 1) ss) (basic 0) ss

lemma point_rankFrac (hp : (liftIdeal (mark M F γ)).IsPrime) (htt : 0 < tt)
    (hrat : tt ≤ ss) :
    PaidScaled hp (pointLayerFrac hp ss tt) 5 (120*tt^2*ss^3) tt := by
  have hss : 0 < ss := by omega
  have hl (i) : basic i (pin M F γ i) ∉ liftIdeal (mark M F γ) := by
    rw [pin_move,ite_eq_left rfl];exact Ideal.IsPrime.one_notMem hp
  have hn (i j : Fin 5) (hne : i ≠ j) : basic j (pin M F γ i) = 0 := by
    rw [pin_move,ite_eq_right hne.symm]
  have hz (i) := unlimited hp (pin_mem M F γ i)
  have h₁ := (Tower.readyScaled hp tt).lift htt (le_refl tt) (hz 4) (hl 4)
  have h₂ := h₁.lift htt (le_refl tt) (preserve (hz 3) (hn 3 4 (by decide)) tt) (hl 3)
  have h₃ := h₂.lift hss hrat (preserve (preserve (hz 2) (hn 2 4 (by decide)) tt)
    (hn 2 3 (by decide)) tt) (hl 2)
  have h₄ := h₃.lift hss hrat (preserve (preserve (preserve (hz 1) (hn 1 4 (by decide)) tt)
    (hn 1 3 (by decide)) tt) (hn 1 2 (by decide)) ss) (hl 1)
  have h₅ := h₄.lift hss hrat (preserve (preserve (preserve (preserve (hz 0) (hn 0 4 (by decide)) tt)
    (hn 0 3 (by decide)) tt) (hn 0 2 (by decide)) ss) (hn 0 1 (by decide)) ss) (hl 0)
  have h : 5*ss*(4*ss*(3*ss*(2*tt*(1*tt*1)))) = 120*tt^2*ss^3 := by ring
  rw [←h]; exact h₅

lemma plain_fourFrac (hp : (liftIdeal W).IsPrime) (hd : d5 W = 1)
    (hb : baseOf (R₀.floor m) W) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hrat : tt ≤ ss) :
    ∃ I : Layer (liftIdeal W), PaidScaled hp I 4 (24*ss^4) tt ∧ AtFrac (W:=W) I R₀ ss tt m := by
  have hss : 0 < ss := by omega
  obtain ⟨t,q,hq,_,hu⟩ := pick_basic (S:=∅) hp hd.le (by simp)
  obtain ⟨v,r,hr,hv,hv'⟩ := pick_basic (S:={t}) hp hd.le (by simp)
  obtain ⟨z,s,hs,hz,hz'⟩ := pick_basic (S:={t,v}) hp hd.le (card_le_two)
  obtain ⟨D,hD,w,hw,ha,ha'⟩ := pick_end (S:={t,v,z}) hp hd.le (card_le_three)
  have hv₁ := (Tower.readyScaled hp tt).lift hss hrat (unlimited hp hq) hu
  have hv₂ := hv₁.lift hss hrat (preserve (unlimited hp hr) (hv t (by simp)) ss) hv'
  have hv₃ := hv₂.lift hss hrat (preserve (preserve (unlimited hp hs)
    (hz t (by simp)) ss) (hz v (by simp)) ss) hz'
  have hv₄ := hv₃.lift hss hrat (preserve (preserve (preserve (unlimited hp hw)
    (ha t (by simp)) ss) (ha v (by simp)) ss) (ha z (by simp)) ss) ha'
  have h0 : AtFrac (W:=W) (start hp) R₀ ss tt m := AtFrac.start hp hy le_rfl hb
  have h1 : AtFrac (W:=W) (push (start hp) (basic t) ss) R₀ ss tt m := h0.push (OpBudget.scalar (ss:=ss) (tt:=tt) (.inr ⟨t,rfl⟩))
  have h2 : AtFrac (W:=W) (push (push (start hp) (basic t) ss) (basic v) ss) R₀ ss tt m := h1.push (OpBudget.scalar (ss:=ss) (tt:=tt) (.inr ⟨v,rfl⟩))
  have h3 : AtFrac (W:=W) (push (push (push (start hp) (basic t) ss) (basic v) ss) (basic z) ss) R₀ ss tt m := h2.push (OpBudget.scalar (ss:=ss) (tt:=tt) (.inr ⟨z,rfl⟩))
  refine ⟨_,?_,h3.push (OpBudget.scalar hD)⟩
  rw [show 24*ss^4 = 4*ss*(3*ss*(2*ss*(1*ss*1))) by ring]
  exact hv₄

lemma MixedFlowFrac.broadFixed (hy : MixedFlowFrac R₀ ss tt m) (htt : 0 < tt)
    (hrat : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s) (hg : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hd : d5 W = 1) (hmax : m < 4000)
    (ha : a ≤ m) (hbb : b ≤ m) (hn : n ≤ m)
    (hpay : 10001*ss^4*j ≤ 10000*(scaledGap tt m 0 * scaledGap tt m a *
      scaledGap tt m b * scaledGap tt m n)) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have hss : 0 < ss := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨I,hI,ht⟩ := plain_fourFrac hP hd hb hy htt hrat
  apply hL.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  apply hI.fee4Direct (by positivity) htt (ht.obtain h₀.head (Nat.zero_le _)) (scaledGap_pos _ _ _)
    (ht.obtain h₀.mid ha) (scaledGap_pos _ _ _) (ht.obtain h₀.tail hbb)
    (scaledGap_pos _ _ _) (ht.obtain hg hn) (scaledGap_pos _ _ _) ?_ ?_ hj
  · have h1 := scaledGap_le htt (k:=0) hmax
    have h2 := scaledGap_le htt (k:=a) hmax
    have h3 := scaledGap_le htt (k:=b) hmax
    have h4 := scaledGap_le htt (k:=n) hmax
    omega
  · convert Nat.mul_le_mul_left 24 hpay using 1 <;> ring

lemma DeepFrac.fiveFixed (h : DeepFrac R₀ ss tt m) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hrat : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s)
    (hp₀ : p₀ ∈ R₀.floor n) (hq₀ : q₀ ∈ R₀.floor m)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hL : Warrants (mark M F γ) [f,r,s,p₀,q₀] l) (hmax : m < 4000)
    (ha : a ≤ m) (hbb : b ≤ m) (hn : n ≤ m)
    (hpay : 10001*ss^3*tt*j ≤ 10000*(scaledGap tt m 0 * scaledGap tt m a *
      scaledGap tt m b * scaledGap tt m n)) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have hss : 0 < ss := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have ht0 : AtFrac (W:=mark M F γ) (start hP) R₀ ss tt m := AtFrac.start hP hy le_rfl hb
  have ht1 : AtFrac (W:=mark M F γ) (push (start hP) (basic 4) tt) R₀ ss tt m := ht0.push (OpBudget.label (ss:=ss) (tt:=tt) 4 (by decide))
  have ht2 : AtFrac (W:=mark M F γ) (push (push (start hP) (basic 4) tt) (basic 3) tt) R₀ ss tt m := ht1.push (OpBudget.label (ss:=ss) (tt:=tt) 3 (by decide))
  have ht3 : AtFrac (W:=mark M F γ) (push (push (push (start hP) (basic 4) tt) (basic 3) tt) (basic 2) ss) R₀ ss tt m := ht2.push (OpBudget.scalar (ss:=ss) (tt:=tt) (.inr ⟨2,rfl⟩))
  have ht4 : AtFrac (W:=mark M F γ) (push (push (push (push (start hP) (basic 4) tt) (basic 3) tt) (basic 2) ss) (basic 1) ss) R₀ ss tt m := ht3.push (OpBudget.scalar (ss:=ss) (tt:=tt) (.inr ⟨1,rfl⟩))
  have ht : AtFrac (pointLayerFrac hP ss tt) R₀ ss tt m :=
    ht4.push (OpBudget.scalar (.inr ⟨0,rfl⟩))
  have hh0 : BottomScaled (start hP) tt := BottomScaled.start hP tt
  have hh1 : BottomScaled (push (start hP) (basic 4) tt) tt := hh0.push (D:=basic 4) (le_refl tt)
  have hh2 : BottomScaled (push (push (start hP) (basic 4) tt) (basic 3) tt) tt := hh1.push (D:=basic 3) (le_refl tt)
  have hh3 : BottomScaled (push (push (push (start hP) (basic 4) tt) (basic 3) tt) (basic 2) ss) tt := hh2.push (D:=basic 2) hrat
  have hh4 : BottomScaled (push (push (push (push (start hP) (basic 4) tt) (basic 3) tt) (basic 2) ss) (basic 1) ss) tt := hh3.push (D:=basic 1) hrat
  have hbottom : BottomScaled (pointLayerFrac hP ss tt) tt := hh4.push (D:=basic 0) hrat
  have hq : pack BaseField q₀ ∈ (pointLayerFrac hP ss tt).part tt :=
    hbottom (mem_pack.mpr (hb _ hq₀))
  apply hL.length hp
  have ht5 : Ideal.ofList [f,r,s,p₀,q₀] = Ideal.span {f,r,s,p₀,q₀} := by
    rw [show [f,r,s,p₀,q₀] = [f,r,s,p₀] ++ [q₀] from rfl,Ideal.ofList_append,
      of_four,Ideal.ofList_singleton,Rect.quad,trio_span,←Ideal.span_union,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht5,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  apply (point_rankFrac hP htt hrat).fee5Direct (by positivity) htt
    (ht.obtain h₀.head (Nat.zero_le _)) (scaledGap_pos _ _ _)
    (ht.obtain h₀.mid ha) (scaledGap_pos _ _ _) (ht.obtain h₀.tail hbb)
    (scaledGap_pos _ _ _) (ht.obtain hp₀ hn) (scaledGap_pos _ _ _) hq ?_ ?_ hj
  · have h1 := scaledGap_le htt (k:=0) hmax
    have h2 := scaledGap_le htt (k:=a) hmax
    have h3 := scaledGap_le htt (k:=b) hmax
    have h4 := scaledGap_le htt (k:=n) hmax
    omega
  · convert Nat.mul_le_mul_left (120*tt) hpay using 1 <;> ring

lemma DeepFrac.five (h : DeepFrac R₀ ss tt m) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hrat : tt ≤ ss)
    (h₀ : RecordAt R₀ (mark M F γ) a b f r s)
    (hp₀ : p₀ ∈ R₀.floor n) (hq₀ : q₀ ∈ R₀.floor m)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hL : Warrants (mark M F γ) [f,r,s,p₀,q₀] l) (hmax : m < 4000)
    (ha : a ≤ m) (hbb : b ≤ m) (hn : n ≤ m)
    (hpay : 10001*ss^3*tt*j ≤ 10000*(scaledGap tt m 0 * scaledGap tt m a *
      scaledGap tt m b * scaledGap tt m n)) : j ≤ l :=
  DeepFrac.fiveFixed h hy htt hrat ⟨h₀.head,h₀.mid,h₀.tail⟩ hp₀ hq₀ hb hL hmax ha hbb hn hpay

end Ladder
end Rect
end
end Koala7054

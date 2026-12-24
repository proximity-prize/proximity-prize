import ProximityPrize.SubmissionLower.UltraFractionLocalDirect
import ProximityPrize.SubmissionLower.UltraFractionMixed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators ENat
noncomputable section
open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
namespace Rect
namespace Ladder
open Absolute Tower
local instance ultraFracDeepRing : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {C : Class4} {f r s g : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}
variable {x y p : Jets5} {t : Fin 5}

lemma scaledGap_pos : 0 < scaledGap tt n k := by unfold scaledGap;omega
lemma scaledGap_le (htt : 0 < tt) (hn : n < 4000) : scaledGap tt n k ≤ tt*4000 := by
  unfold scaledGap
  calc
    tt*(n-k)+1 ≤ tt*n+tt := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) htt
    _ = tt*(n+1) := by ring
    _ ≤ tt*4000 := Nat.mul_le_mul_left _ (by omega)
lemma scaledGap_zero : scaledGap tt n 0 = tt*n+1 := by simp [scaledGap]

lemma DeepFrac.fullScaled (h : DeepFrac R₀ ss tt m) (hss : tt ≤ ss) (hj : j ≤ m)
    (hkj : k ≤ j) (hb : baseOf (R₀.floor j) V) (hf : f ∈ R₀.floor k) (t : Fin 5) :
    van t (liftIdeal V) tt tt ss (scaledGap tt j k) (pack BaseField f) := by
  intro r s l hrs
  have h' := h hj hb hf (List.replicate l t ++ (List.replicate r 3 ++ List.replicate s 4)) hkj (by
    rw [wordWtFrac_append,wordWtFrac_append,wordWtFrac_copies,wordWtFrac_copies,wordWtFrac_copies]
    change stepWtFrac ss tt t * l + (tt*r + tt*s) ≤ tt*(j-k)
    have hw := Nat.mul_le_mul_right l (stepWtFrac_le hss t)
    unfold scaledGap at hrs
    omega)
  rw [iterateD_append,iterateD_append,iterateD_copies,iterateD_copies,iterateD_copies] at h'
  exact h'

lemma DeepFrac.bill3Fixed (h : DeepFrac R₀ ss tt m) (htt : 0 < tt) (hss : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m) (ha : a ≤ n) (hbn : b ≤ n)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hw : transverse3 W) (hmax : n < 4000)
    (hpay : 10001*ss*tt^2*j ≤ 10000*((tt*n+1)*(tt*(n-a)+1)*(tt*(n-b)+1))) : j ≤ l := by
  have hsp : 0 < ss := htt.trans_le hss
  by_cases hj : 0 < j
  swap
  · omega
  obtain ⟨⟨x,y,hxy⟩,t,_,p,ht⟩ := hw
  have hp := hL.path.stop
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  have he : scaledGap tt n b+scaledGap tt n a+scaledGap tt n 0 ≤ tt*16000 := by
    have h₁ : scaledGap tt n b ≤ tt*4000 := scaledGap_le htt hmax
    have h₂ : scaledGap tt n a ≤ tt*4000 := scaledGap_le htt hmax
    have h₃ : scaledGap tt n 0 ≤ tt*4000 := scaledGap_le htt hmax
    omega
  have herr := scaledError (k:=3) he (by decide +kernel)
  have hhpay : 10001*(6*tt*tt*ss)*j ≤ 10000*(6*scaledGap tt n 0*scaledGap tt n a*scaledGap tt n b) := by
    unfold scaledGap
    rw [Nat.sub_zero]
    convert Nat.mul_le_mul_left 6 hpay using 1 <;> ring
  have hcorr := directCorrection (P:=tt*p7000) (q:=scaledGap tt n b+scaledGap tt n a+scaledGap tt n 0)
    (k:=3) (c:=6*tt*tt*ss) (v:=6*scaledGap tt n 0*scaledGap tt n a*scaledGap tt n b)
    (by positivity) (by positivity) hj herr hhpay
  exact weighted_lengthScaled hxy ht htt htt (htt.trans_le hss) le_rfl le_rfl
    (Nat.mul_le_mul_right _ hss)
    (h.fullScaled hss hn (Nat.zero_le n) hb h₀.head t) scaledGap_pos
    (h.fullScaled hss hn ha hb h₀.mid t) scaledGap_pos
    (h.fullScaled hss hn hbn hb h₀.tail t) scaledGap_pos (by simpa only [Nat.add_assoc] using hcorr)

lemma DeepFrac.flatFixed (h : DeepFrac R₀ ss tt m) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hss : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m) (ha : a ≤ n) (hbn : b ≤ n)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 4) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*ss^2*tt*j ≤ 10000*((tt*n+1)*(tt*(n-a)+1)*(tt*(n-b)+1))) : j ≤ l := by
  have hsp : 0 < ss := htt.trans_le hss
  by_cases hj : 0 < j
  swap
  · omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,hu,v,hv,he₁,h₂⟩ := Tower.Four.first hP hw.le
  obtain ⟨D,hD',q,hq,hqv,hqu,hqD⟩ := Tower.Four.second hP hw.le hu
  have h₁ := (Tower.readyScaled hP tt).lift htt le_rfl (unlimited hP hz)
    (show basic 4 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift (htt.trans_le hss) hss (preserve (unlimited hP hv) he₁ tt) h₂
  have hq' := hv'.lift (htt.trans_le hss) hss (preserve (preserve (unlimited hP hq) hqv tt) hqu ss) hqD
  rw [show (1+1+1)*ss*((1+1)*ss*(1*tt*1)) = 6*tt*ss*ss by ring] at hq'
  have ht : AtFrac (W:=W) (push (push (push (Tower.start hP) (basic 4) tt) (basic u) ss) D ss) R₀ ss tt n :=
    AtFrac.push (AtFrac.push (AtFrac.push (AtFrac.start hP hy hn hb) (OpBudget.label 4 (by decide)))
      (OpBudget.scalar (.inr ⟨u,rfl⟩))) (OpBudget.scalar hD')
  have he : scaledGap tt n b+scaledGap tt n a+scaledGap tt n 0 ≤ tt*16000 := by
    have h₁ : scaledGap tt n b ≤ tt*4000 := scaledGap_le htt hmax
    have h₂ : scaledGap tt n a ≤ tt*4000 := scaledGap_le htt hmax
    have h₃ : scaledGap tt n 0 ≤ tt*4000 := scaledGap_le htt hmax
    omega
  have hhpay : 10001*(6*tt*ss*ss)*j ≤ 10000*(6*scaledGap tt n 0*scaledGap tt n a*scaledGap tt n b) := by
    unfold scaledGap
    rw [Nat.sub_zero]
    convert Nat.mul_le_mul_left 6 hpay using 1 <;> ring
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  exact hq'.fee3Direct (by positivity) htt (ht.obtain h₀.head (Nat.zero_le n)) scaledGap_pos
    (ht.obtain h₀.mid ha) scaledGap_pos (ht.obtain h₀.tail hbn) scaledGap_pos he hhpay hj

lemma DeepFrac.columnFixed (h : DeepFrac R₀ ss tt m) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hss : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m) (ha : a ≤ n) (hbn : b ≤ n)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 3) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*ss^2*tt*j ≤ 10000*((tt*n+1)*(tt*(n-a)+1)*(tt*(n-b)+1))) : j ≤ l := by
  have hsp : 0 < ss := htt.trans_le hss
  by_cases hj : 0 < j
  swap
  · omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,⟨v,hv,he₁,h₂⟩,D,hD',q,hq,hqv,hqu,hqD⟩ := Tower.Four.others hP hw.le 3
  have h₁ := (Tower.readyScaled hP tt).lift htt le_rfl (unlimited hP hz)
    (show basic 3 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift (htt.trans_le hss) hss (preserve (unlimited hP hv) he₁ tt) h₂
  have hq' := hv'.lift (htt.trans_le hss) hss (preserve (preserve (unlimited hP hq) hqv tt) hqu ss) hqD
  rw [show (1+1+1)*ss*((1+1)*ss*(1*tt*1)) = 6*tt*ss*ss by ring] at hq'
  have ht : AtFrac (W:=W) (push (push (push (Tower.start hP) (basic 3) tt) (basic u) ss) D ss) R₀ ss tt n :=
    AtFrac.push (AtFrac.push (AtFrac.push (AtFrac.start hP hy hn hb) (OpBudget.label 3 (by decide)))
      (OpBudget.scalar (.inr ⟨u,rfl⟩))) (OpBudget.scalar hD')
  have he : scaledGap tt n b+scaledGap tt n a+scaledGap tt n 0 ≤ tt*16000 := by
    have h₁ : scaledGap tt n b ≤ tt*4000 := scaledGap_le htt hmax
    have h₂ : scaledGap tt n a ≤ tt*4000 := scaledGap_le htt hmax
    have h₃ : scaledGap tt n 0 ≤ tt*4000 := scaledGap_le htt hmax
    omega
  have hhpay : 10001*(6*tt*ss*ss)*j ≤ 10000*(6*scaledGap tt n 0*scaledGap tt n a*scaledGap tt n b) := by
    unfold scaledGap
    rw [Nat.sub_zero]
    convert Nat.mul_le_mul_left 6 hpay using 1 <;> ring
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  exact hq'.fee3Direct (by positivity) htt (ht.obtain h₀.head (Nat.zero_le n)) scaledGap_pos
    (ht.obtain h₀.mid ha) scaledGap_pos (ht.obtain h₀.tail hbn) scaledGap_pos he hhpay hj

lemma DeepFrac.unconditionalFixed (h : DeepFrac R₀ ss tt m) (hy : MixedFlowFrac R₀ ss tt m)
    (htt : 0 < tt) (hss : tt ≤ ss)
    (h₀ : Pool.Inputs R₀ a b f r s) (hv : g ∈ R₀.floor n)
    (ha : a ≤ m) (hbn : b ≤ m) (hn : n ≤ m)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hw : d5 W = 1) (hx : ∃ x y, Axes (liftIdeal W) x y) (hmax : m < 4000)
    (hpay : 10001*ss^2*tt^2*j ≤ 10000*((tt*m+1)*(tt*(m-a)+1)*(tt*(m-b)+1)*(tt*(m-n)+1))) : j ≤ l := by
  have hsp : 0 < ss := htt.trans_le hss
  by_cases hj : 0 < j
  swap
  · omega
  obtain ⟨x,y,hxy⟩ := hx
  obtain ⟨t,hti,p,ht⟩ := Absolute.first hxy.prime hw.le
  obtain ⟨D,hD,q,hq⟩ := Absolute.second hxy.prime hw.le hti
  have hp := hL.path.stop
  have hr := rectLayer_rank hxy ht htt hss
  have hh := hr.lift (htt.trans_le hss) hss
    (preserve (preserve (preserve (unlimited hxy.prime hq.mem) hq.v tt) hq.z tt) hq.other ss) hq.live
  rw [show (3+1)*ss*(6*tt*tt*ss)=24*tt*tt*ss*ss by ring] at hh
  have ht' : AtFrac (W:=W) (push (rectLayer hxy.prime t tt tt ss) D ss) R₀ ss tt m := by
    unfold rectLayer
    exact AtFrac.push (AtFrac.push (AtFrac.push (AtFrac.push (AtFrac.start hxy.prime hy le_rfl hb)
      (OpBudget.label 4 (by decide))) (OpBudget.label 3 (by decide))) (OpBudget.scalar (.inr ⟨t,rfl⟩))) (OpBudget.scalar hD)
  have he : scaledGap tt m n+scaledGap tt m b+scaledGap tt m a+scaledGap tt m 0 ≤ tt*16000 := by
    have h₁ : scaledGap tt m n ≤ tt*4000 := scaledGap_le htt hmax
    have h₂ : scaledGap tt m b ≤ tt*4000 := scaledGap_le htt hmax
    have h₃ : scaledGap tt m a ≤ tt*4000 := scaledGap_le htt hmax
    have h₄ : scaledGap tt m 0 ≤ tt*4000 := scaledGap_le htt hmax
    omega
  have hhpay : 10001*(24*tt*tt*ss*ss)*j ≤ 10000*(24*scaledGap tt m 0*scaledGap tt m a*scaledGap tt m b*scaledGap tt m n) := by
    unfold scaledGap
    rw [Nat.sub_zero]
    convert Nat.mul_le_mul_left 24 hpay using 1 <;> ring
  apply hL.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  exact hh.fee4Direct (by positivity) htt (ht'.obtain h₀.head (Nat.zero_le m)) scaledGap_pos
    (ht'.obtain h₀.mid ha) scaledGap_pos (ht'.obtain h₀.tail hbn) scaledGap_pos
    (ht'.obtain hv hn) scaledGap_pos he hhpay hj

end Ladder
end Rect
end
end Koala7054

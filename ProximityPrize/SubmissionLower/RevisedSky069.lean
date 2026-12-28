-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedSky068
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBundleBudget -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
open Pressure (cnt)
theorem slack {e b D n r : ℕ} (he : 10653532170 ≤ e) (hb : 998 ≤ b)
    (hd : D ≤ 131071+b)
    (hc : 11890000000 ≤ 53790*n + 66650*r) :
    262144*(903*(330*e+1)) + n*(585*(330*e+1)+660*e) + r*(831*(330*e+1)+5620*e) +
      (Pole.size 74 (330*e) 1 b + Pole.size 74 (330*e) p b) + (330*e+1)*(D*2775) <
      (330*e+1)*(75*(74*b+74*b+(178344*42+(10*n+14*r)))) := by
  rw [size74,size74]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hce := Nat.mul_le_mul_right e hc
  have hbe := Nat.mul_le_mul_left (b-998) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 10653532170 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*10653532170 + 998*e ≤ b*e + 998*10653532170 := by omega
  linarith only [hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r]
def height (b : ℕ) (q : I → ℕ) := 74*b+74*b+(178344*42+(10*cnt q 3+14*cnt q 4))
theorem sum_cap (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i)) :
    (∑ i, (A i).cap) = 10*cnt q 3+14*cnt q 4 := by
  have hu (i : I) : (A i).cap =
      (if 3 ≤ q i then 10 else 0) + (if 4 ≤ q i then 14 else 0) := by
    rw [(hf i).cap,bonus]
    split_ifs <;> omega
  simp_rw [hu]
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,Nat.mul_comm _ 10,Nat.mul_comm _ 14]
  rfl
theorem budget (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i))
    {b D : ℕ} (he : 10653532170 ≤ e) (hb : 998 ≤ b) (hd : D ≤ 131071+b)
    (hc : 11890000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    (∑ i, (A i).bill 74 (330*e) D (height b q) 42) +
      (Pole.size 74 (330*e) 1 b + Pole.size 74 (330*e) p b) <
      finrank L (Series 74 (330*e) D (height b q)) := by
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    local_bill (A i) (q i) (hf i) _ _) _) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((slack he hb hd hc).trans_le (finrank_lower74 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.bundle_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Bundle e) (he : 10653532170 ≤ e) {q : I → ℕ}
    (hf : ∀ i, (A i).Fits (q i))
    (hc : 11890000000 ≤ 53790*cnt q 3+66650*cnt q 4)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 214731*e+74 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 998 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Bundle.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Bundle.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Bundle.height B.natDegree q
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Bundle.interpolation_poles P R A hinj hp hr hpr 74 (330*e) D 42
    178344 L₀ (by rw [hP,hR,Bundle.sum_cap A hf]; exact le_rfl)
    (by rw [hP,hR]; exact Bundle.budget A hf he hb (Nat.sub_le ..) hc)
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzBundleFlex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Bundle
open Pressure (cnt)
theorem flex_slack {e b D n r : ℕ} (he : 2130706434 ≤ e) (hb : 998 ≤ b)
    (hd : D ≤ 131071+b)
    (hc : 11999000000 ≤ 53790*n + 66650*r) :
    262144*(903*(330*e+1)) + n*(585*(330*e+1)+660*e) + r*(831*(330*e+1)+5620*e) +
      (Pole.size 74 (330*e) 1 b + Pole.size 74 (330*e) p b) + (330*e+1)*(D*2775) <
      (330*e+1)*(75*(74*b+74*b+(178344*42+(10*n+14*r)))) := by
  rw [size74,size74]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hce := Nat.mul_le_mul_right e hc
  have hbe := Nat.mul_le_mul_left (b-998) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 2130706434 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*2130706434 + 998*e ≤ b*e + 998*2130706434 := by omega
  linarith only [hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r]
theorem flex_budget (A : I → Bundle e) {q : I → ℕ} (hf : ∀ i, (A i).Fits (q i))
    {b D : ℕ} (he : 2130706434 ≤ e) (hb : 998 ≤ b) (hd : D ≤ 131071+b)
    (hc : 11999000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    (∑ i, (A i).bill 74 (330*e) D (height b q) 42) +
      (Pole.size 74 (330*e) 1 b + Pole.size 74 (330*e) p b) <
      finrank L (Series 74 (330*e) D (height b q)) := by
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    local_bill (A i) (q i) (hf i) _ _) _) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hc).trans_le (finrank_lower74 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.bundle_flex (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Bundle e) (he : 2130706434 ≤ e) {q : I → ℕ}
    (hf : ∀ i, (A i).Fits (q i))
    (hc : 11999000000 ≤ 53790*cnt q 3+66650*cnt q 4)
    (hx : ∀ i, (A i).base.x = anchor i) (hy : ∀ i, (A i).base.y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 214731*e+74 := by
  have hinj : Function.Injective (fun i => (A i).base.x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 998 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P (Bundle.grid A) := fun i => by rw [hx]; exact hu i
  have hr : avoids R (Bundle.grid A) := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := Bundle.height B.natDegree q
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := Bundle.interpolation_poles P R A hinj hp hr hpr 74 (330*e) D 42
    178344 L₀ (by rw [hP,hR,Bundle.sum_cap A hf]; exact le_rfl)
    (by rw [hP,hR]; exact Bundle.flex_budget A hf he hb (Nat.sub_le ..) hc)
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzGermBundle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem delta_ne (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) (i : I) (hm : (raw g z).eval (anchor i) ≠ symbol r i) :
    (delta (frame r B V F w i) (raw f z) (label z)).eval 0 ≠ 0 := by
  intro he
  rw [delta,Polynomial.eval_sub,Polynomial.eval_C,taylor_0,sub_eq_zero] at he
  let u := P1.node i
  have hs : B.eval u ≠ 0 := h.sites i
  have hf : (F z).eval u ≠ 0 := h.safe z hz i
  change ((f z).map label).eval (label u) =
    label (((F 0).eval u * r i - w*(V%B).eval u)/B.eval u) +
      label (((F 1 - F 0).eval u * r i + (V%B).eval u)/B.eval u)*label z at he
  rw [Polynomial.eval_map_apply,← map_mul,← map_add] at he
  have he' := label.injective he
  rw [div_mul_eq_mul_div,← add_div,eq_div_iff hs] at he'
  have hb := congrArg (Polynomial.eval u) (ho z hz)
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C] at hb
  apply hm
  change ((g z).map label).eval (label u) = label (r i)
  rw [Polynomial.eval_map_apply]
  apply congrArg label
  apply mul_left_cancel₀ hf
  have hm' : (F z).eval u * r i =
      (F 0).eval u * r i + z*(F 1 - F 0).eval u * r i := by
    rw [h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,add_mul]
  rw [hm']
  linear_combination he' - hb
def selected (g : Decoders) (Γ : Finset K) (u : Polynomial L) (x : L) : Prop :=
  ∃ z ∈ Γ, u = raw g z ∧ x = label z
variable {P : Panel} {q : I → ℕ} {E : ℕ}
theorem sample_match (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (i : I) :
    let A := frame r B V F w i
    Stamp.Samples (A.move P) (anchor i) (symbol r i) (head A B V F w)
      (post A B) (selected g Γ) := by
  let A := frame r B V F w i
  dsimp only
  rintro _ _ ⟨z,hz,rfl,rfl⟩ hm
  refine ⟨delta A (raw f z) (label z),delta_ne ho h (hΓ hz) i hm,?_,pour_head A h ho (hΓ hz)⟩
  rw [moved,hp z hz,map_zero]
theorem possible (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact (frame r B V F w) P q) (i : I) :
    Bundle.Possible (anchor i) (symbol r i) (E+2) (q i) (selected g Γ) := by
  let A := frame r B V F w i
  have ht : q i ≤ 4 := by
    by_contra! hh'
    exact Apex.apex_order A hi hu.le hv hb ((pow_dvd_pow _ hh').trans (hh.vanish i))
  have hw : degreeOf 3 (A.move P) ≤ E := (A.move_seed P).trans (by omega)
  have hg := sample_match ho h hΓ hp i
  have hq := hh.vanish i
  rcases show q i ≤ 2 ∨ q i = 3 ∨ q i = 4 by omega with hlo|h3|h4
  · exact Bundle.possible_low hlo
  · rw [h3] at hq ⊢
    exact Stamp.local_three (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
  · rw [h4] at hq ⊢
    exact Stamp.local_four (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
theorem apply_bundle (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hh : Exact (frame r B V F w) P q)
    (hc : 11999000000 ≤ 53790*cnt q 3+66650*cnt q 4) :
    Γ.card ≤ 214731*(E+2)+74 := by
  have ht := possible ho h hΓ hp hi hu hv hb he hh
  unfold Bundle.Possible at ht
  choose A hx hy hf hw using ht
  exact h.bundle_flex hΓ A (by omega) hf hc hx hy
    fun z hz i => hw i _ _ ⟨z,hz,rfl,rfl⟩
end Germ
end Pressure
end Quartz72
end
end

/- QuartzWideLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem local_lower {d : ℕ} (hd : d ≤ 5) :
    49000 ≤ area 96 23 (75-d) +
      (if 3 ≤ d then 1476 else 0) + (if 4 ≤ d then 1476 else 0) +
      (if 5 ≤ d then 1476 else 0) := by
  by_cases hv : d ≤ 2
  · have h : area 96 23 73 ≤ area 96 23 (75-d) := Plan.area_mono (by omega)
    rw [area₂] at h
    exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  rcases show d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl
  · rw [show 75-3 = 72 by decide,area₃]; decide
  · rw [show 75-4 = 71 by decide,area₄]; decide
  · rw [show 75-5 = 70 by decide,area₅]; decide
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideTotal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem total_fee : plan.fullFee = 14064025600 := by
  simp only [Scheme.fullFee,plan,area_large,sum_const,card_univ,IRSProfile.card_index,
    smul_eq_mul]
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWide -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem sharp_lower {d : ℕ} (hd : d ≤ 5) :
    49000 ≤ area 96 23 (75-d) + (if 3 ≤ d then 1476 else 0) +
      (if 4 ≤ d then 1452 else 0) + (if 5 ≤ d then 1428 else 0) := by
  by_cases hv : d ≤ 2
  · have h : area 96 23 73 ≤ area 96 23 (75-d) := Plan.area_mono (by omega)
    rw [area₂] at h
    exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  rcases show d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl
  · rw [show 75-3 = 72 by decide,area₃]; decide
  · rw [show 75-4 = 71 by decide,area₄]; decide
  · rw [show 75-5 = 70 by decide,area₅]; decide
theorem sharp_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    12845056000 ≤ (∑ i, area 96 23 (75-q i)) +
      ((univ.filter fun i => 3 ≤ q i).card * 1476 + (univ.filter fun i => 4 ≤ q i).card * 1452 +
        (univ.filter fun i => 5 ≤ q i).card * 1428) := by
  have h := sum_le_sum (s := univ) fun i _ => sharp_lower (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ,hi] at h
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact h
theorem sharp_fee {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    12845056000 ≤ plan.subFee q + (cnt q 3*1476+cnt q 4*1452+cnt q 5*1428) :=
  sharp_generic (by rw [IRSProfile.card_index]) hq
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
theorem comparison {E e u v : ℕ} (hE : 2130706434 ≤ E) (he : e ≤ E)
    (hb : u ≤ 11990200712) (hs : u + 551908600 ≤ v) :
    (198*E-e)*u + (198*E+100)*14064025600 <
    198*E*13514904550 + (198*E-e-100)*v := by
  have h := Nat.mul_le_mul_left (198*E-e-100) hs
  rw [Nat.mul_add,Nat.sub_mul] at h
  have h' := Nat.mul_le_mul_right 551908600
    (show 197*E-100 ≤ 198*E-e-100 by omega)
  rw [Nat.sub_mul] at h'
  omega
theorem bound {q : I → ℕ} {E e H : ℕ} (hE : 2130706434 ≤ E) (he : e ≤ E)
    (hq : ∀ i, q i ≤ 5) (hh : 4*d₀ ≤ H)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205248*1476 + 2052*min (H-4*d₀) 268700) :
    (198*E-e)*layers (plan.B-4) (plan.w-1) (depth-H) + (198*E+plan.B)*plan.fullFee <
      198*E*layers plan.B plan.w depth + (198*E-e-plan.B)*plan.subFee q := by
  let x := min (H-4*d₀) 268700
  have hd := depth_linear (x := x) (min_le_right ..)
  have ht : layers 96 23 (depth-H) ≤ layers 96 23 (depth-(4*d₀+x)) :=
    layers_mono (Nat.sub_le_sub_left (by unfold x; omega) _)
  have ht' := sharp_fee hq
  change _ ≤ 205248*1476 + 2052*x at hc
  rw [total_fee,show plan.B = 100 by rfl,show plan.w = 24 by rfl,depth_large,
    show 100-4=96 by decide,show 24-1=23 by decide]
  exact comparison hE he (ht.trans (by omega)) (by omega)
theorem floor {A : I → Frame} {F : Polynomial L} {z : L} (hh : target ≤ score A F z) :
    depth ≤ plan.credit A F z := by
  change depth ≤ ∑ i, if (A i).hit F z then 75 else 0
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left 75 hh
end Wide
theorem GridData.wide {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K}
    {E : ℕ} {P : Panel} {q : I → ℕ}
    (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hq : ∀ i, q i ≤ 5)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205248*1476 + 2052*min (ht P-4*d₀) 268700) :
    Γ.card ≤ 338085*E := by
  have h := hg.reach hi hu hv hh hz he (p := Wide.plan) (by exact ⟨by decide,by decide⟩)
    (by decide) (fun z hz => Wide.floor (hg.hits z hz))
    (Wide.bound hE he hq (quartic_ht hu) hc)
  change 10000*Γ.card ≤ 10000*172+10000*(198*E+24*E+172)+89000*171*(198*E+24*E+172) at h
  omega
end Pressure
end Quartz72
end
end

/- QuartzGermTight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem offset {n₃ n₄ n₅ H : ℕ} (h₃ : n₃ ≤ sites) (h₄ : n₄ ≤ sites) (h₅ : n₅ = 0)
    (hh : n₃ ≤ H - 3*d₀) (ht : 4*d₀ ≤ H)
    (hc : ¬11999000000 ≤ 53790*n₃+66650*n₄) :
    n₃*1476+n₄*1452+n₅*1428 ≤ 205248*1476 + 2052*min (H-4*d₀) 268700 := by
  unfold sites at h₃ h₄
  unfold d₀ at *
  omega
theorem tight {P : Panel} {E : ℕ} (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 2)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E) :
    Γ.card ≤ 338085*E := by
  obtain ⟨q,hq,hh⟩ := exists_profile₄ (frame r B V F w) hi hu.le hv
  by_cases hc : 11999000000 ≤ 53790*cnt q 3+66650*cnt q 4
  · have h₀ := apply_bundle ho h hΓ hp hi hu hv hb.le he hE hh hc
    omega
  by_cases h₁ : Solves (raw f) Γ (tip P)
  · have hm : degreeOf 1 (tip P) = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le))
    have hz : degreeOf 3 (tip P) ≤ E :=
      (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
    have hl : degreeOf 0 (tip P) ≤ 2 := (degree0 _).trans ((tip_deg P).trans (by omega))
    have ht := hg.values (Subset.refl _) (tip_ne hb) hm hl hz le_rfl (by decide) h₁
    omega
  unfold Solves at h₁
  push Not at h₁
  obtain ⟨y,hy,h₁⟩ := h₁
  have ht := tip_cap₄ hh hg.injective (hg.degree y hy) h₁ hb.le hv.le
  have hm : cnt q 5 = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hh' => ?_)
    have hs : 5 ≤ q i := (mem_filter.mp hh').2
    exact Apex.apex_order _ hi hu.le hv hb.le ((pow_dvd_pow _ hs).trans (hh.vanish i))
  exact hg.wide hi hu hv hh hp hE (by omega) hq
    (offset (cnt_le _ _) (cnt_le _ _) hm ht (quartic_ht hu) hc)
end Germ
end Pressure
end Quartz72
end
end

/- QuartzFanBound -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {f : Decoders} {E n J : ℕ}
def Last (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (w : K) (E n J : ℕ) : Prop :=
  ∀ {f : Decoders} {Γ : Finset K} {P : Panel},
    Output B V F g f w t → Γ ⊆ t → GridData (frame r B V F w) (raw f) Γ →
    Solves (raw f) Γ P → Irreducible P → jdeg P = 4 → degreeOf 1 P = 1 →
    degreeOf 0 (slope P) = 3 → degreeOf 3 P + 4 ≤ E → 3 ≤ n →
    Γ.card ≤ J*E
theorem quartic_piece (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hp : Solves (raw f) Γ P) (hi : Irreducible P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ n)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hJ : 338085 ≤ J) (hl : Last r g t B V F w E n J) :
    Γ.card ≤ J*E := by
  have ht := bank_transfer h ho
  have hj := Nat.mul_le_mul_right E hJ
  by_cases hu' : jdeg P ≤ 3
  · have hE' : 42614129160 ≤ 21*E := by omega
    have hc := hg.full hE' (fun hs => ht.weakPrices h hE' (hs.trans hΓ))
      hi.ne_zero hv.le hu' (by omega) hp
    omega
  have hu₄ : jdeg P = 4 := by omega
  by_cases hb₁ : degreeOf 0 (slope P) ≤ 1
  · have hc := ht.weak_four h hE hΓ hi.ne_zero hv hu hb₁ he hp
    omega
  by_cases hb₂ : degreeOf 0 (slope P) = 2
  · exact (Germ.tight ho h hΓ hg hp hi hu₄ hv hb₂ he hE).trans hj
  have hz : degreeOf 0 (slope P) ≤ jdeg P - 1 := slope_deg P
  exact hl ho hΓ hg hp hi hu₄ hv (by omega) he (by omega)
theorem quartic_grid (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hf : Solves (raw f) Γ P) (hn : P ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hb : Fan P n)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hJ : 338085 ≤ J) (hl : Last r g t B V F w E n J) :
    Γ.card ≤ (J+28)*E := by
  rw [Nat.add_mul]
  by_cases hz : degreeOf 1 P = 0
  · have hm : degreeOf 3 P ≤ E := by omega
    have hc := hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
      (by decide) (by decide) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 4 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hzR : degreeOf 1 R = 0 := by omega
  let Δ := Γ.filter fun z => sample (raw f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (raw f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves (raw f) Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves (raw f) Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R ≤ 4 by omega))
    (show degreeOf 3 R ≤ E by omega) (by decide) (by decide) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  have hc := quartic_piece ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
    (hb.divide hzR hR) (by omega) hE hJ hl
  omega
end Pressure
end Quartz72
end
end

/- QuartzAxisCenter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
structure Centered (P : Panel) where
  D : Polynomial L
  N : L → Polynomial L
  nonzero : D ≠ 0
  degD : D.natDegree ≤ 2*(ht P-4*d₀)
  degN : ∀ z, (N z).natDegree ≤ d₀+2*(ht P-4*d₀)
  affine : ∀ z, N z = N 0 + Polynomial.C z * (N 1 - N 0)
  identity : ∀ z, D*sample 0 z (tip P) + N z*sample 0 z (crown P) = 0
theorem mk_center (htri : ∀ a b c, triangle P a b c = 0)
    {a b : L} (hab : a ≠ b) (ha : sample 0 a (crown P) ≠ 0)
    (hb : sample 0 b (crown P) ≠ 0) : Nonempty (Centered P) := by
  let U (z : L) := sample 0 z (tip P)
  let S (z : L) := sample 0 z (crown P)
  let D := Polynomial.C (b-a) * (S a*S b)
  let N (z : L) := Polynomial.C (z-b)*(U a*S b) + Polynomial.C (a-z)*(U b*S a)
  have hs (z : L) : (S z).natDegree ≤ ht P - 4*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (crown_ht P)
  have hu (z : L) : (U z).natDegree ≤ ht P - 3*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (tip_ht P)
  have hr (x y z : L) :
      (Polynomial.C x * (U y*S z)).natDegree ≤ d₀+2*(ht P-4*d₀) := by
    refine (Polynomial.natDegree_C_mul_le ..).trans
      ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hu y) (hs z))).trans ?_)
    unfold d₀
    omega
  refine ⟨⟨D,N,?_,?_,fun _ => Polynomial.natDegree_add_le_of_degree_le
    (hr ..) (hr ..),?_,?_⟩⟩
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hab.symm)) (mul_ne_zero ha hb)
  · rw [two_mul]
    exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (hs a) (hs b)))
  · intro z
    simp only [N,map_sub,map_zero,map_one]
    ring
  · intro z
    have he := htri a b z
    change D*U z + N z*S z = 0
    unfold D N U S
    simp only [triangle,triangleRow,Pi.zero_apply,map_sub] at he ⊢
    linear_combination -he
theorem Centered.line (W : Centered P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (u : Polynomial L) (z : L) :
    W.D*sample u z (tip P) = (W.D*u-W.N z)*sample 0 z (crown P) := by
  rw [tip_affine hu hv]
  linear_combination W.identity z
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisReduce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
theorem center_or_small (hg : GridData A f Γ) (hu : jdeg P ≤ 4)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P + 4 ≤ E)
    (hE : 2130706434 ≤ E) (ht : ∀ a b c, triangle P a b c = 0) :
    Γ.card ≤ 11*E ∨ Nonempty (Centered P) := by
  let Δ := Γ.filter fun z => sample (f z) (label z) (crown P) = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) (crown P) = 0
  have hs : Δ ⊆ Γ := filter_subset ..
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  by_cases hm : 1 < Ω.card
  · obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp hm
    have hn (z : K) (hz : z ∈ Ω) : sample 0 (label z) (crown P) ≠ 0 := by
      rw [sample_fixed (crown_fixed hu) 0 (f z)]
      exact (mem_filter.mp hz).2
    exact Or.inr (mk_center ht (label.injective.ne hab) (hn a ha) (hn b hb'))
  have hz : degreeOf 3 (crown P) ≤ E := (degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega))))
  have hc := hg.values hs (crown_ne hb)
    (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu).le))
    ((degree0 _).trans ((crown_fixed hu).le.trans (show 0 ≤ 2 by decide))) hz
    (by decide) (by decide) (fun _ h => (mem_filter.mp h).2)
  left
  omega
open Sheet
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def CenterCase (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (w : K) (E : ℕ) : Prop :=
  ∀ {f : Decoders} {Γ : Finset K} {P : Panel} {q : I → ℕ},
    Output B V F g f w t → Γ ⊆ t → GridData (frame r B V F w) (raw f) Γ →
    Solves (raw f) Γ P → Irreducible P → jdeg P = 4 → degreeOf 1 P = 1 →
    degreeOf 0 (slope P) = 3 → degreeOf 3 P + 4 ≤ E →
    (∀ i, q i ≤ 5) → Exact (frame r B V F w) P q → Centered P →
    d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4 →
    Γ.card ≤ 391972*E
theorem last_of_center (hE : 2130706434 ≤ E)
    (h : CenterCase r g t B V F w E) : Last r g t B V F w E 3 391972 := by
  intro f Γ P ho hΓ hg hp hi hu hv hb he _
  by_cases ht : ∀ a b c, triangle P a b c = 0
  · rcases center_or_small hg hu.le hb he hE ht with hc|hc
    · omega
    obtain ⟨C⟩ := hc
    obtain ⟨q,hq,hh⟩ := exists_profile₄ (frame r B V F w) hi hu.le hv
    rcases lt_or_ge (d₀+3*(Pressure.ht P-4*d₀))
        (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hl|hl
    · exact h ho hΓ hg hp hi hu hv hb he hq hh C hl
    · exact hg.ordered hi hu hv hb he hE hp hq hh hl
  · push Not at ht
    obtain ⟨a,b,c,ht⟩ := ht
    exact hg.nonaffine hi hu hv hb he hE hp ht
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P : Panel} {z : L}
structure Root (P : Panel) (z : L) where
  Q : Polynomial L
  N : Polynomial L
  R : Polynomial L
  q_ne : Q ≠ 0
  r_ne : R ≠ 0
  primitive : IsRelPrime Q N
  lead : R*Q = sample 0 z (crown P)
  low : R*N = sample 0 z (tip P)
  degQ : R.natDegree + Q.natDegree ≤ ht P - 4*d₀
  degN : R.natDegree + N.natDegree ≤ d₀ + (ht P - 4*d₀)
theorem obtain_root (hs : sample 0 z (crown P) ≠ 0) : Nonempty (Root P z) := by
  obtain ⟨Q,N,R,hcop,hq,hn⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hs (sample 0 z (tip P))
  have hu := hs
  rw [← hq] at hu
  have hr := left_ne_zero_of_mul hu
  have hQ := right_ne_zero_of_mul hu
  have hd : R.natDegree + Q.natDegree ≤ ht P - 4*d₀ := by
    rw [← Polynomial.natDegree_mul hr hQ,hq]
    exact (sample_degree (f := 0) (by simp) z _).trans (crown_ht P)
  refine ⟨⟨Q,N,R,hQ,hr,hcop,hq,hn,hd,?_⟩⟩
  by_cases he : N = 0
  · rw [he,Polynomial.natDegree_zero]
    omega
  rw [← Polynomial.natDegree_mul hr he,hn]
  exact (sample_degree (f := 0) (by simp) z _).trans ((tip_ht P).trans
    (by unfold d₀; omega))
namespace Root
variable (W : Root P z) (A : Frame)
def adjust (u : Polynomial L) := W.N + W.Q*u
def Good := (W.adjust (Polynomial.C (A.c z))).eval A.α = 0
theorem line (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    sample u z (tip P) = W.R*W.adjust u := by
  rw [tip_affine hu hv,← W.lead,← W.low,adjust]
  ring
theorem good_ne (hg : W.Good A) : W.Q.eval A.α ≠ 0 := by
  intro hh
  rw [Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,hh,zero_mul,add_zero] at hg
  exact Polynomial.not_isUnit_X_sub_C _ (W.primitive (Polynomial.dvd_iff_isRoot.mpr hh)
    (Polynomial.dvd_iff_isRoot.mpr hg))
theorem cross {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^n ∣ A.shift (tip P)) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R*W.adjust (Polynomial.C (A.c z)) := by
  rw [← W.line hu hv]
  exact A.contact_at Polynomial.eval_C ht
theorem irregular {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^n ∣ A.shift (tip P)) (hg : ¬W.Good A) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R := by
  have hr := (Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr
    (show ¬ Polynomial.X - Polynomial.C A.α ∣ W.adjust (Polynomial.C (A.c z)) from
      fun hd => hg (Polynomial.dvd_iff_isRoot.mp hd))
  exact hr.pow_left.dvd_of_dvd_mul_right (W.cross A hu hv ht)
theorem trace₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) : Polynomial.X - Polynomial.C A.α ∣ W.R := by
  by_contra hh
  have hl := W.cross A hu hv (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans ht))
  have hc : (Polynomial.X - Polynomial.C A.α)^1 ∣ W.R*W.Q := by
    rw [W.lead]
    exact A.contact_fixed (A.crown_dvd hv ht) (crown_fixed hu)
  rw [pow_one] at hl hc
  have hr := (Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr hh
  have hq := hr.dvd_of_dvd_mul_left hc
  have ht' := hr.dvd_of_dvd_mul_left hl
  rw [adjust] at ht'
  have hn := (dvd_add_left (dvd_mul_of_dvd_left hq _)).mp ht'
  exact Polynomial.not_isUnit_X_sub_C _ (W.primitive hq hn)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem cubic {Q : Panel} (hu : degreeOf 0 Q ≤ 3) (hv : degreeOf 1 Q = 0)
    (u : Polynomial L) (z : L) :
    6*sample u z Q = 6*sample 0 z Q + 6*u*sample 0 z (pderiv 0 Q) +
      3*u^2 * sample 0 z (pderiv 0 (pderiv 0 Q)) +
      u^3 * sample 0 z (pderiv 0 (pderiv 0 (pderiv 0 Q))) := by
  rw [Q.as_sum]
  simp only [map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  simp only [pderiv_monomial,sample,insert_monomial]
  interval_cases he : d 0 <;> simp [he,h₁,map_ofNat] <;> ring
theorem quad {Q : Panel} (hu : degreeOf 0 Q ≤ 2) (hv : degreeOf 1 Q = 0)
    (u : Polynomial L) (z : L) :
    2*sample u z Q = 2*sample 0 z Q + 2*u*sample 0 z (pderiv 0 Q) +
      u^2 * sample 0 z (pderiv 0 (pderiv 0 Q)) := by
  rw [Q.as_sum]
  simp only [map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  simp only [pderiv_monomial,sample,insert_monomial]
  interval_cases he : d 0 <;> simp [he,h₁,map_ofNat] <;> ring
def I₀ := 6 * W.Q^2 * sample 0 z (slope P) - 6 * W.Q * W.N * sample 0 z (mixed P) +
  2 * W.R * W.N^3
theorem cubic_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    6*sample u z (slope P) = 6*sample 0 z (slope P) +
      6*u*sample 0 z (mixed P) + 3*u^2*(W.R*W.N) + u^3*(W.R*W.Q) := by
  rw [W.low,W.lead]
  exact cubic ((slope_deg P).trans (by omega)) (slope_low hv) _ _
theorem moment_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    W.I₀ = W.Q^2*(6*sample u z (slope P)) - W.adjust u *
      (6*W.Q*sample 0 z (mixed P) + W.R*(W.adjust u^2 - 3*W.N^2)) := by
  rw [W.cubic_eq hu hv]
  unfold I₀ adjust
  ring
theorem mixed_eq (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    2*sample u z (mixed P) = 2*sample 0 z (mixed P) +
      2*u*(W.R*W.N) + u^2*(W.R*W.Q) := by
  rw [W.low,W.lead]
  exact quad ((degree0 _).trans ((mixed_deg P).trans (by omega)))
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans (slope_low hv).le)) _ _
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisWeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def test := W.R^2*W.I₀
theorem test_ne (hi : W.I₀ ≠ 0) : W.test ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ W.r_ne) hi
theorem degree_test (hh : 4*d₀ ≤ ht P) :
    W.test.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have ha : (sample 0 z (slope P)).natDegree ≤ ht P-d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (ht_partial 1 (.inr rfl) P)
  have hb : (sample 0 z (mixed P)).natDegree ≤ ht P-2*d₀ :=
    (sample_degree (f := 0) (by simp) z _).trans (mixed_ht P)
  have hd := W.degQ
  have he := W.degN
  have h₀ : W.I₀.natDegree ≤ 3*d₀+3*(ht P-4*d₀)-2*W.R.natDegree := by
    refine Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_
    · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        (Polynomial.natDegree_mul_le) ha |>.trans ?_)
      rw [Polynomial.natDegree_pow]
      have : (6 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
    · have hn : (6 * W.Q * W.N).natDegree ≤
          ((6 : Polynomial L).natDegree + W.Q.natDegree) + W.N.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
      refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hn hb).trans ?_)
      have : (6 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
    · refine Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
      rw [Polynomial.natDegree_pow]
      have : (2 : Polynomial L).natDegree = 0 := by simp
      unfold d₀ at *
      omega
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow]
  unfold d₀ at *
  omega
variable (A : Frame)
theorem right_lift {n : ℕ} (hg : W.Good A) (hn : 1 ≤ n) :
    ∃ u : Polynomial L, A.hit u z ∧
      (Polynomial.X - Polynomial.C A.α)^n ∣ W.adjust u := by
  let T := Polynomial.X - Polynomial.C A.α
  have hc : IsCoprime T W.Q := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun hd => W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd)
  have hh : IsCoprime (T^n) W.Q := hc.pow_left
  obtain ⟨a,b,hb⟩ := hh
  let u := -b*W.N
  have hd : T^n ∣ W.adjust u := by
    refine ⟨a*W.N,?_⟩
    unfold adjust u
    linear_combination -W.N*hb
  refine ⟨u,?_,hd⟩
  have hv : T ∣ W.adjust u := by
    exact (show T ∣ T^n from by simpa using pow_dvd_pow T hn).trans hd
  have he := Polynomial.dvd_iff_isRoot.mp hv
  have hnz := W.good_ne A hg
  rw [Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hg
  change (W.adjust u).eval A.α = 0 at he
  rw [adjust,Polynomial.eval_add,Polynomial.eval_mul] at he
  exact mul_left_cancel₀ hnz (add_left_cancel (he.trans hg.symm))
theorem contact {n : ℕ} (hg : W.Good A) (hn : 1 ≤ n)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (ht : xVar^(n+1) ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.I₀ := by
  obtain ⟨u,hs,hd⟩ := W.right_lift A hg hn
  have hm := divide_partial (i := 1) (by decide) ht
  rw [Frame.shift_slope] at hm
  have hh : xVar^n ∣ A.shift (slope P) := divide_x hm
  rw [W.moment_eq hu hv u]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (A.contact_at hs hh) _) _) (dvd_mul_of_dvd_left hd _)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem vertical (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^4 ∣ A.shift P) : Polynomial.X - Polynomial.C A.α ∣ W.I₀ := by
  let T := Polynomial.X - Polynomial.C A.α
  let u := Polynomial.C (A.c z)
  have hh : A.hit u z := Polynomial.eval_C
  have hr := W.trace₄ A hu hv hq
  have ht := divide_partial (i := 1) (by decide) hq
  rw [Frame.shift_slope] at ht
  have ha : T^1 ∣ sample u z (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (by decide : 1 ≤ 3)).trans (divide_x ht))
  have hb : T^1 ∣ sample u z (mixed P) :=
    A.contact_at hh ((pow_dvd_pow _ (by decide : 1 ≤ 2)).trans (A.mixed_dvd₄ hv hq))
  rw [pow_one] at ha hb
  have hc : T ∣ 2*sample 0 z (mixed P) := by
    have hd : T ∣ 2*sample u z (mixed P) := dvd_mul_of_dvd_right hb _
    rw [W.mixed_eq hu hv] at hd
    have h₁ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.N) (2*u)
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.Q) (u^2)
    exact (dvd_add_left h₁).mp ((dvd_add_left h₂).mp hd)
  have he : T ∣ 6*W.Q*sample 0 z (mixed P) := by
    rw [show 6*W.Q*sample 0 z (mixed P) = 3*W.Q*(2*sample 0 z (mixed P)) by ring]
    exact dvd_mul_of_dvd_right hc _
  rw [W.moment_eq hu hv u]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha _) _)
    (dvd_mul_of_dvd_right (dvd_add he (dvd_mul_of_dvd_left hr _)) _)
theorem test₃ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^3 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^2 ∣ W.test := by
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (W.contact A hg (by decide : 1 ≤ 2) hu hv hq) _
  · have hr := W.irregular A hu hv (A.tip_dvd₃ hv hq) hg
    rw [pow_one] at hr
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr _) _
theorem test₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^4 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^3 ∣ W.test := by
  rw [pow_succ]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv hq) _) (W.vertical A hu hv hq)
theorem test₅ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^5 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^5 ∣ W.test := by
  have h₄ := (pow_dvd_pow _ (by decide : 4 ≤ 5)).trans hq
  by_cases hg : W.Good A
  · rw [show 5 = 2 + 3 by decide,pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
      (W.contact A hg (by decide : 1 ≤ 3) hu hv h₄)
  · have hr := W.irregular A hu hv (A.tip_dvd₅ hv hq) hg
    rw [pow_succ,show 4 = 2*2 by decide,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.vertical A hu hv h₄)
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisIndex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def units (n : ℕ) := (if 3 ≤ n then 2 else 0) + (if 4 ≤ n then 1 else 0) +
  (if 5 ≤ n then 2 else 0)
theorem unit_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, units (q i) = 2*(univ.filter fun i => 3 ≤ q i).card +
      (univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [units,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2]
theorem index {A : I → Frame} {q : I → ℕ}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) (hi : W.I₀ ≠ 0) :
    2*cnt q 3 + cnt q 4 + 2*cnt q 5 ≤ 3*d₀ + 3*(ht P-4*d₀) := by
  unfold cnt
  rw [← unit_sum]
  refine (divisibility_bound ha (W.test_ne hi) _ ?_).trans (W.degree_test (quartic_ht hu))
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : units (q i) = 5 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : units (q i) = 3 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : units (q i) = 2 := by unfold units; split_ifs <;> omega
    rw [he]
    exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : units (q i) = 0 := by unfold units; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisPower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem identity (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u : Polynomial L) :
    W.I₀ = W.Q^2*(6*sample u z (slope P)) -
      (3*W.Q*W.adjust u)*(2*sample u z (mixed P)) + W.R*(2*W.adjust u^3) := by
  rw [W.cubic_eq hu hv,W.mixed_eq hu hv]
  unfold I₀ adjust
  ring
theorem slope_contact {n : ℕ} (ht : xVar^(n+1) ∣ A.shift P) :
    xVar^n ∣ A.shift (slope P) := by
  have hm := divide_partial (i := 1) (by decide) ht
  rw [Frame.shift_slope] at hm
  exact divide_x hm
theorem mixed_contact {n : ℕ} (hv : degreeOf 1 P ≤ 1) (ht : xVar^(n+1+1) ∣ A.shift P) :
    xVar^n ∣ A.shift (mixed P) := by
  have hu := divide_partial (i := 0) (by decide) (slope_contact A ht)
  change xVar^(n+1) ∣ pderiv 0 (A.shift (pderiv 1 P)) at hu
  rw [Frame.shift_shape,flat hv,map_zero,add_zero] at hu
  exact divide_x hu
theorem irregular_power {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^(n+1+1) ∣ A.shift P) (hg : ¬ W.Good A) (hi : W.I₀ = 0) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.R := by
  let u := Polynomial.C (A.c z)
  let T := Polynomial.X - Polynomial.C A.α
  have hh : A.hit u z := Polynomial.eval_C
  have hs : T^n ∣ sample u z (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (slope_contact A ht))
  have hm : T^n ∣ sample u z (mixed P) := A.contact_at hh (mixed_contact A hv ht)
  have hr : T^n ∣ W.R*(2*W.adjust u^3) := by
    have hz := W.identity hu hv u
    rw [hi] at hz
    exact (dvd_add_right (dvd_sub
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _))).mp
        (show T^n ∣ _ from hz ▸ dvd_zero _)
  have hp : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have hv' : (2 * W.adjust u^3).eval A.α ≠ 0 := by
    rw [Polynomial.eval_mul,Polynomial.eval_pow,
      ← show Polynomial.C (2:L) = 2 from map_ofNat _ _,Polynomial.eval_C]
    exact mul_ne_zero hp (pow_ne_zero _ hg)
  have hc : IsCoprime T (2 * W.adjust u^3) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun hd => hv' (Polynomial.dvd_iff_isRoot.mp hd)
  exact hc.pow_left.dvd_of_dvd_mul_right hr
end Root
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisErase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P Q : Panel} {d : Exp} {e : ℕ}
def stem (P : Panel) := uVar*crown P - tip P
def project (P : Panel) : Map2 := ⟨crown P,stem P,0⟩
def erase (P Q : Panel) := (project P).lift 4 Q
theorem stem_fixed (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) : jdeg (stem P) = 0 := by
  have hc := crown_fixed hu
  have h₁ : degreeOf 1 (stem P) = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans
      (max_le ((degreeOf_mul_le ..).trans ?_) (tip_low hv).le))
    rw [uVar,degreeOf_X_of_ne (by decide),zero_add]
    exact (degree1 _).trans hc.le
  have h₀ : degreeOf 0 (stem P) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      ((degree0 _).trans ((tip_deg P).trans (by omega))))
    rw [uVar,degreeOf_X_self]
    have := (degree0 _).trans hc.le
    omega
  have hd : pderiv 0 (stem P) = 0 := by
    have he := pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degree0 _).trans hc.le))
    rw [stem,map_sub,pderiv_mul,he]
    simp [crown,uVar]
  have hz : degreeOf 0 (stem P) = 0 := by
    by_contra hn
    have hn' : pderiv 0 (stem P) ≠ 0 := by
      apply pderiv_ne_zero_of_natCast_ne_zero
      rw [show degreeOf 0 (stem P) = 1 by omega,Nat.cast_one]
      exact one_ne_zero
    exact hn' hd
  apply Nat.eq_zero_of_le_zero
  refine jdeg_le.mpr fun d hd => ?_
  have h₀' := (le_degreeOf_of_mem_support 0 hd).trans hz.le
  have h₁' := (le_degreeOf_of_mem_support 1 hd).trans h₁.le
  omega
theorem erase_mono (P : Panel) (a : L) (hv : d 1 = 0) :
    (project P).mono 4 d a =
    MvPolynomial.C a*(stem P)^(d 0)*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0) := by
  simp only [Map2.mono,project,Pressure.index,hv,pow_zero,mul_one,mul_zero,Nat.add_zero]
theorem mono_divide (P : Panel) (a : L) (hv : d 1 = 0) (hu : d 0 ≤ 4) :
    tip P ∣ crown P^4*monomial d a - (project P).mono 4 d a := by
  have hp : tip P ∣ (uVar*crown P)^(d 0)-(stem P)^(d 0) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [stem,sub_sub_cancel]
  have hm : crown P^4 = crown P^(d 0)*crown P^(4-d 0) := by
    rw [← pow_add,Nat.add_sub_of_le hu]
  rw [hm,monomial4,erase_mono _ _ hv,hv,pow_zero]
  convert dvd_mul_of_dvd_right hp
    (MvPolynomial.C a*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0)) using 1
  rw [mul_pow]
  ring
theorem erase_divide (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0) :
    tip P ∣ crown P^4 * Q - erase P Q := by
  unfold erase Map2.lift
  conv_rhs => lhs; rhs; rw [Q.as_sum]
  rw [mul_sum,← sum_sub_distrib]
  exact Finset.dvd_sum fun d hd => mono_divide P _
    (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)) (degreeOf_le_iff.mp hu _ hd)
theorem erase_fixed (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (Q : Panel) :
    jdeg (erase P Q) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine wt_sum _ _ _ fun d hd => (Map2.mono_wt ..).trans ?_
  have hs := stem_fixed hu hv
  have hc := crown_fixed hu
  unfold jdeg at hs hc
  simp [project,hs,hc]
  right
  change jdeg (0 : Panel) = 0
  rw [← map_zero (MvPolynomial.C : L →+* Panel),jdeg,weightedTotalDegree_C]
end Axis
end Pressure
end Quartz72
end
end

/- QuartzAxisHeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {P Q : Panel} {d : Exp} {e : ℕ}
theorem crown_seed (P : Panel) : degreeOf 3 (crown P) ≤ degreeOf 3 P :=
  (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans (slope_seed P)))
theorem stem_seed (P : Panel) : degreeOf 3 (stem P) ≤ degreeOf 3 P := by
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_seed P))))
  rw [uVar,degreeOf_X_of_ne (by decide),zero_add]
  exact crown_seed P
theorem erase_seed (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0)
    (he : degreeOf 3 Q ≤ degreeOf 3 P) : degreeOf 3 (erase P Q) ≤ 5*degreeOf 3 P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (Map2.mono_deg _ 3 (by decide) ..).trans ?_)
  have hh := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
  simp only [project,Pressure.index,hh,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,ite_true]
  have h₁ := Nat.mul_le_mul_left (d 0) (stem_seed P)
  have h₂ := Nat.mul_le_mul_left (4-d 0) (crown_seed P)
  have h₃ := (le_degreeOf_of_mem_support 3 hd).trans he
  have h₄ := congrArg (· * degreeOf 3 P) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
  rw [Nat.add_mul] at h₄
  omega
theorem stem_weight (P : Panel) : ht (stem P) ≤ d₀+(ht P-4*d₀) := by
  refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) ?_)
  · rw [wt_var]
    exact Nat.add_le_add_left (crown_ht P) _
  · exact (tip_ht P).trans (by unfold d₀; omega)
theorem neg_weight (P : Panel) (hh : d₀ ≤ ht P) : ht (negBias P) ≤ ht P := by
  refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) le_rfl)
  rw [wt_var]
  exact (Nat.add_le_add_left (ht_partial 1 (.inr rfl) P) d₀).trans
    (by rw [Nat.add_sub_of_le hh])
theorem erase_ht (P : Panel) (hu : degreeOf 0 Q ≤ 4) (hv : degreeOf 1 Q = 0)
    (hh : ht Q ≤ ht P) : ht (erase P Q) ≤ 4*d₀ + 5*(ht P-4*d₀) := by
  refine wt_sum _ _ _ fun d hd => (Map2.mono_wt ..).trans ?_
  have he := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
  simp only [project,Pressure.index,he,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  have h₁ := Nat.mul_le_mul_left (d 0) (stem_weight P)
  have h₂ := Nat.mul_le_mul_left (4-d 0) (crown_ht P)
  have h₃ := (height_index hd).trans hh
  have h₄ := congrArg (· * (ht P-4*d₀)) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
  rw [Nat.add_mul] at h₄
  rw [Nat.mul_add] at h₁
  rw [grade,he,add_zero,Nat.mul_comm d₀] at h₃
  change d 0*ht (stem P) + d 2*1 + d 3*0 + (4-d 0)*ht (crown P) ≤ _
  rw [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  unfold d₀ at *
  omega
end Axis
end Pressure
end Quartz72
end
end

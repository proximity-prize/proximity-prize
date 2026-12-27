-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky076
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDeck -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
inductive Tag where
  | n₀ | n₁ | n₂ | n₃ | mobile | once | twice | forced | five
deriving DecidableEq
namespace Tag
def main : Tag → ℕ
  | n₀ => 0 | n₁ => 1 | n₂ => 2 | n₃ => 3 | five => 5 | _ => 4
def second : Tag → ℕ
  | once => 1 | twice => 2 | c => c.main
def credit : Tag → ℕ
  | once => 1 | twice => 2 | _ => 0
def moving (c : Tag) : Prop := c = mobile
def simple (c : Tag) : Prop := c = once ∨ c = twice
def high (c : Tag) : Prop := c = forced ∨ c = five
end Tag
structure Mobile (P : Panel) : Prop where
  line_ne : line P ≠ 0
  top_ne : top P ≠ 0
  modes : ∀ j ∈ Icc 1 128, mode P j ≠ 0
theorem Mobile.mark_ne (hm : Mobile P) (hg : g ≤ 128) : Site.mark P g ≠ 0 := by
  refine mul_ne_zero hm.top_ne (mul_ne_zero (pow_ne_zero 3 hm.line_ne) ?_)
  refine Finset.prod_ne_zero_iff.mpr fun j hj => hm.modes j ?_
  exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hg⟩
theorem mark_degree (he : degreeOf 3 P ≤ E) (g : ℕ) :
    (Site.mark P g).natDegree ≤ (g+4)*E := by
  exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
    ((Apex.face_degree P 4 0 0).trans he) (den_degree he g)).trans (by rw [Nat.add_mul,Nat.add_mul]; omega))
structure Entry (P : Panel) (A : Frame) (n : ℕ) where
  tag : Tag
  D : Frame
  same : D.α = A.α
  main : tag.main = n
  action : xVar^tag.second ∣ D.shift P
  sharp : ¬xVar^(tag.second+1) ∣ D.shift P
  mobile : tag.moving → Mobile (A.move P)
  branch : tag.simple → Branch P A D
  forced : tag.high → line (A.move P) = 0 ∨ top (A.move P) = 0
theorem mode_scalar {j : ℕ} (hj : j ∈ Icc 1 128) (hz : mode P j = 0) :
    ∃ c : L, c ≠ 0 ∧ turn P = Polynomial.C c * top P := by
  have hj₀ := mem_Icc.mp hj
  have h₁ : (j:L) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j < 2130706433; omega)
  have h₂ : (j:L)+1 ≠ 0 := by
    rw [← Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L K1.p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j+1 < 2130706433; omega)
  refine ⟨-((j:L)+1)/(j:L),div_ne_zero (neg_ne_zero.mpr h₂) h₁,?_⟩
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h₁)
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ h₁,map_neg,neg_mul]
  exact eq_neg_of_add_eq_zero_right hz
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckType -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} (C₀ : Axis.Shared.Fixed h E)
theorem simple_entry (hb : Branch P A D) : Nonempty (Entry P A 4) := by
  obtain ⟨n,hlo,hhi,h₀,h₁⟩ := hb.exact
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · exact ⟨⟨.once,D,hb.same,rfl,h₀,h₁,by simp [Tag.moving],fun _ => hb,by simp [Tag.high]⟩⟩
  · exact ⟨⟨.twice,D,hb.same,rfl,h₀,h₁,by simp [Tag.moving],fun _ => hb,by simp [Tag.high]⟩⟩
theorem classify (hn : n ≤ 5)
    (h₀ : xVar^n ∣ A.shift C₀.P) (h₁ : ¬xVar^(n+1) ∣ A.shift C₀.P) :
    Nonempty (Entry C₀.P A n) := by
  interval_cases n
  · exact ⟨⟨.n₀,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₁,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₂,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · exact ⟨⟨.n₃,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · by_cases hf : line (A.move C₀.P) = 0 ∨ top (A.move C₀.P) = 0
    · exact ⟨⟨.forced,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],fun _ => hf⟩⟩
    by_cases hd : ∃ D, Branch C₀.P A D
    · obtain ⟨D,hD⟩ := hd
      exact simple_entry hD
    have hm : Mobile (A.move C₀.P) := by
      obtain ⟨hk,hl⟩ := not_or.mp hf
      refine ⟨hk,hl,fun j hj hz => ?_⟩
      obtain ⟨c,hc,ht⟩ := mode_scalar hj hz
      exact hd ⟨_,branch C₀ h₀ hk hl hc ht⟩
    exact ⟨⟨.mobile,A,rfl,rfl,h₀,h₁,fun _ => hm,by simp [Tag.simple],by simp [Tag.high]⟩⟩
  · refine ⟨⟨.five,A,rfl,rfl,h₀,h₁,by simp [Tag.moving],by simp [Tag.simple],fun _ => Or.inl ?_⟩⟩
    rw [A.shift_scale] at h₀
    exact Apex.vanish_high (r := 4) ((A.move_slope _).trans C₀.slope_deg.le) h₀ (by decide)
theorem classify_all : Nonempty (∀ i, Entry C₀.P (frame r B V F w i) (C₀.q i)) := by
  exact ⟨fun i => Classical.choice
    (classify C₀ (C₀.max i) (C₀.exact_order.vanish i) (C₀.exact_order.exactOrder i))⟩
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckMiss -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
namespace Entry
variable (e : Entry P A n) {u : Polynomial L}
def fixedMark (P : Panel) (A : Frame) : Polynomial L :=
  if line (A.move P) = 0 then top (A.move P) else line (A.move P)
theorem fixedMark_ne (hh : Ready (A.move P)) : fixedMark P A ≠ 0 := by
  rw [fixedMark]
  split
  · exact hh.nonempty.resolve_left (not_not.mpr ‹_›)
  · assumption
theorem fixedMark_bound (he : degreeOf 3 (A.move P) ≤ E) :
    (fixedMark P A).natDegree ≤ E := by
  rw [fixedMark]
  split <;> exact (Apex.face_degree ..).trans he
theorem forced_miss (hs : sample u z P = 0) (hf : e.tag.high) (hh : Ready (A.move P))
    (hm : ¬A.hit u z) : (fixedMark P A).eval z = 0 := by
  have he := residual_root hh hs hm
  rcases e.forced hf with hk|hl
  · rw [fixedMark,ite_eq_left hk]
    rw [hk,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hm)
  · rw [hl,Polynomial.eval_zero,zero_mul] at he
    rw [fixedMark]
    split
    · rw [hl,Polynomial.eval_zero]
    · exact he.symm
def stationary (e : Entry P A n) (u : Polynomial L) (z : L) : Prop :=
  ¬A.hit u z ∧ (e.tag.simple ∨ e.tag.high) ∧ (fixedMark P A).eval z = 0
def variableMiss (g : ℕ) (u : Polynomial L) (z : L) : Prop :=
  ¬A.hit u z ∧ e.tag.moving ∧ (Site.mark (A.move P) g).eval z = 0
theorem at_branch (hs : sample u z P = 0) (hf : e.tag.simple) (hm : ¬A.hit u z)
    (hx : ¬e.stationary u z) : e.D.hit u z := by
  refine (e.branch hf).hit hs hm ?_
  intro hz
  apply hx
  exact ⟨hm,Or.inl hf,by rw [fixedMark,ite_eq_right (e.branch hf).active,hz]⟩
theorem order_ge (hf : e.tag.simple ∨ e.tag.high ∨ e.tag.moving) : 4 ≤ n := by
  rw [← e.main]
  unfold Tag.simple Tag.high Tag.moving at hf
  rcases hf with (h|h)|(h|h)|h <;> rw [h] <;> decide
theorem ready_here (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : xVar^n ∣ A.shift P) (hf : e.tag.simple ∨ e.tag.high ∨ e.tag.moving) :
    Ready (A.move P) :=
  ready hi hu hv ((pow_dvd_pow _ (e.order_ge hf)).trans hh)
theorem alt_credit (hs : sample u z P = 0) (hm : ¬A.hit u z) (hx : ¬e.stationary u z) :
    ∃ D : Frame, D.α = A.α ∧ D.hit u z ∧ xVar^e.tag.credit ∣ D.shift P := by
  by_cases hf : e.tag.simple
  · have ht : e.tag.credit = e.tag.second := by
      rcases hf with h|h <;> rw [h] <;> rfl
    exact ⟨_,e.same,e.at_branch hs hf hm hx,ht ▸ e.action⟩
  · have ht : e.tag.credit = 0 := by
      cases h : e.tag <;> simp [h,Tag.simple,Tag.credit] at hf ⊢
    rw [ht]
    exact Projection.Allowed.zero A P u z
end Entry
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckPlan -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
structure Plan where
  B : ℕ
  w : ℕ
  m : ℕ
  k : ℕ
  bM : ℕ
  b₁ : ℕ
  b₂ : ℕ
  b₄ : ℕ
  b₅ : ℕ
namespace Plan
variable (d : Plan) (c : Tag)
def bonus : Tag → ℕ
  | .mobile => d.bM
  | .once => d.b₁
  | .twice => d.b₂
  | .forced => d.b₄
  | .five => d.b₅
  | _ => 0
def gain := d.bonus c + d.k*c.credit
def pay := d.m + d.gain c - d.k*c.main
def pulse := if c.moving then d.bM else 0
def backup := if c.simple then d.bonus c else 0
def penalty := max (max (d.gain .once) (d.gain .twice)) (max d.b₄ d.b₅)
theorem ordinary (h : ¬ c.simple) (h' : ¬ c.moving) (h'' : ¬ c.high) :
    d.bonus c = 0 := by
  cases c <;> simp [Tag.simple,Tag.moving,Tag.high,bonus] at *
theorem stationary (h : c.simple ∨ c.high) : d.gain c ≤ d.penalty := by
  rcases h with (rfl|rfl)|(rfl|rfl)
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · simp only [gain,bonus,Tag.credit,mul_zero,add_zero]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · simp only [gain,bonus,Tag.credit,mul_zero,add_zero]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
def primary (t : I → Tag) : Scheme := ⟨d.B,d.w,fun i => d.pay (t i)⟩
def alternate (t : I → Tag) : Scheme := ⟨d.B,d.w,fun i => d.backup (t i)⟩
variable (e : Entry P A n) (u : Polynomial L) (z : L)
def borrow := if A.hit u z then n else if e.stationary u z then 0 else e.tag.credit
def earn := if A.hit u z then d.pay e.tag else
  if e.stationary u z ∨ e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem point :
    (if A.hit u z then d.m else 0) + d.gain e.tag ≤
    d.earn e u z + d.k*borrow e u z +
      (if e.stationary u z then d.penalty else 0) +
      (if e.variableMiss d.bM u z then d.bM else 0) := by
  by_cases hh : A.hit u z
  · rw [ite_eq_left hh,earn,ite_eq_left hh,borrow,ite_eq_left hh,pay,e.main]
    omega
  rw [ite_eq_right hh,earn,ite_eq_right hh,borrow,ite_eq_right hh,zero_add]
  by_cases hx : e.stationary u z
  · simp only [ite_eq_left hx]
    have hp := d.stationary _ hx.2.1
    omega
  simp only [ite_eq_right hx,add_zero]
  by_cases hy : e.variableMiss d.bM u z
  · rw [ite_eq_left hy]
    have hb : e.tag = .mobile := hy.2.1
    rw [gain,hb,bonus]
    omega
  · rw [ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
    omega
end Plan
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckCards -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
def Cards (P : Panel) (A : I → Frame) (q : I → ℕ) := ∀ i, Entry P (A i) (q i)
namespace Cards
variable (R : Cards P A q)
def tags (i : I) := (R i).tag
def alt (i : I) := (R i).D
def second (i : I) := (R.tags i).second
def mobile (d : Plan) (i : I) := d.pulse (R.tags i)
theorem exact : Exact R.alt P R.second :=
  ⟨fun i => (R i).action,fun i => (R i).sharp⟩
def stationary (u : Polynomial L) (z : L) (i : I) := (R i).stationary u z
def drift (d : Plan) (u : Polynomial L) (z : L) (i : I) := (R i).variableMiss d.bM u z
def fixedLoss (u : Polynomial L) (z : L) := (univ.filter (R.stationary u z)).card
def movingLoss (d : Plan) (u : Polynomial L) (z : L) := (univ.filter (R.drift d u z)).card
theorem sites (d : Plan) (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (hp : Solves f Γ P)
    (i : I) : Pulse.Site P (A i) f Γ E (R.mobile d i) := by
  refine ⟨?_,((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he),hp⟩
  intro hn
  have hm : (R i).tag.moving := by
    by_contra h
    simp [mobile,tags,Plan.pulse,h] at hn
  exact (R i).ready_here hi hu hv (hh.vanish i) (Or.inr (Or.inr hm))
theorem allowed (hh : Exact A P q) (hp : sample u z P = 0) :
    Projection.Allowed A P u z (fun i => Plan.borrow (R i) u z) := by
  intro i
  dsimp only [Plan.borrow]
  split
  · exact ⟨A i,rfl,by assumption,hh.vanish i⟩
  · split
    · exact Projection.Allowed.zero _ _ _ _
    · exact (R i).alt_credit hp (by assumption) (by assumption)
def pay (d : Plan) (u : Polynomial L) (z : L) (i : I) := d.earn (R i) u z
def gain (d : Plan) := ∑ i, d.gain (R.tags i)
theorem sum_condition (d : Plan) (u : Polynomial L) (z : L) :
    d.m * score A u z + R.gain d ≤
      (∑ i, R.pay d u z i) + d.k * (∑ i, Plan.borrow (R i) u z) +
        d.penalty*R.fixedLoss u z + d.bM*R.movingLoss d u z := by
  have ht := Finset.sum_le_sum (s := univ) (fun i _ => d.point (R i) u z)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at ht
  unfold score gain pay movingLoss fixedLoss stationary drift tags
  rw [Nat.mul_comm d.m,Nat.mul_comm d.penalty,Nat.mul_comm d.bM]
  exact ht
end Cards
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckContact -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
namespace Cards
variable (R : Cards P A q)
theorem trained_at {p : Scheme} (ht : trained₄ A q p P Q) (hp : sample u z P = 0)
    (i : I) (hh : (A i).hit u z) :
    (Polynomial.X - Polynomial.C (A i).α)^p.need i ∣ sample u z Q := by
  obtain ⟨M,hM⟩ := ht i
  have he := (A i).contact_at hh hM
  rwa [map_sub,map_mul,hp,zero_mul,sub_zero] at he
theorem contact (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) {y : K} (hy : y ∈ Γ) (hp : sample (f y) (label y) P = 0)
    (ht : trained₄ A q (d.primary R.tags) P Q)
    (ht' : trained₄ R.alt R.second (d.alternate R.tags) P Q)
    (hm : Pulse.trained P Q A f Γ (R.mobile d)) (i : I) :
    (Polynomial.X-Polynomial.C (A i).α)^(R.pay d (f y) (label y) i) ∣ sample (f y) (label y) Q := by
  let e := R i
  rw [pay,Plan.earn]
  split
  · exact trained_at ht hp i (by assumption)
  · rename_i hmiss
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hn
      obtain ⟨hx,hy'⟩ := not_or.mp hn
      by_cases hs : e.tag.simple
      · have hd := trained_at ht' hp i (e.at_branch hp hs hmiss hx)
        have ha : (R.alt i).α = (A i).α := e.same
        have hb : (d.alternate R.tags).need i = d.bonus (R i).tag :=
          ite_eq_left hs
        rwa [ha,hb] at hd
      by_cases hm' : e.tag.moving
      · have hz : (Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y) ≠ 0 := by
          have hd : R.mobile d i = d.bM := ite_eq_left hm'
          rw [hd]
          exact fun hh => hy' ⟨hmiss,hm',hh⟩
        have hh := hm y hy i hmiss hz
        have hb : R.mobile d i = d.bonus (R i).tag := by
          unfold mobile tags Plan.pulse
          change (if e.tag.moving then d.bM else 0) = d.bonus e.tag
          rw [ite_eq_left hm',show e.tag = .mobile from hm']
          rfl
        rwa [hb] at hh
      have hf : ¬ e.tag.high := by
        intro he
        have hr := e.ready_here hi hu hv (hh.vanish i) (.inr (.inl he))
        exact hx ⟨hmiss,.inr he,e.forced_miss hp he hr hmiss⟩
      rw [d.ordinary _ hs hm' hf,pow_zero]
      exact one_dvd _
theorem credit {μ ν : ℕ} (hh : Exact A P q) (hp : sample u z P = 0)
    (ha : target ≤ score A u z) (hl : Projection.Loan A P u z)
    (hs : R.fixedLoss u z ≤ μ) (hm : R.movingLoss d u z ≤ ν) :
    d.m*target + R.gain d ≤ (∑ i, R.pay d u z i) + d.k*ht P + d.penalty*μ + d.bM*ν := by
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left d.m ha) _).trans
    ((R.sum_condition d u z).trans
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_left d.k (hl _ (R.allowed hh hp))) _) (Nat.mul_le_mul_left _ hs))
        (Nat.mul_le_mul_left _ hm)))
end Cards
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckLoss -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {n g l E : ℕ} {z : L}
variable {u : Polynomial L} {f : K → Polynomial L} {Γ : Finset K} {d : Plan}
namespace Cards
variable (R : Cards P A q)
def count (t : I → Tag) (s : Tag → Prop) := (univ.filter fun i => s (t i)).card
def still (c : Tag) : Prop := c.simple ∨ c.high
theorem debit {s : Tag → Prop} (U : K → I → Prop)
    {m : ℕ} (hh : ∀ i, (Γ.filter fun y => U y i).card ≤ if s (R.tags i) then E else 0) :
    (m+1)*(Γ.filter fun y => m < (univ.filter (U y)).card).card ≤ count R.tags s * E := by
  let j (i : I) := if s (R.tags i) then 5 else 0
  have he (i : I) : 5 ≤ j i ↔ s (R.tags i) := by by_cases h : s (R.tags i) <;> simp [j,h]
  unfold count
  simpa only [he] using charge_select Γ j U (m := m) (E := E)
    (fun i => by simpa only [he] using hh i)
theorem fixed_debit (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (f : K → Polynomial L)
    (Γ : Finset K) (μ : ℕ) :
    (μ+1)*(Γ.filter fun y => μ < R.fixedLoss (f y) (label y)).card ≤
      count R.tags still * E := by
  refine R.debit (fun y => R.stationary (f y) (label y)) ?_
  intro i
  split
  · rename_i hf
    have hp : (R i).tag.simple ∨ (R i).tag.high ∨ (R i).tag.moving :=
      Or.imp_right Or.inl hf
    have hr := (R i).ready_here hi hu hv (hh.vanish i) hp
    have hd := ((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (Entry.fixedMark_ne hr) label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans (Entry.fixedMark_bound hd)
  · rename_i hf
    have hz : (Γ.filter fun y => R.stationary (f y) (label y) i) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hf (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
theorem mobile_debit (hu : jdeg P ≤ 4) (he : degreeOf 3 P + 4 ≤ E)
    (hd : d.bM ≤ 128) (f : K → Polynomial L) (Γ : Finset K) (ν : ℕ) :
    (ν+1)*(Γ.filter fun y => ν < R.movingLoss d (f y) (label y)).card ≤
      count R.tags Tag.moving * ((d.bM+4)*E) := by
  refine R.debit (fun y => R.drift d (f y) (label y)) ?_
  intro i
  split
  · rename_i hf
    have hn := (R i).mobile hf
    have he' := ((A i).move_seed _).trans ((Nat.add_le_add_left hu _).trans he)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (hn.mark_ne hd) label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans (mark_degree he' _)
  · rename_i hf
    have hz : (Γ.filter fun y => R.drift d (f y) (label y) i) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hf (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
end Cards
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckReach -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders}
def usage (n c : ℕ) := 10000*n + 10000*c + 89000*(n-1)*c
theorem debit_price {j n μ E : ℕ} (hh : (μ+1)*j ≤ n*E) :
    j ≤ ((n+μ)/(μ+1))*E := by
  have hle : n ≤ (μ+1)*((n+μ)/(μ+1)) := by
    have hm := Nat.mod_lt (n+μ) (show 0 < μ+1 by omega)
    have he := Nat.mod_add_div (n+μ) (μ+1)
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ μ)
  exact hh.trans ((Nat.mul_le_mul_right E hle).trans (by rw [mul_assoc]))
end Deck
end Pressure
end Quartz71
end
end

/- QuartzDeckPrice -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {s n o : ℕ}
def lost (d : Plan) (t : I → Tag) (μ ν : ℕ) :=
  (Cards.count t Cards.still + μ)/(μ+1) +
    (Cards.count t Tag.moving*(d.bM+4)+ν)/(ν+1)
theorem price {e : ℕ} (hmin : 1000000000 ≤ e) (hE : e ≤ E) (hn : n ≤ 448)
    (hprice : (10000+89000*(n-1))*s + 10000*(o+1) ≤ 10000*342363) :
    usage n (s*e+n) + 10000*(o*E) ≤ 10000*(342363*E) := by
  have hsmall : 10000*n+10000*n+89000*(n-1)*n ≤ 10000*E := by
    have hc := Nat.mul_le_mul (show n-1 ≤ 448 by omega) hn
    rw [mul_assoc]
    omega
  have hs := Nat.mul_le_mul_right E hprice
  rw [add_mul, mul_assoc _ (o+1),add_mul o 1,one_mul] at hs
  have h₁ := Nat.mul_le_mul_left ((10000+89000*(n-1))*s) hE
  unfold usage
  calc
    _ = 10000*n+10000*n+89000*(n-1)*n + (10000+89000*(n-1))*s*e + 10000*(o*E) := by ring
    _ ≤ _ := by
      rw [mul_assoc 10000 342363] at hs
      rw [Nat.mul_add 10000 (o*E) E] at hs
      omega
end Deck
end Pressure
end Quartz71
end
end

/- QuartzProjectSeparate -/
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
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
open Axis.Shared
abbrev Band := Polynomial Poly
def Split (P Q : Panel) : Prop := ∃ b R,
  zp b * P = R + zVar^(40000000+4)*Q ∧ degreeOf 3 R < 40000000
theorem split_companion (hn : P ≠ 0) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : ht P < 900001) (he : 40000004 ≤ degreeOf 3 P) :
    ∃ J : Companion P, Split P J.Q := by
  obtain ⟨b,hb,hl,hg⟩ := gap P (l := 900001) (r := 4) (k := 40000000) (by decide)
  have h₀ : zp b * P ≠ 0 := mul_ne_zero (zp_ne hb) hn
  have hd : ∀ d ∈ (zp b*P).support, d 3 < 40000000 ∨ 40000000+4 ≤ d 3 := fun _ => blank hu hv hh hg
  obtain ⟨R,Q,hq,hR,h₁,h₂⟩ := cut (by decide : 0 < 40000000) hd
  obtain ⟨hr,hr',hrv,hrs⟩ := sub_caps h₁
  obtain ⟨htt,hj,hv',hs⟩ := sub_caps h₂
  obtain ⟨h₃,h₄,h₅⟩ := zp_caps b
  have hj' : jdeg (zp b * P) = jdeg P := by
    rw [jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₃,zero_add]
    rfl
  have ht' : ht (zp b * P) = ht P := by
    rw [ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₅,zero_add]
    rfl
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at hq
    rw [← hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
    omega
  have hd' : degreeOf 3 Q < degreeOf 3 P := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
      degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
    have hs' := zp_degree b
    omega
  have hpn : zVar^(40000000+4)*Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
  refine ⟨⟨Q,fun hd => hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩,b,R,hq,hR⟩
  · have hs : jdeg Q ≤ jdeg (zVar^(40000000+4)*Q) := by
      rw [jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (hj.trans (hj'.le.trans hu))
  · exact (deg_dvd 1 (dvd_mul_left ..) hpn).trans
      (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
  · have hs : ht Q ≤ ht (zVar^(40000000+4)*Q) := by
      rw [ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (htt.trans ht'.le)
  · exact fun A _ => inherits hq hR (hr'.trans (hj'.le.trans hu)) A
def expand (u : Poly) : Panel →+* Band :=
  eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C u,Polynomial.C u.derivative,Polynomial.C Polynomial.X,Polynomial.X]
theorem expand_eval (u : Poly) (P : Panel) (z : L) :
    (expand u P).eval (Polynomial.C z) = sample u z P := by
  have h : ((Polynomial.evalRingHom (Polynomial.C z)).comp (expand u)) = sample u z := by
    ext i <;> simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,expand,sample,insert,
      eval₂Hom_C,eval₂Hom_X',Polynomial.eval_C]
    fin_cases i <;> simp
  exact DFunLike.congr_fun h P
theorem expand_degree (u : Poly) (P : Panel) :
    (expand u P).natDegree ≤ degreeOf 3 P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [expand,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  change (Polynomial.C (Polynomial.C (P.coeff d)) *
    ((Polynomial.C u : Band)^d 0 * Polynomial.C u.derivative^d 1 *
       Polynomial.C Polynomial.X^d 2 * Polynomial.X^d 3)).natDegree ≤ _
  rw [← map_pow Polynomial.C,← map_pow Polynomial.C,← map_pow Polynomial.C,
    ← map_mul Polynomial.C,← map_mul Polynomial.C]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  exact le_degreeOf_of_mem_support _ hd
end Projection
end Pressure
end Quartz71
end
end

/- QuartzProjectGate -/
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
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
open Axis.Shared
structure Gate (D : Panel → Panel) : Prop where
  simple : ∀ P Q, D (P+Q) = D P+D Q
  pure : ∀ (b : Poly) Q, D (zp b*Q) = zp b*D Q
  degree : ∀ P, degreeOf 3 (D P) ≤ degreeOf 3 P
theorem Gate.iter {D : Panel → Panel} (g : Gate D) (i : Fin 4) (hi : i=0 ∨ i=1) :
    Gate (fun P => pderiv i (D P)) := by
  refine ⟨fun P Q => by rw [g.simple,map_add],fun b Q => ?_,
    fun P => (degreeOf_pderiv_le ..).trans (g.degree P)⟩
  have h : degreeOf i (zp b) = 0 := by
    rcases hi with rfl|rfl
    · exact Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg b).le)
    · exact Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg b).le)
  rw [g.pure,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h,zero_mul,zero_add]
theorem gate_slope : Gate slope :=
  (show Gate id from ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => le_rfl⟩).iter 1 (Or.inr rfl)
theorem gate_tip : Gate tip :=
  (gate_slope.iter 0 (Or.inl rfl)).iter 0 (Or.inl rfl)
theorem gate_crown : Gate crown := gate_tip.iter 0 (Or.inl rfl)
variable {D : Panel → Panel} {H J : Band}
def equation (u : Poly) (D : Panel → Panel) (H J : Band) (P : Panel) :=
  H*expand u (D P)-J*expand u (crown P)
theorem equation_bound (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3)
    (hj : J.natDegree ≤ 3) (P : Panel) :
    (equation u D H J P).natDegree ≤ degreeOf 3 P+3 := by
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · rw [Nat.add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hh ((expand_degree ..).trans (g.degree _)))
  · rw [Nat.add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add hj ((expand_degree ..).trans (gate_crown.degree _)))
theorem seed_eq (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3)
    (hj : J.natDegree ≤ 3) {Δ : Finset K} (hc : degreeOf 3 P+3 < Δ.card)
    (he : ∀ y ∈ Δ, H.eval (Polynomial.C (label y))*sample u (label y) (D P) =
      J.eval (Polynomial.C (label y))*sample u (label y) (crown P)) :
    equation u D H J P = 0 := by
  by_contra hn
  have hi : Function.Injective (fun y => Polynomial.C (label y)) :=
    Polynomial.C_injective.comp label.injective
  refine hc.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
    hi.injOn ?_).trans (equation_bound u g hh hj _))
  intro y hy
  rw [equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
    expand_eval,expand_eval,he y hy,sub_self]
theorem split_eq (u : Poly) (g : Gate D) (hh : H.natDegree ≤ 3) (hj : J.natDegree ≤ 3)
    (hs : Split P Q) (he : equation u D H J P = 0) : equation u D H J Q = 0 := by
  obtain ⟨b,R,hr,hk⟩ := hs
  have hp : equation u D H J (zp b*P) = 0 := by
    unfold equation at *
    rw [g.pure,gate_crown.pure,map_mul,map_mul]
    linear_combination expand u (zp b)*he
  rw [hr] at hp
  have hc : equation u D H J R + Polynomial.X^(40000000+4)*equation u D H J Q = 0 := by
    unfold equation at *
    rw [g.simple,gate_crown.simple,← zp_X,← map_pow,g.pure,gate_crown.pure,map_add,map_add,
      map_mul,map_mul,map_pow,zp_X,map_pow,show expand u zVar = Polynomial.X from eval₂Hom_X' ..] at hp
    linear_combination hp
  by_contra hn
  have ht := equation_bound u g hh hj R
  rw [eq_neg_of_add_eq_zero_left hc,Polynomial.natDegree_neg,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,Polynomial.natDegree_X_pow] at ht
  omega
end Projection
end Pressure
end Quartz71
end
end

/- QuartzProjectPhase -/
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
theorem moment_form (W : Root P (label z)) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P ≤ 1) (u : Poly) :
    6*W.Q^2*sample u (label z) (slope P) =
      W.I₀ + 3*W.adjust u*central W + W.R*W.adjust u^3 := by
  rw [W.identity hu hv u,central_eq W hu hv u]
  ring
def side {S : Type} [CommRing S] (I H G R f N : S) :=
  I*f^3 + H*f^2*N + G^3*R*N^3
theorem side_identity (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hf : J.form 0 0 = 0) (ht : J.tangent 0 0 = 0) (u : Poly) :
    (6*J.W.Q^3*J.g^3*J.W.R)*sample u (label y) (slope P) =
      side J.W.I₀ (3*J.g*central J.W) J.g J.W.R J.f (J.Y₀.adjust u) *
      sample u (label y) (crown P) := by
  have h₀ := J.phase_of_form hu hv hf
  have h₁ : J.f^2*J.Y₀.R*central J.W = J.g^2*J.W.R*central J.Y₀ := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show J.other = 0 by rw [← J.other_eq hu hv 0 0,ht,mul_zero])).resolve_left J.bn
  have h₂ := moment_form J.Y₀ hu hv u
  rw [J.same] at h₂
  rw [sample_fixed (crown_fixed hu) u 0,← J.Y₀.lead,J.same,side]
  linear_combination J.W.Q*J.g^3*J.W.R*h₂ - J.W.Q*h₀ -
    3*J.W.Q*J.g*J.Y₀.adjust u*h₁
open Projection
def affineBand (a b : Poly) : Band := Polynomial.C a + Polynomial.X*Polynomial.C (b-a)
theorem affine_deg (a b : Poly) : (affineBand a b).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le ..).trans
  exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
theorem affine_eval (a b : Poly) (z : L) : (affineBand a b).eval (Polynomial.C z) =
    a+Polynomial.C z*(b-a) := by simp [affineBand]
theorem side_degree (I H G R : Poly) {f N : Band} (hf : f.natDegree ≤ 1) (hN : N.natDegree ≤ 1) :
    (side (Polynomial.C I) (Polynomial.C H) (Polynomial.C G) (Polynomial.C R) f N).natDegree ≤ 3 := by
  unfold side
  refine (Polynomial.natDegree_add_le ..).trans (max_le
    ((Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
  · refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_pow]
    omega
  · rw [mul_assoc]
    refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_pow]
    omega
  · rw [← map_pow Polynomial.C,← map_mul Polynomial.C]
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_pow]
    omega
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectAligned -/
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Link
variable {G : Panel}
theorem ample : degreeOf 3 C₀.P+3 < C₀.Δ.card := by
  have := C₀.seed
  have := C₀.size
  have := C₀.reduction
  have := C₀.lower
  omega
theorem tip_relation (hs : Split C₀.P G) (z : L) :
    C₀.D.Q*sample 0 z (tip G) = C₀.D.N z*sample 0 z (crown G) := by
  let H := Polynomial.C C₀.D.Q
  let J := affineBand (C₀.D.N 0) (C₀.D.N 1)
  have hh : H.natDegree ≤ 3 := by simp [H]
  have hj : J.natDegree ≤ 3 := (affine_deg ..).trans (by decide)
  have hp : Projection.equation 0 tip H J C₀.P = 0 := by
    refine seed_eq _ gate_tip hh hj C₀.ample fun y _ => ?_
    dsimp only [H,J]
    rw [Polynomial.eval_C,affine_eval,← C₀.D.affine]
    exact C₀.D.identity _
  have hq := congrArg (Polynomial.eval (Polynomial.C z)) (split_eq _ gate_tip hh hj hs hp)
  dsimp only [Projection.equation,H,J] at hq
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,expand_eval,
    Polynomial.eval_zero,Polynomial.eval_C,affine_eval,← C₀.D.affine] at hq
  exact sub_eq_zero.mp hq
theorem slope_relation (hs : Split C₀.P G) (z : L) (u : Poly) :
    sample u z (slope G) * sample u z (crown C₀.P) =
    sample u z (slope C₀.P) * sample u z (crown G) := by
  let Z₀ := Sheet.lift (F C₀.z)
  let H := 6*C₀.U.Q^3*Z₀^3*C₀.U.R
  let L₀ := affineBand (Sheet.lift (F 0)) (Sheet.lift (F 1))
  let N := affineBand (C₀.D.N 0+C₀.D.Q*u) (C₀.D.N 1+C₀.D.Q*u)
  let J := side (Polynomial.C C₀.U.I₀) (Polynomial.C (3*Z₀*central C₀.U))
    (Polynomial.C Z₀) (Polynomial.C C₀.U.R) L₀ N
  have hj : J.natDegree ≤ 3 := side_degree _ _ _ _ (affine_deg ..) (affine_deg ..)
  have hh : (Polynomial.C H : Band).natDegree ≤ 3 := by simp
  have hp : Projection.equation u slope (Polynomial.C H) J C₀.P = 0 := by
    refine seed_eq _ gate_slope hh hj C₀.ample fun y hy => ?_
    obtain ⟨_,_,T,hT,hq,hw,hf,ht⟩ := C₀.pairs y hy
    have hl : L₀.eval (Polynomial.C (label y)) = Sheet.lift (F y) := by
      rw [affine_eval,h.affine y,map_add,map_mul,lift_C,map_sub]
    have hn : N.eval (Polynomial.C (label y)) = T.adjust u := by
      rw [affine_eval,Root.adjust,hq,C₀.sameQ,hT,C₀.D.affine (label y)]
      ring
    simp only [J,side,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,hl,hn]
    exact (Link.join h hq hw).side_identity C₀.jet.le C₀.slope_deg.le hf ht u
  have he (D : Panel) (hd : Projection.equation u slope (Polynomial.C H) J D = 0) :
      H * sample u z (slope D) = J.eval (Polynomial.C z)*sample u z (crown D) := by
    have he := congrArg (Polynomial.eval (Polynomial.C z)) hd
    rw [Projection.equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,
      expand_eval,Polynomial.eval_zero,Polynomial.eval_C] at he
    exact sub_eq_zero.mp he
  have hZ : Z₀ ≠ 0 := by
    intro he
    have hc := lift_clean (h.safe C₀.z (C₀.sub C₀.chosen)) 0
    rw [show Sheet.lift (F C₀.z) = 0 from he,Polynomial.eval_zero] at hc
    exact hc rfl
  have hn : H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero Root.six_ne
    (pow_ne_zero _ C₀.U.q_ne)) (pow_ne_zero _ hZ)) C₀.U.r_ne
  apply mul_left_cancel₀ hn
  rw [← mul_assoc,← mul_assoc,he G (split_eq _ gate_slope hh hj hs hp),he C₀.P hp]
  ring
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectWitness -/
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
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection
def Reject (i : I) := C₀.Γ.filter fun y =>
  Flank.line ((frame r B V F w i).move C₀.P) ≠ 0 ∧
  (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y) = 0
theorem reject_le (i : I) : (C₀.Reject i).card ≤ E := by
  by_cases hn : Flank.line ((frame r B V F w i).move C₀.P) ≠ 0
  · have hd := ((frame r B V F w i).move_seed _).trans
      ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2)).trans ((Apex.face_degree ..).trans hd)
  · simp [Reject,hn]
theorem reject_budget : (univ.biUnion C₀.Reject).card ≤ 262144*E := by
  apply card_biUnion_le.trans
  refine (sum_le_sum fun i _ => C₀.reject_le i).trans ?_
  rw [sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
def Exc (J : Companion C₀.P) :=
  C₀.Γ.filter fun y => sample (raw C₀.f y) (label y) J.Q = 0
theorem exc_budget (J : Companion C₀.P) : (C₀.Exc J).card ≤ 109*E := by
  have he : degreeOf 3 C₀.P ≤ E := (Nat.le_add_right ..).trans C₀.seed
  have hd := (cancel_seed C₀.P J.slope).trans
    (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
  have hΩ : C₀.Exc J ⊆ C₀.Γ := filter_subset ..
  have hc := C₀.grid.values hΩ (cancel_ne C₀.irr C₀.slope_deg J.slope J.independent)
    (cancel_low C₀.slope_deg.le _ _) (cancel_degree₄ C₀.jet.le J.jet J.slope) hd
    (by decide) (by decide) (fun z hz =>
      cancel_zero J.slope (C₀.solves z (hΩ hz)) (mem_filter.mp hz).2)
  have := C₀.lower
  omega
structure Witness where
  J : Companion C₀.P
  split : Split C₀.P J.Q
  y : K
  hy : y ∈ C₀.Δ
  active : sample (raw C₀.f y) (label y) J.Q ≠ 0
  T : Root C₀.P (label y)
  same : T.Q = C₀.U.Q
  center : T.N = C₀.D.N (label y)
  square : Sheet.lift B^2 ∣ T.R
  phase : Sheet.lift B^2 ∣ T.I₀
  inert : T.I₀ ≠ 0
  regular : ∀ i, Flank.line ((frame r B V F w i).move C₀.P) ≠ 0 →
    (Flank.line ((frame r B V F w i).move C₀.P)).eval (label y) ≠ 0
private theorem covered {ι : Type} [Fintype ι] (D : ι → Finset K) (j : ι) {y : K}
    (hy : y ∈ D j) (S : Finset K) (hd : y ∉ S ∪ univ.biUnion D) : False :=
  hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem witness (hs : 1000000000 ≤ degreeOf 3 C₀.P) : Nonempty (Witness C₀) := by
  have ht : ht C₀.P < 900001 := by
    have := C₀.ordered
    have := cnt_le C₀.q 3
    have := cnt_le C₀.q 4
    have := cnt_le C₀.q 5
    unfold sites d₀ at *
    omega
  obtain ⟨J,hJ⟩ := split_companion C₀.irr.ne_zero C₀.jet.le C₀.slope_deg.le ht (by omega)
  have hi : (C₀.Exc J ∪ univ.biUnion C₀.Reject).card < (C₀.Ω ∩ C₀.Φ).card := by
    have hu : C₀.Ω ∪ C₀.Φ ⊆ C₀.Δ := union_subset (filter_subset ..) (filter_subset ..)
    have := card_le_card hu
    have := card_union_add_card_inter C₀.Ω C₀.Φ
    have := C₀.many_squares
    have := C₀.many_phases
    have := C₀.reduction
    have := C₀.lower
    have := C₀.size
    have := h.cap
    have := (card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
    omega
  obtain ⟨y,hy,hr⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  refine ⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩⟩
  · exact fun hf => hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
  · intro i hi h₀
    have hh : y ∈ C₀.Reject i := mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
    exact covered C₀.Reject i hh (C₀.Exc J) hr
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectMate -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
structure Mate (W : Root P (label y)) where
  G : Panel
  R : Poly
  jet : jdeg P ≤ 4
  slope_cap : degreeOf 1 P ≤ 1
  width : jdeg G ≤ 4
  bound : degreeOf 1 G ≤ 1
  height : ht G ≤ ht P
  lead : R*W.Q = sample 0 (label y) (crown G)
  low : R*W.N = sample 0 (label y) (tip G)
  contact : ∀ (A : Frame) (n : ℕ), xVar^n ∣ A.shift P → xVar^n ∣ A.shift G
  align : ∀ u, W.R*sample u (label y) (slope G) = R*sample u (label y) (slope P)
  active : ∃ u, sample u (label y) P = 0 ∧ sample u (label y) G ≠ 0
namespace Shared.Fixed
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} {C₀ : Fixed h E} (U : Witness C₀)
theorem Witness.mate : Nonempty (Mate U.T) := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
end Shared.Fixed
namespace Mate
variable (D : Mate W)
theorem asRoot (hR : D.R ≠ 0) : ∃ V : Root D.G (label y),
    V.Q = W.Q ∧ V.N = W.N ∧ V.R = D.R := by
  have hd : D.R.natDegree + W.Q.natDegree ≤ ht D.G-4*d₀ := by
    rw [← Polynomial.natDegree_mul hR W.q_ne,D.lead]
    exact (sample_degree (f := 0) (by simp) _ _).trans (crown_ht D.G)
  refine ⟨⟨W.Q,W.N,D.R,W.q_ne,hR,W.primitive,D.lead,D.low,hd,?_⟩,rfl,rfl,rfl⟩
  by_cases he : W.N = 0
  · rw [he,Polynomial.natDegree_zero]
    omega
  rw [← Polynomial.natDegree_mul hR he,D.low]
  exact (sample_degree (f := 0) (by simp) _ _).trans ((tip_ht D.G).trans
    (by unfold d₀; omega))
theorem radius : D.R.natDegree + Link.radius W ≤ ht P-4*d₀ := by
  by_cases hR : D.R = 0
  · rw [hR,Polynomial.natDegree_zero,zero_add]
    exact (Nat.le_add_left ..).trans (Link.radius_le W)
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hR
  have hh := Link.radius_le V
  rw [Link.radius,hQ,hN,hR] at hh
  exact hh.trans (Nat.sub_le_sub_right D.height _)
end Mate
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformSize -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
def Low (u : Poly) (j n : ℕ) : Prop := u ≠ 0 → u.natDegree+j ≤ n
theorem Low.sub (hu : Low u j n) (hv : Low v j n) : Low (u-v) j n := by
  by_cases h : v = 0
  · rwa [h,sub_zero]
  by_cases h' : u = 0
  · rw [h',zero_sub]
    intro _
    rw [Polynomial.natDegree_neg]
    exact hv h
  intro _
  apply (Nat.add_le_add_right (Polynomial.natDegree_sub_le ..) _).trans
  rw [← max_add_add_right]
  exact max_le (hu h') (hv h)
theorem Low.mul (hu : Low u j n) (hv : v.natDegree ≤ k) : Low (v*u) j (n+k) := by
  intro hn
  have := hu (right_ne_zero_of_mul hn)
  exact (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.pure (hu : Low u j n) (hk : k ≤ j) : Low u k n := fun he =>
  (Nat.add_le_add_left hk _).trans (hu he)
def Small (M : Band) (n : ℕ) : Prop := ∀ i, Low (M.coeff i) (i*d₀) n
theorem Small.extend (hM : Small M n) (hn : n ≤ m) : Small M m :=
  fun i hi => (hM i hi).trans hn
theorem Small.sub (hM : Small M n) (hN : Small N n) : Small (M-N) n := by
  intro i
  rw [Polynomial.coeff_sub]
  exact (hM i).sub (hN i)
theorem Small.mul (hM : Small M n) (hu : u.natDegree ≤ k) :
    Small (Polynomial.C u*M) (n+k) := by
  intro i
  rw [Polynomial.coeff_C_mul]
  exact (hM i).mul hu
theorem Small.term (u : Poly) (h : u.natDegree + j*d₀ ≤ n) :
    Small (Polynomial.C u*Polynomial.X^j) n := by
  intro i
  rw [Polynomial.coeff_C_mul_X_pow]
  split
  · subst i
    exact fun _ => h
  · exact fun hn => (hn rfl).elim
theorem Small.sum {ι : Type} (s : Finset ι) (f : ι → Band)
    (hf : ∀ i ∈ s, Small (f i) n) : Small (∑ i ∈ s, f i) n := by
  intro k
  rw [Polynomial.finsetSum_coeff]
  intro hn
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₀ := hf i hi k he
  have hd : (∑ i ∈ s, (f i).coeff k).natDegree ≤ n-k*d₀ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => by
      by_cases hc : (f i).coeff k = 0
      · rw [hc,Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · exact Nat.le_sub_of_add_le (hf i hi k hc)
  omega
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformPanel -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
def base (a z : L) (d : Exp) : Poly :=
  Polynomial.C (a*0^d 1*z^d 3)*Polynomial.X^d 2
def value (z : L) (P : Panel) : Band :=
  ∑ d ∈ P.support, Polynomial.C (base (P.coeff d) z d)*Polynomial.X^d 0
theorem value_bound (P : Panel) (z : L) : (value z P).natDegree ≤ jdeg P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact (Nat.le_add_right ..).trans (jdeg_index hd)
theorem value_small (P : Panel) (z : L) : Small (value z P) (ht P) := by
  refine Small.sum _ _ fun d hd => Small.term _ ?_
  have h : (base (P.coeff d) z d).natDegree ≤ d 2 := by
    refine (Polynomial.natDegree_C_mul_le ..).trans ?_
    rw [Polynomial.natDegree_X_pow]
  have := height_index hd
  rw [grade] at this
  unfold d₀ at *
  omega
theorem value_eval (P : Panel) (z : L) (f : Poly) :
    (value z P).eval f = insert f 0 z P := by
  conv_rhs => rw [P.as_sum,map_sum]
  rw [value,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun d _ => ?_
  simp only [base,insert_monomial,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,map_zero,Polynomial.eval_zero]
  ring
theorem decompose (hv : degreeOf 1 P ≤ 1) (z : L) (f : Poly) :
    sample f z P = (value z P).eval f + f.derivative*sample f z (slope P) := by
  rw [Flank.slope_as_sub hv,value_eval,sample]
  rw [P.as_sum,map_sum,map_sum,map_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh := degreeOf_le_iff.mp hv d hd
  rw [insert_monomial,insert_monomial,insert_monomial]
  rcases show d 1 = 0 ∨ d 1 = 1 by omega with he|he <;> rw [he] <;> ring
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformMate -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Mate
variable (D : Mate W)
open Biform
def form := Polynomial.C W.R * value (label y) D.G - Polynomial.C D.R * value (label y) P
theorem form_eval (f : Poly) : D.form.eval f =
    W.R*sample f (label y) D.G - D.R*sample f (label y) P := by
  rw [form,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,decompose D.slope_cap,decompose D.bound]
  linear_combination -f.derivative*D.align f
theorem form_ne : D.form ≠ 0 := by
  obtain ⟨u,h₁,h₂⟩ := D.active
  intro he
  have hm := D.form_eval u
  rw [he,Polynomial.eval_zero,h₁,mul_zero,sub_zero] at hm
  exact mul_ne_zero W.r_ne h₂ hm.symm
theorem degree : D.form.natDegree ≤ 4 :=
  (Polynomial.natDegree_sub_le ..).trans (max_le
    ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.width))
    ((Polynomial.natDegree_C_mul_le ..).trans ((value_bound ..).trans D.jet)))
theorem small : Small D.form (4*d₀+2*(ht P-4*d₀)-Link.radius W) := by
  have := Link.radius_le W
  have := D.radius
  have := D.height
  exact (((value_small D.G (label y)).mul (le_refl W.R.natDegree)).extend (by omega)).sub
    (((value_small P (label y)).mul (le_refl D.R.natDegree)).extend (by omega))
open Link (knot)
variable {A : Frame} {q n : ℕ}
def Shares (A : Frame) (n : ℕ) := knot A^n ∣ W.R ∧ knot A^n ∣ D.R
theorem shares₀ (A : Frame) : D.Shares A 0 := by simp [Shares]
theorem shares₄ (ht : xVar^4 ∣ A.shift P) : D.Shares A 1 := by
  unfold Shares
  rw [pow_one]
  refine ⟨W.trace₄ A D.jet D.slope_cap ht,?_⟩
  by_cases hr : D.R = 0
  · rw [hr]; exact dvd_zero _
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hr
  rw [← hR]
  exact V.trace₄ A D.width D.bound (D.contact A _ ht)
theorem shares_bad (hg : ¬ W.Good A)
    (h : ∀ G, degreeOf 1 G ≤ 1 → xVar^q ∣ A.shift G → xVar^n ∣ A.shift (tip G))
    (ht : xVar^q ∣ A.shift P) : D.Shares A n := by
  refine ⟨W.irregular A D.jet D.slope_cap (h P D.slope_cap ht) hg,?_⟩
  by_cases hr : D.R = 0
  · rw [hr]; exact dvd_zero _
  obtain ⟨V,hQ,hN,hR⟩ := D.asRoot hr
  rw [← hR]
  refine V.irregular A D.width D.bound (h _ D.bound (D.contact A _ ht)) ?_
  simpa only [Root.Good,Root.adjust,hQ,hN] using hg
theorem shares₃ (hg : ¬ W.Good A) (ht : xVar^3 ∣ A.shift P) : D.Shares A 1 :=
  D.shares_bad hg (fun _ => A.tip_dvd₃) ht
theorem shares₅ (hg : ¬ W.Good A) (ht : xVar^5 ∣ A.shift P) : D.Shares A 2 :=
  D.shares_bad hg (fun _ => A.tip_dvd₅) ht
theorem hit_order (hs : D.Shares A n) (ht : xVar^q ∣ A.shift P) {f : Poly} (hf : A.hit f (label y)) :
    knot A^(q+n) ∣ D.form.eval f := by
  rw [D.form_eval,pow_add,mul_comm (knot A^q)]
  exact dvd_sub (mul_dvd_mul hs.1 (A.contact_at hf (D.contact A _ ht)))
    (mul_dvd_mul hs.2 (A.contact_at hf ht))
end Mate
end Axis
end Pressure
end Quartz71
end
end
end Twice

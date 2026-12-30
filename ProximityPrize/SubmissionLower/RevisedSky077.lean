import ProximityPrize.SubmissionLower.RevisedSky073

set_option linter.all false
set_option Elab.async false

section UnitRevisedSky077
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDeck -/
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
end Quartz72
end
end

/- QuartzDeckType -/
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
end Quartz72
end
end

/- QuartzDeckMiss -/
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
end Quartz72
end
end

/- QuartzDeckPlan -/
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
end Quartz72
end
end

/- QuartzDeckCards -/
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
end Quartz72
end
end

/- QuartzDeckContact -/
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
end Quartz72
end
end

/- QuartzDeckLoss -/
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
end Quartz72
end
end

/- QuartzDeckReach -/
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
end Quartz72
end
end

/- QuartzDeckPrice -/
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
    (hprice : (10000+89000*(n-1))*s + 10000*(o+1) ≤ 10000*391863) :
    usage n (s*e+n) + 10000*(o*E) ≤ 10000*(391863*E) := by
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
      rw [mul_assoc 10000 391863] at hs
      rw [Nat.mul_add 10000 (o*E) E] at hs
      omega
end Deck
end Pressure
end Quartz72
end
end

/- QuartzProjectSeparate -/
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
end Quartz72
end
end

/- QuartzProjectGate -/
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
end Quartz72
end
end

/- QuartzProjectPhase -/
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
end Quartz72
end
end

/- QuartzProjectAligned -/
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
end Quartz72
end
end

/- QuartzProjectWitness -/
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
end Quartz72
end
end

/- QuartzProjectMate -/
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
end Quartz72
end
end

/- QuartzBiformSize -/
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
end Quartz72
end
end

/- QuartzBiformPanel -/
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
end Quartz72
end
end

/- QuartzBiformMate -/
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
end Quartz72
end
end
end UnitRevisedSky077

section UnitRevisedSky078
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformCenter -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
def axis : Band := Polynomial.C W.N + Polynomial.C W.Q*Polynomial.X
theorem axis_eval (u : Poly) : (axis W).eval u = W.adjust u := by
  simp [axis,Root.adjust]
def project (n : ℕ) (M : Band) : Poly :=
  ∑ i ∈ M.support, M.coeff i*(-W.N)^i * W.Q^(n-i)
theorem project_bound (hM : M.natDegree ≤ n) (h : Small M m) :
    (project W n M).natDegree ≤ m+n*radius W := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hx := h i (Polynomial.mem_support_iff.mp hi)
  have hi' := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
  obtain ⟨h₁,h₂⟩ := Link.radius_eq W
  refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_neg]
  have hu := Nat.mul_le_mul_left i h₁
  have hv := Nat.mul_le_mul_left (n-i) h₂
  rw [Nat.mul_add] at hu
  have he : i*radius W+(n-i)*radius W = n*radius W := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hi']
  omega
theorem axis_term (u : Poly) (hi : j ≤ n) :
    axis W ∣ Polynomial.C W.Q^n * (Polynomial.C u*Polynomial.X^j) -
      Polynomial.C (u*(-W.N)^j*W.Q^(n-j)) := by
  have hh : axis W ∣ (Polynomial.C W.Q * Polynomial.X)^j -
      (Polynomial.C (-W.N) : Band)^j := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [map_neg,sub_neg_eq_add,add_comm]
    exact dvd_refl _
  have hm : (Polynomial.C W.Q : Band)^n = Polynomial.C W.Q^j*Polynomial.C W.Q^(n-j) := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [hm,map_mul,map_mul,map_pow,map_pow]
  convert dvd_mul_of_dvd_right hh (Polynomial.C u * Polynomial.C W.Q^(n-j)) using 1
  rw [mul_pow]
  ring
theorem axis_remainder (hM : M.natDegree ≤ n) :
    axis W ∣ Polynomial.C W.Q^n * M - Polynomial.C (project W n M) := by
  unfold project
  conv_rhs => lhs; rhs; rw [M.as_sum_support_C_mul_X_pow]
  rw [map_sum,mul_sum,← sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => axis_term W _ ?_
  exact (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformDivide -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem coprime_axis : IsRelPrime (axis W) (Polynomial.C W.Q) := by
  intro D ha hd
  have hs := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr W.q_ne)
  rw [Polynomial.natDegree_C] at hs
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
  rw [he] at ha hd ⊢
  apply IsUnit.map
  refine W.primitive ?_ ?_
  · simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
  · simpa [axis] using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha 0
theorem axis_degree : (axis W).natDegree = 1 := by
  rw [axis,Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul_X _ W.q_ne]
  rw [Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ W.q_ne]
  decide
theorem axis_nonzero : axis W ≠ 0 := by
  intro h
  have he := axis_degree W
  rw [h,Polynomial.natDegree_zero] at he
  contradiction
theorem axis_dvd (hM : M.natDegree ≤ n) (h : project W n M = 0) : axis W ∣ M := by
  have he := axis_remainder W hM
  rw [h,map_zero,sub_zero] at he
  exact (coprime_axis W).pow_right.dvd_of_dvd_mul_left he
theorem project_mod (hM : M.natDegree ≤ n) (u : Poly) :
    W.adjust u ∣ W.Q^n*M.eval u-project W n M := by
  have he := map_dvd (Polynomial.evalRingHom u) (axis_remainder W hM)
  simpa only [Polynomial.coe_evalRingHom,axis_eval,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C] using he
theorem project_good {A : Frame} (hM : M.natDegree ≤ n) (hg : W.Good A)
    (hk : 1 ≤ k) (h : ∀ f, A.hit f (label y) → knot A^k ∣ M.eval f) :
    knot A^k ∣ project W n M := by
  obtain ⟨f,hf,hh⟩ := W.right_lift A hg hk
  apply (dvd_sub_right (dvd_mul_of_dvd_right (h f hf) (W.Q^n))).mp
  exact hh.trans (project_mod W hM f)
theorem project_vertical {t : Poly} (hd : Polynomial.C t ∣ M) :
    t ∣ project W n M := by
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd i
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformQuotient -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem Low.useFactor (h : Low u (j+k) n) (hv : v.natDegree ≤ k) : Low (v*u) j n := by
  intro he
  have := h (right_ne_zero_of_mul he)
  exact (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.dropFactor (h : Low (v*u) j n) (hv : v ≠ 0) : Low u (j+v.natDegree) n := by
  intro he
  have hh := h (mul_ne_zero hv he)
  rw [Polynomial.natDegree_mul hv he] at hh
  omega
theorem axis_coeff (M : Band) (i : ℕ) :
    (axis W * M).coeff (i+1) = W.N*M.coeff (i+1) + W.Q*M.coeff i := by
  rw [axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
theorem axis_const (M : Band) :
    (axis W * M).coeff 0 = W.N*M.coeff 0 := by
  rw [axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
theorem divide_small (h : Small (axis W*M) n) (i : ℕ) :
    Low (M.coeff i) (i*d₀+(d₀+radius W)) n := by
  let Ok (j : ℕ) := Low (M.coeff j) (j*d₀+(d₀+radius W)) n
  let S := M.support.filter fun j => ¬Ok j
  have hh (j : ℕ) (hj : ¬Ok j) : j ∈ S := mem_filter.mpr
    ⟨Polynomial.mem_support_iff.mpr (fun he => hj (fun hn => (hn he).elim)),hj⟩
  by_contra hi
  have hs : S.Nonempty := ⟨i,hh i hi⟩
  obtain ⟨hN,hQ⟩ := Link.radius_eq W
  by_cases he : W.Q.natDegree = radius W
  · let j := S.max' hs
    have hj' : Ok (j+1) := by
      by_contra hn
      exact Nat.not_succ_le_self j (le_max' S _ (hh _ hn))
    have h₁ := h (j+1)
    rw [axis_coeff] at h₁
    have h₂ := h₁.sub (Low.useFactor hj' hN)
    rw [add_sub_cancel_left] at h₂
    have h₃ := h₂.dropFactor W.q_ne
    rw [Nat.add_mul,one_mul,he,Nat.add_assoc] at h₃
    exact (mem_filter.mp (S.max'_mem hs)).2 h₃
  · have hv : W.N.natDegree = d₀+radius W := by
      unfold Link.radius at *
      omega
    have hn : W.N ≠ 0 := by
      intro hn
      rw [hn,Polynomial.natDegree_zero] at hv
      unfold d₀ at hv
      omega
    obtain ⟨j,hj,hj'⟩ := S.exists_min_image id hs
    have h₁ := h j
    have h₂ : Low (W.N*M.coeff j) (j*d₀) n := by
      cases j with
      | zero => rw [axis_const] at h₁; exact h₁
      | succ j =>
        have hj₀ : Ok j := by
          by_contra hne
          exact Nat.not_succ_le_self j (hj' j (hh j hne))
        have hj₁ : Low (M.coeff j) ((j+1)*d₀+radius W) n := by
          rw [Nat.add_mul,one_mul,Nat.add_assoc]
          exact hj₀
        rw [axis_coeff] at h₁
        have h₃ := h₁.sub (hj₁.useFactor hQ)
        rw [add_sub_cancel_right] at h₃
        exact h₃
    have h₃ := h₂.dropFactor hn
    rw [hv] at h₃
    exact (mem_filter.mp hj).2 h₃
theorem quotient (hM : M.natDegree ≤ j+1) (hn : M ≠ 0) (hs : Small M n)
    (h : project W (j+1) M = 0) : ∃ J, M = axis W*J ∧ J ≠ 0 ∧
      J.natDegree ≤ j ∧ Small J (n-(d₀+radius W)) ∧ d₀+radius W ≤ n := by
  obtain ⟨J,hJ⟩ := axis_dvd W hM h
  have hne := right_ne_zero_of_mul (hJ.symm.trans_ne hn)
  rw [hJ,Polynomial.natDegree_mul (axis_nonzero W) hne,axis_degree] at hM
  rw [hJ] at hs
  refine ⟨J,hJ,hne,by omega,fun i hi => ?_,?_⟩
  · exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact divide_small W hs i hi)
  · have := divide_small W hs _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
    omega
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformVertical -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
def Vertical (A : Frame) (n : ℕ) (M : Band) := Polynomial.C (knot A^n) ∣ M
theorem vertical_iff : Vertical A n M ↔ ∀ i, knot A^n ∣ M.coeff i :=
  Polynomial.C_dvd_iff_dvd_coeff ..
theorem Vertical.eval (h : Vertical A n M) (f : Poly) : knot A^n ∣ M.eval f := by
  simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_C] using
    (map_dvd (Polynomial.evalRingHom f) (show Polynomial.C _ ∣ M from h))
theorem Vertical.projected (h : Vertical A n M) (W : Root P (label y)) (j : ℕ) :
    knot A^n ∣ project W j M := project_vertical W h
theorem Vertical.weak (h : Vertical A n M) (hj : j ≤ n) : Vertical A j M :=
  (map_dvd Polynomial.C (pow_dvd_pow (knot A) hj)).trans h
theorem vertical_base (h : ∀ x : L, knot A ∣ M.eval (Polynomial.C x)) :
    Polynomial.C (knot A) ∣ M := by
  have hm : M.map (Polynomial.evalRingHom A.α) = 0 := by
    apply Polynomial.funext
    intro x
    have he := Polynomial.eval_map_apply (p := M) (Polynomial.evalRingHom A.α) (Polynomial.C x)
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C] at he
    rw [he,Polynomial.eval_zero]
    exact Polynomial.dvd_iff_isRoot.mp (h x)
  refine (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i => Polynomial.dvd_iff_isRoot.mpr ?_
  have hh := congrArg (fun p : Poly => p.coeff i) hm
  simpa only [Polynomial.IsRoot.def,Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] using hh
theorem vertical_of_eval (h : ∀ x : L, knot A^n ∣ M.eval (Polynomial.C x)) : Vertical A n M := by
  induction n generalizing M with
  | zero => simp [Vertical]
  | succ n ih =>
    have hh := vertical_base (A := A) (M := M) (fun x =>
      (dvd_pow_self (knot A) (Nat.succ_ne_zero n)).trans (h x))
    obtain ⟨N,hn⟩ := hh
    rw [hn,Vertical,pow_succ',map_mul]
    refine mul_dvd_mul (dvd_refl _) (ih ?_)
    intro x
    have he := h x
    rw [hn,pow_succ',Polynomial.eval_mul,Polynomial.eval_C] at he
    exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero A.α)).mp he
def localize (A : Frame) (z : L) (M : Band) :=
  (Polynomial.taylor (Polynomial.C (A.c z)) M).comp (Polynomial.C (knot A)*Polynomial.X)
def Thick (A : Frame) (z : L) (n : ℕ) (M : Band) := Vertical A n (localize A z M)
theorem thick (h : ∀ f, A.hit f z → knot A^n ∣ M.eval f) : Thick A z n M := by
  apply vertical_of_eval
  intro x
  rw [localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.taylor_eval]
  apply h
  simp [Frame.hit,knot]
theorem Thick.hit (h : Thick A z n M) (hf : A.hit u z) : knot A^n ∣ M.eval u := by
  have hs : knot A ∣ u-Polynomial.C (A.c z) := by
    rw [knot,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,
      Polynomial.eval_C,show u.eval A.α = A.c z from hf,sub_self]
  obtain ⟨v,hv⟩ := hs
  have he := Vertical.eval h v
  rwa [localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.taylor_eval,← hv,sub_add_cancel] at he
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformThick -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem strip {S : Type} [CommRing S] [IsDomain S] {a b t : S} (ht : Prime t)
    (ha : ¬t^(n+1) ∣ a) (h : t^(m+n) ∣ a*b) : t^m ∣ b := by
  induction n generalizing a with
  | zero =>
    rw [pow_one] at ha
    exact ht.pow_dvd_of_dvd_mul_left _ ha h
  | succ n ih =>
    by_cases he : t ∣ a
    · obtain ⟨c,rfl⟩ := he
      apply ih (a := c) (fun hd => ha (by rw [pow_succ']; exact mul_dvd_mul_left _ hd))
      rw [← Nat.add_assoc,pow_succ',mul_assoc] at h
      exact (mul_dvd_mul_iff_left ht.ne_zero).mp h
    · exact ht.pow_dvd_of_dvd_mul_left _ he ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)
theorem vertical_strip (ha : ¬Vertical A (n+1) M) (h : Vertical A (m+n) (M*N)) :
    Vertical A m N := by
  unfold Vertical at *
  rw [map_pow] at ha h ⊢
  exact strip (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C _)) ha h
theorem axis_local (A : Frame) (z : L) (W : Root P (label y)) :
    localize A z (axis W) =
      Polynomial.C (W.adjust (Polynomial.C (A.c z))) +
      Polynomial.C (W.Q*knot A)*Polynomial.X := by
  rw [localize,axis,Root.adjust,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.taylor_C,Polynomial.taylor_X,Polynomial.add_comp,Polynomial.C_comp,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,
    map_add,map_mul,map_mul]
  ring
theorem Thick.drop {W : Root P (label y)} (h : Thick A (label y) (m+n) (axis W*N))
    (hn : (W.Good A ∧ n=1) ∨ (¬W.Good A ∧ n=0)) : Thick A (label y) m N := by
  have he : ¬Vertical A (n+1) (localize A (label y) (axis W)) := by
    rw [axis_local,vertical_iff]
    rintro hh
    rcases hn with ⟨hg,rfl⟩|⟨hg,rfl⟩
    · have h₁ := hh 1
      simp only [Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,ite_false,
        Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,zero_add] at h₁
      rw [pow_succ] at h₁
      have h₂ := (mul_dvd_mul_iff_right (Polynomial.X_sub_C_ne_zero A.α)).mp h₁
      rw [pow_one] at h₂
      exact W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp h₂)
    · apply hg
      apply Polynomial.dvd_iff_isRoot.mp
      simpa [knot] using hh 0
  apply vertical_strip he
  unfold Thick localize at h
  rw [Polynomial.taylor_mul,Polynomial.mul_comp] at h
  exact h
theorem Thick.weak (h : Thick A z n M) (hj : j ≤ n) : Thick A z j M :=
  Vertical.weak h hj
theorem Thick.terms (h : Thick A z n M) (i : ℕ) (hk : k+i ≤ n) :
    knot A^k ∣ (Polynomial.taylor (Polynomial.C (A.c z)) M).coeff i := by
  have hh := vertical_iff.mp h i
  rw [localize,Polynomial.comp_C_mul_X_coeff] at hh
  have he := (pow_dvd_pow _ hk).trans hh
  rw [pow_add] at he
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero A.α))).mp he
theorem vertical_translate (u : Poly) (h : Vertical A n (Polynomial.taylor u M)) :
    Vertical A n M := by
  apply vertical_of_eval
  intro x
  have hd := h.eval (Polynomial.C x-u)
  rwa [Polynomial.taylor_eval,sub_add_cancel] at hd
theorem Thick.vertical (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    Vertical A k M := by
  apply vertical_translate (Polynomial.C (A.c z))
  rw [vertical_iff]
  intro i
  by_cases hi : i ≤ j
  · exact h.terms i (by omega)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)]
  exact dvd_zero _
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformLeading -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem top_taylor (hM : M.natDegree ≤ j) (u : Poly) :
    (Polynomial.taylor u M).coeff j = M.coeff j := by
  rcases hM.eq_or_lt with rfl|h
  · exact Polynomial.coeff_taylor_natDegree ..
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; exact h)]
def highest (u : Poly) (j : ℕ) (M : Band) :=
  Polynomial.C (M.coeff j)*(Polynomial.X-Polynomial.C u)^j
theorem Thick.highest_term (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    Vertical A (k+1) (M - highest (Polynomial.C (A.c z)) j M) := by
  apply vertical_translate (Polynomial.C (A.c z))
  rw [vertical_iff,highest,map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.taylor_pow,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
  intro i
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
  split
  · subst i
    rw [top_taylor hM,sub_self]
    exact dvd_zero _
  · rename_i hi
    rw [sub_zero]
    by_cases hl : i < j
    · exact h.terms i (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)]
    exact dvd_zero _
theorem Thick.boost (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n)
    (u : Poly) (hd : u.eval A.α ≠ A.c z) (he : knot A^(k+1) ∣ M.eval u) :
    Vertical A (k+1) M := by
  let t := Polynomial.C (A.c z)
  have hh := h.highest_term hM hk
  have hv := hh.eval u
  rw [highest,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hv
  have hu := (dvd_sub_right he).mp hv
  have hc : IsCoprime (knot A) (u-t) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh => hd (by
      have he := Polynomial.dvd_iff_isRoot.mp hh
      rw [Polynomial.IsRoot.def,Polynomial.eval_sub,show t.eval A.α = A.c z from Polynomial.eval_C,
        sub_eq_zero] at he
      exact he)
  have hm := hc.pow.dvd_of_dvd_mul_right hu
  unfold Vertical at *
  exact (dvd_sub_left (dvd_mul_of_dvd_left (map_dvd Polynomial.C hm)
    ((Polynomial.X-Polynomial.C t)^j))).mp hh
theorem Vertical.sub {J : Band} (h : Vertical A k (M-J)) (hj : Vertical A k J) :
    Vertical A k M := (dvd_sub_left hj).mp h
theorem Vertical.divide {W : Root P (label y)} (h : Vertical A k (axis W*M)) :
    Vertical A k M := by
  have h₀ : ¬Vertical A (0+1) (axis W) := by
    rw [vertical_iff]
    intro hh
    apply Polynomial.not_isUnit_X_sub_C A.α
    apply W.primitive
    · simpa [axis,knot] using hh 1
    · simpa [axis,knot] using hh 0
  exact vertical_strip h₀ h
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformStation -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
structure Station (D : Mate W) (R : Entry P A q) : Prop where
  main : xVar^q ∣ A.shift P
  line : Flank.line (A.move P) ≠ 0 → (Flank.line (A.move P)).eval (label y) ≠ 0
namespace Station
variable (S : Station D R)
include S
theorem action : xVar^R.tag.main ∣ A.shift P := by rw [R.main]; exact S.main
theorem secondary (hs : R.tag.simple) :
    R.D.c (label y) ≠ A.c (label y) ∧
      knot A^(R.tag.second+1) ∣ D.form.eval (Polynomial.C (R.D.c (label y))) := by
  have b := R.branch hs
  have h₄ : xVar^4 ∣ A.shift P := by
    have he : R.tag.main = 4 := by rcases hs with h|h <;> rw [h] <;> rfl
    have h := S.action
    rwa [he] at h
  have hd := D.shares₄ h₄
  have hk : knot R.D = knot A := by rw [knot,knot,R.same]
  have hh : D.Shares R.D 1 := by rwa [Mate.Shares,hk]
  refine ⟨?_,?_⟩
  · exact sub_ne_zero.mp (right_ne_zero_of_mul ((b.root (label y)).trans_ne (S.line b.active)))
  · rw [← hk]
    exact D.hit_order hh R.action Polynomial.eval_C
omit S in
theorem fourth (ht : xVar^4 ∣ A.shift P) :
    Thick A (label y) 5 D.form ∧ Vertical A 1 D.form := by
  have hh : Thick A (label y) 5 D.form :=
    thick (fun _ => D.hit_order (D.shares₄ ht) ht)
  exact ⟨hh,hh.vertical D.degree (by decide)⟩
theorem twin (hs : R.tag.simple) : Vertical A 2 D.form := by
  have h₄ : xVar^4 ∣ A.shift P := by
    have he : R.tag.main = 4 := by rcases hs with h|h <;> rw [h] <;> rfl
    have h := S.action
    rwa [he] at h
  obtain ⟨hd,hm⟩ := S.secondary hs
  refine (fourth (D := D) h₄).1.boost D.degree (by decide) _
    (by rwa [Polynomial.eval_C]) ?_
  refine (pow_dvd_pow _ ?_).trans hm
  rcases hs with h|h <;> rw [h] <;> decide
omit S in
theorem third (ht : xVar^3 ∣ A.shift P) (hg : ¬ W.Good A) :
    Thick A (label y) 4 D.form ∧ Vertical A 1 D.form := by
  have hs := D.shares₃ hg ht
  refine ⟨thick (fun _ => D.hit_order hs ht),?_⟩
  exact dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.1) _)
    (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.2) _)
omit S in
theorem fifth (ht : xVar^5 ∣ A.shift P) (hg : ¬ W.Good A) :
    Thick A (label y) 7 D.form ∧ Vertical A 3 D.form := by
  have hh : Thick A (label y) 7 D.form :=
    thick (fun _ => D.hit_order (D.shares₅ hg ht) ht)
  exact ⟨hh,hh.vertical D.degree (by decide)⟩
end Station
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformOrdinary -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
def pTest (D : Mate W) := W.R^3 * Biform.project W 4 D.form
def pWeight : Tag → ℕ
  | .n₃ => 3 | .mobile => 4 | .forced => 4 | .once => 5 | .twice => 5 | .five => 9 | _ => 0
theorem pTest_bound (D : Mate W) : (pTest D).natDegree ≤ 4*d₀+5*(ht P-4*d₀) := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow]
  have h₀ := Biform.project_bound W D.degree D.small
  have h₁ := Link.radius_le W
  omega
namespace Station
variable (S : Station D R)
include S
theorem p_four (hh : R.tag.main = 4) :
    knot A^(if R.tag.simple then 5 else 4) ∣ pTest D := by
  have ht := S.action
  rw [hh] at ht
  have h₀ : knot A^(1*3) ∣ W.R^3 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (D.shares₄ ht).1 _
  split
  · rename_i hs
    rw [show 5=1*3+2 by decide,pow_add]
    exact mul_dvd_mul h₀ ((S.twin hs).projected W 4)
  · have hm := mul_dvd_mul h₀ ((fourth (D := D) ht).2.projected W 4)
    rw [← pow_add] at hm
    exact hm
theorem p_local : knot A^(pWeight R.tag) ∣ pTest D := by
  have ht := S.action
  by_cases hs : R.tag.main = 4
  · have hw : pWeight R.tag = if R.tag.simple then 5 else 4 := by
      revert hs
      generalize R.tag = v
      cases v <;> simp [Tag.simple,Tag.main,pWeight]
    rw [hw]
    exact S.p_four hs
  by_cases hs' : R.tag.main = 5
  · have hw : pWeight R.tag = 9 := by
      revert hs' hs
      generalize R.tag = v
      cases v <;> decide
    rw [hw]
    rw [hs'] at ht
    by_cases hg : W.Good A
    · have hd := D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)
      rw [show 9=1*3+6 by decide,pow_add,pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hd.1 _) (project_good W D.degree hg (by decide)
        (fun _ => D.hit_order hd ht))
    · rw [show 9=2*3+3 by decide,pow_add,pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (D.shares₅ hg ht).1 _)
        ((fifth (D := D) ht hg).2.projected W 4)
  by_cases h₃ : R.tag.main = 3
  · have hw : pWeight R.tag = 3 := by
      revert h₃ hs' hs
      generalize R.tag = v
      cases v <;> decide
    rw [hw]
    rw [h₃] at ht
    by_cases hg : W.Good A
    · exact dvd_mul_of_dvd_right (project_good W D.degree hg (by decide)
        (fun _ => D.hit_order (D.shares₀ A) ht)) _
    · have h := (D.shares₃ hg ht).1
      rw [pow_one] at h
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 3) _
  have hw : pWeight R.tag = 0 := by
    revert h₃ hs' hs
    generalize R.tag = v
    cases v <;> decide
  rw [hw,pow_zero]
  exact one_dvd _
end Station
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformPrice -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def Ordinary : Prop :=
  (∑ i, pWeight (R.tags i)) + 6*B.natDegree ≤ 4*d₀+5*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) (D : Mate U.T) (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem station (i : I) : Station D (R i) := ⟨C₀.exact_order.vanish i,U.regular i⟩
theorem ordinary (hn : Biform.project U.T 4 D.form ≠ 0) : Ordinary C₀ R := by
  have hp : pTest D ≠ 0 := mul_ne_zero (pow_ne_zero _ U.T.r_ne) hn
  have hh : Sheet.lift B^6 ∣ pTest D := by
    rw [show 6=2*3 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd U.square _) _
  exact (debit hp hh (fun i => pWeight (R.tags i)) (fun i => (U.station D R i).p_local)
    C₀.grid.injective (lift_clean h.sites)).trans (pTest_bound D)
end Witness
theorem first_extension (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Ordinary C₀ R ∨ ∃ (U : Witness C₀) (D : Mate U.T) (M : Band),
      D.form = Biform.axis U.T*M ∧ M ≠ 0 ∧ M.natDegree ≤ 3 ∧
      Biform.Small M (3*d₀+2*(ht C₀.P-4*d₀)-2*Link.radius U.T) := by
  obtain ⟨U⟩ := C₀.witness hs
  obtain ⟨D⟩ := U.mate
  by_cases he : Biform.project U.T 4 D.form = 0
  · obtain ⟨M,hm,hn,ha,hb,hc⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small he
    exact Or.inr ⟨U,D,M,hm,hn,ha,hb.extend (by omega)⟩
  exact Or.inl (U.ordinary D R he)
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformResidue -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem highest_degree (u : Poly) (M : Band) (j : ℕ) : (highest u j M).natDegree ≤ j := by
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
theorem project_sub (W : Root P (label y)) (M N : Band) (n : ℕ) :
    project W n (M-N) = project W n M - project W n N := by
  have h (J : Band) (hJ : J.support ⊆ M.support ∪ N.support) :
      project W n J =
        ∑ i ∈ M.support ∪ N.support, J.coeff i*(-W.N)^i * W.Q^(n-i) := by
    refine Finset.sum_subset hJ fun i _ hi => ?_
    rw [Polynomial.notMem_support_iff.mp hi,zero_mul,zero_mul]
  have hr : (M-N).support ⊆ M.support ∪ N.support := by
    intro i hi
    rw [Finset.mem_union]
    by_contra! hn
    exact (Polynomial.mem_support_iff.mp hi) (by rw [Polynomial.coeff_sub,
      Polynomial.notMem_support_iff.mp hn.1,Polynomial.notMem_support_iff.mp hn.2,sub_zero])
  rw [h _ hr,h M subset_union_left,h N subset_union_right,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_sub,sub_mul,sub_mul]
theorem project_highest (u : Poly) (M : Band) (j : ℕ) :
    project W j (highest u j M) = M.coeff j * (-W.adjust u)^j := by
  have he : axis W ∣ (Polynomial.C W.Q * (Polynomial.X-Polynomial.C u))^j -
      (Polynomial.C (-W.adjust u) : Band)^j := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [Root.adjust,map_neg,map_add,map_mul]
    convert dvd_refl (axis W) using 1
    unfold axis
    ring
  have h := dvd_mul_of_dvd_left he (Polynomial.C (M.coeff j))
  have hh := dvd_sub h (axis_remainder W (highest_degree u M j))
  have hc : axis W ∣ Polynomial.C (project W j (highest u j M) -
      M.coeff j*(-W.adjust u)^j) := by
    convert hh using 1
    rw [highest,map_sub,map_mul,map_pow,mul_pow]
    ring
  by_contra hn
  have := Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
  rw [axis_degree,Polynomial.natDegree_C] at this
  omega
variable {A : Frame}
theorem top_residue (h : Thick A (label y) n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    knot A^(k+1) ∣ project W j M - M.coeff j*(-W.adjust (Link.near A y))^j := by
  have hh := (h.highest_term hM hk).projected W j
  rw [project_sub,project_highest] at hh
  exact hh
theorem initial_residue (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^(k+1+1) ∣ A.shift P) :
    knot A^k ∣ W.I₀ - W.R*(2*W.adjust (Link.near A y)^3) := by
  have hh : A.hit (Link.near A y) (label y) := Polynomial.eval_C
  have hs : knot A^k ∣ sample (Link.near A y) (label y) (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ k)).trans (Root.slope_contact A ht))
  have hm := A.contact_at hh (Root.mixed_contact A hv ht)
  rw [W.identity hu hv (Link.near A y),add_sub_cancel_right]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformCubic -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
structure Cubic (D : Mate W) where
  M : Band
  eqn : D.form = Biform.axis W*M
  nz : M ≠ 0
  degree : M.natDegree ≤ 3
  small : Small M (3*d₀+2*(ht P-4*d₀)-2*Link.radius W)
theorem initial_bound (W : Root P (label y)) (hu : jdeg P = 4) :
    W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*Link.radius W := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hN := (Link.radius_eq W).1
  have hQ := (radius_eq W).2
  have hR := radius_le W
  have hh := quartic_ht hu
  have hI : W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*Link.radius W := by
    unfold Root.I₀
    apply deg_more
    · exact deg_both
        ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label y))).trans (by omega))
        ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label y))).trans (by omega))
    · exact (deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
  exact hI
namespace Cubic
variable (J : Cubic D)
def p := J.M.coeff 3
def middle := Biform.project W 3 J.M
def test := 2*W.R*J.middle + J.p*W.I₀
theorem top_degree : J.p.natDegree ≤ 2*(ht P-4*d₀)-2*Link.radius W := by
  by_cases hh : J.p = 0
  · rw [hh,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  unfold p at *
  have h := J.small 3 hh
  unfold d₀ at *
  omega
theorem mid_degree : J.middle.natDegree ≤ 3*d₀+2*(ht P-4*d₀)+Link.radius W := by
  have := Link.radius_le W
  exact (Biform.project_bound W J.degree J.small).trans (by omega)
theorem test_degree (hu : jdeg P = 4) :
    J.test.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hR := Link.radius_le W
  exact Link.deg_more ((Link.deg_mul (Link.deg_mul h₂ (le_refl _)) J.mid_degree).trans (by omega))
    ((Link.deg_mul J.top_degree (initial_bound W hu)).trans (by omega))
theorem thick_of_good (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hl : j+1 ≤ n+k) : Thick A (label y) j J.M := by
  have hh := thick (M := D.form) (A := A) (z := label y) (fun _ => D.hit_order hs ht)
  rw [J.eqn] at hh
  exact (hh.weak hl).drop (Or.inl ⟨hg,rfl⟩)
theorem thick_of_bad (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) : Thick A (label y) (n+k) J.M := by
  have hh := thick (M := D.form) (A := A) (z := label y) (fun _ => D.hit_order hs ht)
  rw [J.eqn] at hh
  exact Thick.drop (n := 0) hh (Or.inr ⟨hg,rfl⟩)
end Cubic
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformCancellation -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem top_div (h : Vertical A k J.M) : knot A^k ∣ J.p := vertical_iff.mp h 3
theorem middle_good (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hl : j+1 ≤ n+k) (hj : 1 ≤ j) : knot A^j ∣ J.middle :=
  Biform.project_good W J.degree hg hj (fun _ => (J.thick_of_good ht hs hg hl).hit)
theorem test_good (ht : xVar^(n+1) ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hn : 1 ≤ n) (hj : j=0 ∨ j+3 ≤ n+k)
    (hm : m ≤ k+(n+k)) (hm' : m ≤ j+n) : knot A^m ∣ J.test := by
  have hx : knot A^(k+(n+k)) ∣ 2*W.R*J.middle := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) (J.middle_good ht hs hg (by omega) (by omega))
  have hp : knot A^j ∣ J.p := by
    rcases hj with rfl|h
    · rw [pow_zero]; exact one_dvd _
    exact J.top_div ((J.thick_of_good (j := n+k) ht hs hg (by omega)).vertical J.degree h)
  refine dvd_add ((pow_dvd_pow _ hm).trans hx) ((pow_dvd_pow _ hm').trans ?_)
  rw [pow_add]
  exact mul_dvd_mul hp (W.contact A hg hn D.jet D.slope_cap ht)
theorem test_bad (ht : xVar^(n+1+1) ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) (hj : j+3 ≤ n+1+1+k)
    (hm : m ≤ k+(j+1)) (hm' : m ≤ j+n) : knot A^m ∣ J.test := by
  have hh := J.thick_of_bad ht hs hg
  have hp := J.top_div (hh.vertical J.degree hj)
  have h₁ := Biform.top_residue W hh J.degree hj
  have h₂ := Biform.initial_residue W D.jet D.slope_cap ht
  let a := W.adjust (Link.near A y)
  have hx : J.test =
      2 * W.R * (J.middle-J.p*(-a)^3) + J.p * (W.I₀-W.R*(2*a^3)) := by
    unfold test
    ring
  rw [hx]
  refine dvd_add ((pow_dvd_pow _ hm).trans ?_) ((pow_dvd_pow _ hm').trans ?_)
  · rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) h₁
  · rw [pow_add]
    exact mul_dvd_mul hp h₂
theorem test_three (ht : xVar^3 ∣ A.shift P) : knot A^2 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 2) (j := 0) ht (D.shares₀ A) hg (by decide)
      (Or.inl rfl) (by decide) (by decide)
  · exact J.test_bad (n := 1) (j := 1) ht (D.shares₃ hg ht) hg (by decide)
      (by decide) (by decide)
theorem test_four (ht : xVar^4 ∣ A.shift P) : knot A^4 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 3) (j := 1) ht (D.shares₄ ht) hg (by decide)
      (Or.inr (by decide)) (by decide) (by decide)
  · exact J.test_bad (n := 2) (j := 2) ht (D.shares₄ ht) hg (by decide)
      (by decide) (by decide)
theorem test_five (ht : xVar^5 ∣ A.shift P) : knot A^6 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 4) (j := 2) ht
      (D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)) hg (by decide)
      (Or.inr (by decide)) (by decide) (by decide)
  · exact J.test_bad (n := 3) (j := 4) ht (D.shares₅ hg ht) hg (by decide)
      (by decide) (by decide)
end Cubic
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformPressure -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
def charge (q : ℕ) :=
  (if 3 ≤ q then 2 else 0) + (if 4 ≤ q then 2 else 0) + (if 5 ≤ q then 2 else 0)
theorem charge_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, charge (q i) = 2*(univ.filter fun i => 3 ≤ q i).card +
      2*(univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [charge,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 2]
theorem test_order (ht : xVar^n ∣ A.shift P) : knot A^(charge n) ∣ J.test := by
  by_cases h₅ : 5 ≤ n
  · have hs : charge n = 6 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_five ((pow_dvd_pow _ h₅).trans ht)
  by_cases h₄ : 4 ≤ n
  · have hs : charge n = 4 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_four ((pow_dvd_pow _ h₄).trans ht)
  by_cases h₃ : 3 ≤ n
  · have hs : charge n = 2 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_three ((pow_dvd_pow _ h₃).trans ht)
  have hs : charge n = 0 := by unfold charge; split_ifs <;> omega
  rw [hs,pow_zero]
  exact one_dvd _
end Cubic
namespace Shared.Fixed
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} (C₀ : Fixed h E)
def Balanced : Prop :=
  2*cnt C₀.q 3 + 2*cnt C₀.q 4 + 2*cnt C₀.q 5 + 2*B.natDegree ≤
    3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T} (J : Cubic D)
theorem balanced (hn : J.test ≠ 0) : Balanced C₀ := by
  have hh : Sheet.lift B^2 ∣ J.test := dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right U.square _) _) (dvd_mul_of_dvd_right U.phase _)
  unfold Balanced cnt
  rw [← Cubic.charge_sum]
  exact (debit hn hh _ (fun i => J.test_order (C₀.exact_order.vanish i))
    C₀.grid.injective (lift_clean h.sites)).trans (J.test_degree C₀.jet)
end Witness
theorem second_extension (hs : 1000000000 ≤ degreeOf 3 C₀.P)
    (R : Cards C₀.P (frame r B V F w) C₀.q) :
    Ordinary C₀ R ∨ Balanced C₀ ∨
      ∃ (U : Witness C₀) (D : Mate U.T) (J : Cubic D), J.test = 0 := by
  rcases C₀.first_extension R hs with h₀|⟨U,D,M,hm,hn,ha,hb⟩
  · exact Or.inl h₀
  let J : Cubic D := ⟨M,hm,hn,ha,hb⟩
  by_cases he : J.test = 0
  · exact Or.inr (Or.inr ⟨U,D,J,he⟩)
  exact Or.inr (Or.inl (U.balanced J he))
end Shared.Fixed
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformAlternate -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem primary (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) (hj : j+3 ≤ n+k) : Vertical A j J.M :=
  (J.thick_of_bad ht hs hg).vertical J.degree hj
theorem alternate (S : Station D R) (ht : R.tag = .twice) :
    ¬ W.Good R.D := by
  have hs : R.tag.simple := Or.inr ht
  have b := R.branch hs
  have hn := S.line b.active
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  have h₂ := R.action
  rw [ht,Tag.second] at h₂
  have he := b.pulse (n := 0) h₂ hn
  push_cast at he
  intro hg
  unfold Root.Good at hg
  rw [b.same] at hg
  have ho := Flank.overlap W D.jet D.slope_cap h₄ b.ready hg
  rw [Polynomial.eval_C] at ho
  have h₅ : (5:L) ≠ 0 := by
    change ((5:ℕ):L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  apply hn
  apply (mul_eq_zero.mp (show 5 * (Flank.line (A.move P)).eval (label y) = 0 from ?_)).resolve_left h₅
  linear_combination 3*he-ho
theorem twice (S : Station D R) (ht : R.tag = .twice) (hg : ¬ W.Good A) :
    Vertical A 3 J.M := by
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  obtain ⟨hd,hm⟩ := S.secondary (Or.inr ht)
  rw [ht,Tag.second,J.eqn,Polynomial.eval_mul,axis_eval] at hm
  have hc : IsCoprime (knot A) (W.adjust (Polynomial.C (R.D.c (label y)))) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh =>
      alternate S ht (by rw [Root.Good,R.same]; exact Polynomial.dvd_iff_isRoot.mp hh)
  exact (J.thick_of_bad h₄ (D.shares₄ h₄) hg).boost J.degree (by decide) _
    (by rwa [Polynomial.eval_C]) (hc.pow_left.dvd_of_dvd_mul_left hm)
def row : Tag → ℕ
  | .n₃ => 2 | .mobile => 3 | .forced => 3 | .once => 3 | .twice => 4 | .five => 6 | _ => 0
def probe := W.R * J.middle
theorem probe_degree : J.probe.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have := Link.radius_le W
  exact (Link.deg_mul (le_refl _) J.mid_degree).trans (by omega)
theorem probe_three (ht : xVar^3 ∣ A.shift P) : knot A^2 ∣ J.probe := by
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (J.middle_good ht (D.shares₀ A) hg (by decide) (by decide)) _
  · have hs := D.shares₃ hg ht
    have he := mul_dvd_mul hs.1 ((J.primary (j := 1) ht hs hg (by decide)).projected W 3)
    rw [← pow_add] at he
    exact he
theorem probe_four (ht : xVar^4 ∣ A.shift P) : knot A^3 ∣ J.probe := by
  have hs := D.shares₄ ht
  rw [show 3=1+2 by decide,pow_add]
  apply mul_dvd_mul hs.1
  by_cases hg : W.Good A
  · exact J.middle_good ht hs hg (by decide) (by decide)
  · exact (J.primary ht hs hg (by decide)).projected W 3
theorem probe_five (ht : xVar^5 ∣ A.shift P) : knot A^6 ∣ J.probe := by
  by_cases hg : W.Good A
  · have hs := D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)
    rw [show 6=1+5 by decide,pow_add]
    exact mul_dvd_mul hs.1 (J.middle_good ht hs hg (by decide) (by decide))
  · have hs := D.shares₅ hg ht
    rw [show 6=2+4 by decide,pow_add]
    exact mul_dvd_mul hs.1 ((J.primary (j := 4) ht hs hg (by decide)).projected W 3)
end Cubic
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformDivisor -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem spread_dvd (Δ : Finset K) (hl : M.natDegree < Δ.card)
    (h : ∀ y ∈ Δ, u ∣ M.eval (Polynomial.C (label y))) :
    Polynomial.C u ∣ M := by
  induction Δ using Finset.induction_on generalizing M with
  | empty => simp at hl
  | @insert y Δ hy ih =>
    let c := Polynomial.C (label y)
    have hd : u ∣ M.eval c := h y (mem_insert_self ..)
    have hv := map_dvd (Polynomial.C : Poly →+* Band) hd
    by_cases hc : M = Polynomial.C (M.eval c)
    · exact hc.symm ▸ hv
    have hh : M - Polynomial.C (M.eval c) ≠ 0 := sub_ne_zero.mpr hc
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show (M-Polynomial.C (M.eval c)).IsRoot c by
        rw [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_self])
    have hn := right_ne_zero_of_mul (hQ.symm.trans_ne hh)
    have hdeg := (Polynomial.natDegree_sub_le M (Polynomial.C (M.eval c)))
    rw [hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hn,
      Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C] at hdeg
    rw [card_insert_of_notMem hy] at hl
    apply (dvd_sub_left hv).mp
    rw [hQ]
    apply dvd_mul_of_dvd_right
    apply ih (by omega)
    intro z hz
    have hu : IsUnit (Polynomial.C (label z)-c) := by
      rw [show c = Polynomial.C (label y) from rfl,← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne
        (show z ≠ y by rintro rfl; contradiction)))).map Polynomial.C
    have he := congrArg (Polynomial.eval (Polynomial.C (label z))) hQ
    rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] at he
    apply hu.dvd_mul_left.mp
    rw [← he]
    exact dvd_sub (h _ (mem_insert_of_mem hz)) hd
theorem high_dvd (hv : Polynomial.C u ∣ M + Polynomial.X^n*N) (hm : M.natDegree < n) :
    Polynomial.C u ∣ N := by
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hv ⊢
  intro i
  have hh := hv (i+n)
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
    (show M.natDegree < i+n by omega),zero_add] at hh
  exact hh
theorem split_inherits {Q : Panel} (hs : Split P Q)
    (hd : Polynomial.C u ∣ Projection.expand 0 (crown P)) : Polynomial.C u ∣ Projection.expand 0 (crown Q) := by
  obtain ⟨b,R,hr,hk⟩ := hs
  have hv := dvd_mul_of_dvd_right hd (Projection.expand 0 (Miss.zp b))
  rw [← map_mul,← gate_crown.pure,hr,gate_crown.simple,← Miss.zp_X,← map_pow,
    gate_crown.pure,map_add,map_mul,map_pow,Miss.zp_X,map_pow,
    show Projection.expand 0 zVar = Polynomial.X from eval₂Hom_X' ..] at hv
  exact high_dvd hv ((expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega)))
end Biform
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformSquare -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
variable {C₀} (U : Witness C₀) {D : Mate U.T}
theorem Witness.splitMate : ∃ D : Mate U.T, Split C₀.P D.G := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,U.split⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
theorem Witness.den : Sheet.lift B ∣ U.T.Q := by
  rw [U.same,C₀.sameQ]
  exact C₀.denominator
theorem Witness.scaled (hs : Split C₀.P D.G) : Sheet.lift B^2 ∣ D.R := by
  have hh : Polynomial.C (Sheet.lift B^2*U.T.Q) ∣ Projection.expand 0 (crown C₀.P) := by
    apply Biform.spread_dvd C₀.Ω
    · have h₁ := C₀.square_cost
      have h₂ := C₀.seed
      have h₃ := C₀.size
      have h₄ := C₀.lower
      exact (expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega))
    intro y hy
    obtain ⟨T,hT,_,hd⟩ := C₀.paid hy
    rw [expand_eval,← T.lead,hT,U.same]
    exact mul_dvd_mul hd (dvd_refl _)
  have ht := map_dvd (Polynomial.evalRingHom (Polynomial.C (label U.y))) (Biform.split_inherits hs hh)
  rw [Polynomial.coe_evalRingHom,Polynomial.eval_C,expand_eval,← D.lead] at ht
  exact (mul_dvd_mul_iff_right U.T.q_ne).mp ht
theorem Witness.form_scaled (hs : Split C₀.P D.G) : Polynomial.C (Sheet.lift B^2) ∣ D.form :=
  dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C U.square) _)
    (dvd_mul_of_dvd_left (map_dvd Polynomial.C (U.scaled hs)) _)
theorem Witness.divide {M : Band}
    (hd : Polynomial.C (Sheet.lift B^2) ∣ Biform.axis U.T * M) :
    Polynomial.C (Sheet.lift B^2) ∣ M := by
  have hh : IsRelPrime (Polynomial.C (Sheet.lift B) : Band) (Biform.axis U.T) :=
    (Biform.coprime_axis U.T).symm.of_dvd_left (map_dvd Polynomial.C U.den)
  rw [map_pow] at hd ⊢
  exact hh.pow_left.dvd_of_dvd_mul_left hd
theorem Witness.cubic_scaled (hs : Split C₀.P D.G) (J : Cubic D) :
    Polynomial.C (Sheet.lift B^2) ∣ J.M := U.divide (J.eqn ▸ U.form_scaled hs)
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformFirst -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem probe_twice (S : Station D R) (ht : R.tag = .twice) : knot A^4 ∣ J.probe := by
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (J.middle_good h₄ (D.shares₄ h₄) hg (by decide) (by decide)) _
  have he := mul_dvd_mul (D.shares₄ h₄).1 ((J.twice S ht hg).projected W 3)
  rw [← pow_add] at he
  exact he
theorem probe_local (S : Station D R) : knot A^(row R.tag) ∣ J.probe := by
  have h := S.action
  cases he : R.tag <;> rw [he] at h
  · simp [row]
  · simp [row]
  · simp [row]
  · exact J.probe_three h
  · exact J.probe_four h
  · exact J.probe_four h
  · exact J.probe_twice S he
  · exact J.probe_four h
  · exact J.probe_five h
theorem thin (hi : W.I₀ ≠ 0) (ht : J.test = 0) (hm : J.middle = 0) :
    J.M.natDegree ≤ 2 := by
  rw [test,hm,mul_zero,zero_add] at ht
  have hp := (mul_eq_zero.mp ht).resolve_right hi
  have := J.degree
  by_contra hn
  unfold p at hp
  rw [← show J.M.natDegree = 3 by omega] at hp
  exact (Polynomial.leadingCoeff_ne_zero.mpr J.nz) hp
theorem lift_middle (h : J.M.natDegree ≤ 2) :
    J.middle = Biform.project W 2 J.M * W.Q := by
  rw [middle,Biform.project,Biform.project,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hs := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h
  rw [mul_assoc (_*_),← pow_succ,show 2-i+1 = 3-i by omega]
end Cubic
structure LinearPart (D : Mate W) where
  J : Cubic D
  N : Band
  eqn : J.M = Biform.axis W * N
  nz : N ≠ 0
  degree : N.natDegree ≤ 1
  small : Small N (2*d₀+2*(ht P-4*d₀)-3*Link.radius W)
  room : 3*Link.radius W ≤ 2*d₀+2*(ht P-4*d₀)
theorem Cubic.linear (J : Cubic D) (hi : W.I₀ ≠ 0) (ht : J.test = 0)
    (hm : J.middle = 0) : Nonempty (LinearPart D) := by
  have h := J.thin hi ht hm
  rw [J.lift_middle h] at hm
  obtain ⟨N,hn,h₀,h₁,h₂,h₃⟩ := Biform.quotient (j := 1) W h J.nz J.small
    ((mul_eq_zero.mp hm).resolve_right W.q_ne)
  exact ⟨⟨J,N,hn,h₀,h₁,h₂.extend (by omega),by unfold d₀ at *; omega⟩⟩
end Axis
end Pressure
end Quartz72
end
end
end UnitRevisedSky078

section UnitRevisedSky079
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformPhase -/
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
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J}
theorem radius_change (h : J.Size a b) (hf : J.f ≠ 0) (he : J.f.natDegree = a) :
    radius J.W ≤ radius J.Y₀ := by
  have hQ := (radius_eq J.Y₀).2
  have hN := (radius_eq J.Y₀).1
  rw [J.same] at hQ
  have hs : J.W.N.natDegree ≤ d₀ + radius J.Y₀ := by
    by_cases hn : J.W.N = 0
    · rw [hn,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    have hx := J.gluing
    rw [mul_sub,sub_eq_iff_eq_add] at hx
    have hh := deg_more ((deg_mul hQ h.bias).trans
      (show _ ≤ b + (a+(d₀+radius J.Y₀)) by omega)) (deg_mul h.base.le (deg_mul h.down hN))
    rw [← hx,Polynomial.natDegree_mul J.bn (mul_ne_zero hf hn),Polynomial.natDegree_mul hf hn,
      h.base,he] at hh
    omega
  exact max_le hQ (Nat.sub_le_iff_le_add.mpr (by omega))
end Link
namespace Fixed
open Projection Deck
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} (C₀ : Fixed h E)
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def CubicBound : Prop :=
  (∑ i, Cubic.row (R.tags i)) + 4*B.natDegree ≤ 3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T} (J : Cubic D)
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem row (hs : Split C₀.P D.G) (hn : J.middle ≠ 0) : CubicBound C₀ R := by
  have hp : J.probe ≠ 0 := mul_ne_zero U.T.r_ne hn
  have hh : Sheet.lift B^4 ∣ J.probe := by
    rw [show Sheet.lift B^4 = Sheet.lift B^2 * Sheet.lift B^2 from pow_add _ 2 2]
    exact mul_dvd_mul U.square (Biform.project_vertical U.T (U.cubic_scaled hs J))
  exact (debit hp hh (fun i => Cubic.row (R.tags i)) (fun i => J.probe_local (U.station D R i))
    C₀.grid.injective (lift_clean h.sites)).trans J.probe_degree
theorem radius : Link.radius C₀.U ≤ Link.radius U.T := by
  have hz := C₀.sub C₀.chosen
  have hy := (C₀.pairs U.y U.hy).1
  have hw := C₀.match_all C₀.z hz U.y hy
  have hf : Sheet.lift (F U.y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe U.y hy) 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F U.y)).natDegree = a := by rw [lift_degree,h.height _ hy]
  exact Link.radius_change (Link.join_size h U.same hw hz hy) hf he
theorem good (i : I) (hg : U.T.Good (frame r B V F w i)) : C₀.U.Good (frame r B V F w i) := by
  have hz := C₀.sub C₀.chosen
  have hy := (C₀.pairs U.y U.hy).1
  have hw := C₀.match_all C₀.z hz U.y hy
  have hl : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F U.y)) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => lift_clean (h.safe U.y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
  exact of_not_not (fun hu => Link.back (Link.at_join h U.same hw i)
    (Link.base_at h U.same hw i) hl hu hg)
end Witness
theorem force_ne : Link.force C₀.U ≠ 0 := by
  have hq := C₀.force
  rw [Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
  exact right_ne_zero_of_mul hq
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformSecond -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace LinearPart
variable (L₀ : LinearPart D)
def probe := Biform.project W 1 L₀.N
theorem probe_degree : L₀.probe.natDegree ≤ 2*d₀+2*(ht P-4*d₀)-2*Link.radius W := by
  have := L₀.room
  exact (Biform.project_bound W L₀.degree L₀.small).trans (by omega)
theorem good_part (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hj : j+2 ≤ n+k) : Thick A (label y) j L₀.N := by
  have he := L₀.J.thick_of_good (j := j+1) ht hs hg hj
  rw [L₀.eqn] at he
  exact he.drop (Or.inl ⟨hg,rfl⟩)
theorem bad_part (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k) :
    Thick A (label y) (n+k) L₀.N := by
  have he := L₀.J.thick_of_bad ht hs hg
  rw [L₀.eqn] at he
  exact Thick.drop (n := 0) he (Or.inr ⟨hg,rfl⟩)
variable {f : Poly}
theorem paid_good (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hf : knot A^n ∣ f) (hj : j+2 ≤ n+k) (hj' : 1 ≤ j) (hm : m ≤ j*2+n) :
    knot A^m ∣ L₀.probe^2*f := by
  have hd : knot A^j ∣ L₀.probe := Biform.project_good W L₀.degree hg hj'
    (fun _ => (L₀.good_part ht hg hs hj).hit)
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hf
theorem paid_bad (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k)
    (hj : j+1 ≤ n+k) (hm : m ≤ j*2) (f : Poly) :
    knot A^m ∣ L₀.probe^2*f := by
  have hd : knot A^j ∣ L₀.probe := ((L₀.bad_part ht hg hs).vertical L₀.degree hj).projected W 1
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
def cost (n : ℕ) :=
  (if 3 ≤ n then 5 else 0)+(if 4 ≤ n then 3 else 0)+(if 5 ≤ n then 4 else 0)
theorem cost_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, cost (q i) = 5*(univ.filter fun i => 3 ≤ q i).card +
      3*(univ.filter fun i => 4 ≤ q i).card + 4*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 5,mul_comm 3,mul_comm 4]
theorem local_pay (ht : xVar^n ∣ A.shift P) (hf : W.Good A → knot A^n ∣ f) :
    knot A^(cost n) ∣ L₀.probe^2*f := by
  have hs (j : ℕ) (hj : j ≤ n) := (pow_dvd_pow _ hj).trans ht
  have hp (j : ℕ) (hj : j ≤ n) (hg : W.Good A) := (pow_dvd_pow _ hj).trans (hf hg)
  by_cases h₅ : 5 ≤ n
  · rw [show cost n = 12 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
        (j := 4) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (j := 6)
        (by decide) (by decide) _
  by_cases h₄ : 4 ≤ n
  · rw [show cost n = 8 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
        (j := 3) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (j := 4)
        (by decide) (by decide) _
  by_cases h₃ : 3 ≤ n
  · rw [show cost n = 5 by unfold cost; split_ifs; omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
        (j := 1) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (j := 3)
        (by decide) (by decide) _
  rw [show cost n = 0 by unfold cost; split_ifs; omega,pow_zero]
  exact one_dvd _
end LinearPart
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformThird -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
structure ScalarPart (D : Mate W) where
  H : LinearPart D
  p : Poly
  eqn : H.N = Biform.axis W * Polynomial.C p
  nz : p ≠ 0
  degree : p.natDegree + 4*Link.radius W ≤ d₀ + 2*(ht P-4*d₀)
theorem LinearPart.scalar (L₀ : LinearPart D) (h : L₀.probe = 0) : Nonempty (ScalarPart D) := by
  obtain ⟨M,he,hn,hd,hs,hk⟩ := Biform.quotient (j := 0) W L₀.degree L₀.nz L₀.small h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
  rw [hc] at he hn
  refine ⟨⟨L₀,_,he,Polynomial.C_ne_zero.mp hn,?_⟩⟩
  have hh := hs 0 (Polynomial.C_ne_zero.mp hn)
  rw [zero_mul,add_zero] at hh
  exact (show ∀ d x u p : ℕ, 3*u ≤ 2*d+2*x → d+u ≤ 2*d+2*x-3*u →
    p ≤ 2*d+2*x-3*u-(d+u) → p+4*u ≤ d+2*x by intros; omega) d₀ _ _ _ L₀.room hk hh
namespace ScalarPart
variable (L₀ : ScalarPart D)
variable {f : Poly}
theorem paid_good (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hf : knot A^n ∣ f) (hj : j+3 ≤ n+k) (hm : m ≤ j+n) :
    knot A^m ∣ L₀.p*f := by
  have he := L₀.H.good_part (j := j+1) ht hg hs hj
  rw [L₀.eqn] at he
  have hx := he.drop (Or.inl ⟨hg,rfl⟩)
  have hd := hx.hit (u := Link.near A y) Polynomial.eval_C
  rw [Polynomial.eval_C] at hd
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_add]
  exact mul_dvd_mul hd hf
theorem paid_bad (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k)
    (hm : m ≤ n+k) (f : Poly) : knot A^m ∣ L₀.p*f := by
  have he := L₀.H.bad_part ht hg hs
  rw [L₀.eqn] at he
  have hx := Thick.drop (n := 0) he (Or.inr ⟨hg,rfl⟩)
  have hd := hx.hit (u := Link.near A y) Polynomial.eval_C
  rw [Polynomial.eval_C] at hd
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hm).trans hd) _
def cost (n : ℕ) :=
  (if 3 ≤ n then 3 else 0)+(if 4 ≤ n then 2 else 0)+(if 5 ≤ n then 2 else 0)
theorem cost_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, cost (q i) = 3*(univ.filter fun i => 3 ≤ q i).card +
      2*(univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 3,mul_comm 2]
theorem local_pay (ht : xVar^n ∣ A.shift P) (hf : W.Good A → knot A^n ∣ f) :
    knot A^(cost n) ∣ L₀.p*f := by
  have hs (j : ℕ) (hj : j ≤ n) := (pow_dvd_pow _ hj).trans ht
  have hp (j : ℕ) (hj : j ≤ n) (hg : W.Good A) := (pow_dvd_pow _ hj).trans (hf hg)
  by_cases h₅ : 5 ≤ n
  · rw [show cost n = 7 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
        (j := 3) (by decide) (by decide)
    · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (by decide) _
  by_cases h₄ : 4 ≤ n
  · rw [show cost n = 5 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
        (j := 2) (by decide) (by decide)
    · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (by decide) _
  by_cases h₃ : 3 ≤ n
  · rw [show cost n = 3 by unfold cost; split_ifs; omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
        (j := 0) (by decide) (by decide)
    · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (by decide) _
  rw [show cost n = 0 by unfold cost; split_ifs; omega,pow_zero]
  exact one_dvd _
end ScalarPart
end Axis
end Pressure
end Quartz72
end
end

/- QuartzBiformLimits -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def SecondBound : Prop :=
  5*cnt C₀.q 3+3*cnt C₀.q 4+4*cnt C₀.q 5+4*B.natDegree ≤
    8*d₀+5*(ht C₀.P-4*d₀)
def ThirdBound : Prop :=
  3*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
    5*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T}
theorem scaled_linear (L₀ : LinearPart D) (hs : Split C₀.P D.G) :
    Polynomial.C (Sheet.lift B^2) ∣ L₀.N := U.divide (L₀.eqn ▸ U.cubic_scaled hs L₀.J)
theorem scaled_scalar (L₀ : ScalarPart D) (hs : Split C₀.P D.G) :
    Sheet.lift B^2 ∣ L₀.p := by
  have hx := U.divide (L₀.eqn ▸ U.scaled_linear L₀.H hs)
  simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hx 0
theorem second (L₀ : LinearPart D) (hs : Split C₀.P D.G) (hp : L₀.probe ≠ 0) :
    SecondBound C₀ := by
  have hf := C₀.force_ne
  have hn := mul_ne_zero (pow_ne_zero 2 hp) hf
  have hd : Sheet.lift B^2 ∣ L₀.probe := Biform.project_vertical U.T (U.scaled_linear L₀ hs)
  have hh : Sheet.lift B^4 ∣ L₀.probe^2*Link.force C₀.U := by
    rw [show Sheet.lift B^4 = (Sheet.lift B^2)^2 from pow_mul _ 2 2]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  unfold SecondBound cnt
  rw [← LinearPart.cost_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · exact fun i => L₀.local_pay (C₀.exact_order.vanish i) fun hg =>
      Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
  · have := L₀.room
    have := U.radius
    exact (Link.deg_mul (Link.deg_pow L₀.probe_degree 2)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
theorem third (L₀ : ScalarPart D) (hs : Split C₀.P D.G) : ThirdBound C₀ := by
  have hn := mul_ne_zero L₀.nz C₀.force_ne
  have hh := dvd_mul_of_dvd_left (U.scaled_scalar L₀ hs) (Link.force C₀.U)
  unfold ThirdBound cnt
  rw [← ScalarPart.cost_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · exact fun i => L₀.local_pay (C₀.exact_order.vanish i) fun hg =>
      Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
  · have := L₀.degree
    have := U.radius
    exact (Link.deg_mul (le_refl _)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Witness
theorem limits (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Ordinary C₀ R ∨ Balanced C₀ ∨ CubicBound C₀ R ∨ SecondBound C₀ ∨ ThirdBound C₀ := by
  obtain ⟨U⟩ := C₀.witness hs
  obtain ⟨D,hd⟩ := U.splitMate
  by_cases h₀ : Biform.project U.T 4 D.form = 0
  · obtain ⟨M,hm,hn,ha,hb,hc⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small h₀
    let J : Cubic D := ⟨M,hm,hn,ha,hb.extend (by omega)⟩
    right
    by_cases ht : J.test = 0
    · right
      by_cases hh : J.middle = 0
      · right
        obtain ⟨L₀⟩ := J.linear U.inert ht hh
        by_cases he : L₀.probe = 0
        · obtain ⟨L₁⟩ := L₀.scalar he
          exact Or.inr (U.third L₁ hd)
        exact Or.inl (U.second L₀ hd he)
      exact Or.inl (U.row J R hd hh)
    exact Or.inl (U.balanced J ht)
  exact Or.inl (U.ordinary D R h₀)
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzScalarDense -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def richSet (J : Companion C₀.P) :=
  (C₀.Ω ∩ C₀.Φ) \ (C₀.Exc J ∪ univ.biUnion C₀.Reject)
private theorem blocks {ι : Type} [Fintype ι] (D : ι → Finset K) (j : ι) {y : K}
    (hy : y ∈ D j) (S : Finset K) (hd : y ∉ S ∪ univ.biUnion D) : False :=
  hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem rich (J : Companion C₀.P) : 2*E < (C₀.richSet J).card := by
  have hi : (C₀.Exc J ∪ univ.biUnion C₀.Reject).card + 2*E < (C₀.Ω ∩ C₀.Φ).card := by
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
  unfold richSet
  have hr := Finset.le_card_sdiff (C₀.Exc J ∪ univ.biUnion C₀.Reject) (C₀.Ω ∩ C₀.Φ)
  omega
theorem realize {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (hv : y ∈ C₀.richSet J) :
    ∃ U : Witness C₀, U.y = y ∧ U.J = J := by
  obtain ⟨hy,hr⟩ := mem_sdiff.mp hv
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  refine ⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩,rfl,rfl⟩
  · exact fun hf => hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
  · intro i hi h₀
    have hh : y ∈ C₀.Reject i := mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
    exact blocks C₀.Reject i hh (C₀.Exc J) hr
variable {C₀} (U : Witness C₀)
theorem Witness.exactMate : ∃ D : Mate U.T, D.G = U.J.Q := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,rfl⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
theorem Witness.regime (R : Cards C₀.P (frame r B V F w) C₀.q)
    (ho : ¬ Ordinary C₀ R) (hb : ¬ Balanced C₀) (hc : ¬ CubicBound C₀ R) (hk : ¬ SecondBound C₀) :
    ∃ (D : Mate U.T), D.G = U.J.Q ∧ Nonempty (ScalarPart D) := by
  obtain ⟨D,hd⟩ := U.exactMate
  have hs : Split C₀.P D.G := hd.symm ▸ U.split
  have he : Biform.project U.T 4 D.form = 0 := Classical.byContradiction (fun h => ho (U.ordinary D R h))
  obtain ⟨M,hm,hn,ha,hb',hc'⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small he
  let J : Cubic D := ⟨M,hm,hn,ha,hb'.extend (by omega)⟩
  have ht : J.test = 0 := Classical.byContradiction (fun h => hb (U.balanced J h))
  have hj : J.middle = 0 := Classical.byContradiction (fun h => hc (U.row J R hs h))
  obtain ⟨L₀⟩ := J.linear U.inert ht hj
  have hf : L₀.probe = 0 := Classical.byContradiction (fun h => hk (U.second L₀ hs h))
  exact ⟨D,hd,L₀.scalar hf⟩
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzScalarDet -/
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
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace ScalarPart
variable (L₀ : ScalarPart D)
include L₀ in
theorem determinant (ht : xVar^4 ∣ A.shift P) (hh : Flank.Ready (A.move P))
    (hl : (Flank.line (A.move P)).eval (label y) ≠ 0) (u f : Poly) :
    knot A^5 ∣ sample u (label y) (tip P)*sample f (label y) D.G -
      sample u (label y) (tip D.G)*sample f (label y) P := by
  have hg : ¬ W.Good A := by
    intro he
    have ho := Flank.overlap W D.jet D.slope_cap ht hh (u := Polynomial.C (A.c (label y))) he
    rw [Polynomial.eval_C,sub_self,mul_zero,add_zero] at ho
    exact hl ho
  have h₅ : knot A^5 ∣ L₀.p := by
    simpa only [mul_one] using L₀.paid_bad ht hg (D.shares₄ ht) (by decide : 5 ≤ 4+1) 1
  have h₆ : knot A^5 ∣ D.form.eval f := by
    rw [L₀.H.J.eqn,L₀.H.eqn,L₀.eqn,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_mul,Polynomial.eval_C]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₅ _) _) _
  rw [D.form_eval] at h₆
  rw [W.line D.jet D.slope_cap,tip_affine D.width D.bound,← D.low,← D.lead]
  convert dvd_mul_of_dvd_left h₆ (W.adjust u) using 1
  unfold Root.adjust
  ring
theorem tip_formula (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (u : Poly) (z : L) :
    sample u z (tip P) = sample (u+1) z (slope P) + sample (u-1) z (slope P) -
      2*sample u z (slope P) := by
  have ht := Root.cubic ((slope_deg P).trans (by omega)) (slope_low hv)
  apply mul_left_cancel₀ Root.six_ne
  rw [tip_affine hu hv]
  unfold crown tip mixed
  unfold slope at *
  linear_combination -ht (u+1) z - ht (u-1) z + 2*(ht u z)
theorem tip_simple (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : Flank.Ready (A.move P)) (z : L) (hl : (Flank.line (A.move P)).eval z ≠ 0) :
    ¬knot A^2 ∣ sample (Polynomial.C (A.c z)) z (tip P) := by
  have hh : (sample (Polynomial.C (A.c z)) z (tip P)).derivative.eval A.α =
      2*(Flank.line (A.move P)).eval z := by
    rw [tip_formula hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
      Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
      Flank.slope_derivative h,Flank.slope_derivative h,Flank.slope_derivative h,
      Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
    ring
  rintro ⟨g,hg⟩
  have hx : 2*(Flank.line (A.move P)).eval z = 0 := by
    rw [← hh,hg,pow_two]
    simp [Polynomial.derivative_mul,knot]
  exact mul_ne_zero Rigid.double_nz hl hx
end ScalarPart
end Axis
end Pressure
end Quartz72
end
end

/- QuartzScalarSpread -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
open Link (knot)
structure Exceptional : Prop where
  first : ¬ Ordinary C₀ R
  second : ¬ Balanced C₀
  third : ¬ CubicBound C₀ R
  fourth : ¬ SecondBound C₀
theorem spread_tip {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (i : I) (ht : xVar^4 ∣ (frame r B V F w i).shift C₀.P)
    (hl : Flank.line ((frame r B V F w i).move C₀.P) ≠ 0) (u f : Poly) (z : L) :
    knot (frame r B V F w i)^5 ∣ sample u z (tip C₀.P)*sample f z J.Q -
      sample u z (tip J.Q)*sample f z C₀.P := by
  let A₀ := frame r B V F w i
  let H := expand u (tip C₀.P)*expand f J.Q - expand u (tip J.Q)*expand f C₀.P
  have hs : degreeOf 3 C₀.P ≤ E := (Nat.le_add_right ..).trans C₀.seed
  have hs' := J.seed.le.trans hs
  have hd : H.natDegree ≤ 2*E := by
    rw [two_mul]
    exact (Polynomial.natDegree_sub_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((expand_degree ..).trans ((gate_tip.degree _).trans hs)) ((expand_degree ..).trans hs')))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((expand_degree ..).trans ((gate_tip.degree _).trans hs')) ((expand_degree ..).trans hs))))
  have hh : Polynomial.C (knot A₀^5) ∣ H := by
    apply Biform.spread_dvd (C₀.richSet J) (hd.trans_lt (C₀.rich J))
    intro y hy
    obtain ⟨U,rfl,rfl⟩ := C₀.realize hJ hy
    obtain ⟨D,hD,⟨L₀⟩⟩ := U.regime R he.first he.second he.third he.fourth
    have hv := L₀.determinant ht (Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht) (U.regular i hl) u f
    rw [hD] at hv
    simp only [H,Polynomial.eval_sub,Polynomial.eval_mul,expand_eval]
    exact hv
  have hv := map_dvd (Polynomial.evalRingHom (Polynomial.C z)) hh
  simp only [H,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_mul,expand_eval] at hv
  exact hv
theorem sweep {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (i : I) (ht : xVar^4 ∣ (frame r B V F w i).shift C₀.P)
    {z : L} {f : Poly} (hp : sample f z C₀.P = 0)
    (hl : (Flank.line ((frame r B V F w i).move C₀.P)).eval z ≠ 0) :
    knot (frame r B V F w i)^4 ∣ sample f z J.Q := by
  have hh := Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht
  have hs := ScalarPart.tip_simple C₀.jet.le C₀.slope_deg.le hh z hl
  refine Biform.strip (n := 1) (Polynomial.prime_X_sub_C _) hs ?_
  have hx := C₀.spread_tip R hJ he i ht (fun h => hl (by rw [h,Polynomial.eval_zero]))
    (Polynomial.C ((frame r B V F w i).c z)) f z
  rw [hp,mul_zero,sub_zero] at hx
  exact hx
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzSlopeRead -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
abbrev Poly := Polynomial L
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
def tap (P : Panel) (c : L) : Poly :=
  ∑ d ∈ P.support, Polynomial.monomial (d 3)
    (if d 2 = 1 then P.coeff d * (c^d 0 * (0:L)^d 1) else 0)
theorem tap_degree (P : Panel) (c : L) : (tap P c).natDegree ≤ degreeOf 3 P :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hd =>
    (Polynomial.natDegree_monomial_le _).trans (le_degreeOf_of_mem_support _ hd)
theorem tap_value (P : Panel) (c z : L) :
    (tap P c).eval z = (insert (Polynomial.C c) 0 z P).coeff 1 := by
  conv_rhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  rw [tap,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun d hd => ?_
  rw [insert_monomial,Polynomial.eval_monomial]
  have he (t : L) : (Polynomial.C t * (Polynomial.X : Poly)^d 2).coeff 1 =
      if d 2 = 1 then t else 0 := by
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
  rw [show Polynomial.C (P.coeff d) * (Polynomial.C c^d 0 * (0:Poly)^d 1 *
      Polynomial.X^d 2 * Polynomial.C z^d 3) =
      Polynomial.C (P.coeff d * (c^d 0 * 0^d 1) * z^d 3) * Polynomial.X^d 2 by
        rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_zero Polynomial.C,map_pow]; ring,he]
  split <;> simp
def grad (P : Panel) := tap P 1 - tap P 0
def bias (P : Panel) := tap P 0
theorem grad_degree (P : Panel) : (grad P).natDegree ≤ degreeOf 3 P :=
  (Polynomial.natDegree_sub_le ..).trans (max_le (tap_degree ..) (tap_degree ..))
theorem bias_degree (P : Panel) : (bias P).natDegree ≤ degreeOf 3 P := tap_degree ..
theorem move_to (e : D.α = A.α) (u v : Poly) (z : L) (P : Panel) :
    insert u v z (D.move P) =
    insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move P) := by
  have h : (insert u v z).comp D.move.toRingHom =
      (insert (u + Polynomial.C (D.c z - A.c z)) v z).comp A.move.toRingHom := by
    apply ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        Frame.move_C,insert_C]
    · intro i
      fin_cases i
      · change insert u v z (D.move uVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move uVar)
        rw [Frame.move_u,Frame.move_u,map_add,map_add,insert_U,insert_U,
          Frame.insert_center,Frame.insert_center,map_sub]
        ring
      · change insert u v z (D.move vVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move vVar)
        rw [Frame.move_v,Frame.move_v,insert_V,insert_V]
      · change insert u v z (D.move xVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move xVar)
        rw [Frame.move_x,Frame.move_x,map_add,map_add,insert_X,insert_X,insert_C,insert_C,e]
      · change insert u v z (D.move zVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move zVar)
        rw [Frame.move_z,Frame.move_z,insert_Z,insert_Z]
  exact DFunLike.congr_fun h P
theorem shifted (D : Frame) (u v : Poly) (z : L) (P : Panel) :
    insert u v z (D.shift P) =
      insert (Polynomial.X*u) (u+Polynomial.X*v) z (D.move P) := by
  rw [D.shift_scale]
  have h : (insert u v z).comp scale.toRingHom = insert (Polynomial.X*u) (u+Polynomial.X*v) z := by
    apply ringHom_ext
    · intro c
      simp [insert_C]
    · intro i
      fin_cases i <;> simp [insert,uVar,xVar,vVar,zVar]
  exact DFunLike.congr_fun h _
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeAffine -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
theorem lower_at (e : (top P).eval z * c = (line P).eval z) (u : Poly) :
    (lower P z (Polynomial.X*u + Polynomial.C c)).coeff 1 =
      c^2 * (line P).eval z * u.eval 0 := by
  have h : lower P z (Polynomial.X*u + Polynomial.C c) =
      Polynomial.X * ((Polynomial.X*u + Polynomial.C c)^3 *
        Polynomial.C ((top P).eval z) * u) := by
    rw [lower,← e,map_mul]
    ring
  rw [h,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero,← e]
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C]
  ring
theorem first (j : Branch P A D) (u v : Poly) (z : L) :
    (insert u v z (D.shift P)).coeff 1 =
      (D.c z-A.c z)^2*(2*(line (A.move P)).eval z +
        (turn (A.move P)).eval z*(D.c z-A.c z))*u.eval 0 +
      (small (A.move P) z (Polynomial.C (D.c z-A.c z))).eval 0 := by
  rw [shifted,move_to j.same,first_coefficient j.ready,lower_at (j.root z)]
  simp only [small,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_add,add_zero]
  ring
theorem linear (j : Branch P A D) (u v : Poly) (z : L) :
    (insert u v z (D.shift P)).coeff 1 =
      (grad (D.shift P)).eval z * u.eval 0 + (bias (D.shift P)).eval z := by
  rw [grad,bias,Polynomial.eval_sub,tap_value,tap_value,first j,first j,first j,
    Polynomial.eval_C,Polynomial.eval_C]
  ring
theorem determine (j : Branch P A D) (hs : sample f z P = 0) (hd : D.hit f z) :
    (grad (D.shift P)).eval z * (delta D f z).derivative.eval 0 +
      (bias (D.shift P)).eval z = 0 := by
  have hx : Polynomial.X ∣ delta D f z := Polynomial.X_dvd_iff.mpr (by
    rw [Polynomial.coeff_zero_eq_eval_zero,delta_zero,sub_eq_zero]; exact hd)
  obtain ⟨u,hu⟩ := hx
  have ht := Germ.moved D f z P
  rw [hs,map_zero,sample,hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    ← shifted] at ht
  have he := linear j u u.derivative z
  rw [ht,Polynomial.coeff_zero] at he
  rw [hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
  exact he.symm
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopePick -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
theorem read_zero (P : Panel) (p : Fin 4 → L) :
    eval p (zeroX P) = (insert (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3) P).eval 0 := by
  let right := (Polynomial.evalRingHom 0).comp (insert (Polynomial.C (p 0))
    (Polynomial.C (p 1)) (p 3))
  have he : (eval p).comp zeroX.toRingHom = right := by
    apply ringHom_ext
    · intro a
      simp [right,insert_C,zeroX]
    · intro i
      fin_cases i <;> simp [right,insert,zeroX,uVar,vVar,xVar,zVar]
  exact DFunLike.congr_fun he P
theorem visible (j : Branch P A D) (hn : ¬xVar^2 ∣ D.shift P) :
    grad (D.shift P) ≠ 0 ∨ bias (D.shift P) ≠ 0 := by
  by_contra! he
  obtain ⟨Q,hQ⟩ := j.lower
  rw [pow_one] at hQ
  have hz : zeroX Q = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [read_zero,map_zero]
    have h := linear j (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3)
    rw [he.1,he.2,Polynomial.eval_zero,zero_mul,add_zero,hQ,map_mul,insert_X,
      Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  have hx := remainder Q
  rw [hz,sub_zero] at hx
  exact hn (by rw [hQ,pow_two]; exact mul_dvd_mul_left _ hx)
def key (P : Panel) : Poly := if grad P = 0 then bias P else grad P
theorem key_ne (j : Branch P A D) (hn : ¬xVar^2 ∣ D.shift P) :
    key (D.shift P) ≠ 0 := by
  unfold key
  split
  · exact (visible j hn).resolve_left (not_not.mpr ‹_›)
  · assumption
theorem key_degree (P : Panel) : (key P).natDegree ≤ degreeOf 3 P := by
  unfold key
  split
  · exact bias_degree _
  · exact grad_degree _
theorem key_live (j : Branch P A D) (hs : sample f z P = 0) (hd : D.hit f z)
    (hk : (key (D.shift P)).eval z ≠ 0) : (grad (D.shift P)).eval z ≠ 0 := by
  intro he
  have h := determine j hs hd
  rw [he,zero_mul,zero_add] at h
  unfold key at hk
  split at hk <;> contradiction
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeChart -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
def ordinate (t : Poly) : Panel := -zp t*xVar + xVar^2*vVar + xVar^3*uVar
def tangent (t : Poly) : Panel := -zp t + MvPolynomial.C 2*xVar*vVar
def term (s t : Poly) (w : ℕ) (d : Exp) :=
  zp s^(w-d 1) * ordinate t^d 0 * tangent t^d 1 * (zp s*xVar)^d 2 * zVar^d 3
def chart (s t : Poly) (w : ℕ) : Panel →ₗ[L] Panel :=
  (MvPolynomial.basisMonomials (Fin 4) L).constr L (term s t w)
theorem mono (s t : Poly) (w : ℕ) (d : Exp) (c : L) :
    chart s t w (monomial d c) = MvPolynomial.C c * term s t w d := by
  have hh : chart s t w (monomial d 1) = term s t w d := by
    simpa only [chart,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L (term s t w) d
  have he : monomial d c = c • (monomial d 1 : Panel) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,hh,smul_eq_C_mul]
def dial (a : L) : Poly := Polynomial.C (a⁻¹) * Polynomial.X
def read (u v : Poly) (z a : L) : Panel →+* Poly :=
  eval₂Hom Polynomial.C ![u,v,dial a,Polynomial.C z]
theorem read_C (u v : Poly) (z a c : L) :
    read u v z a (MvPolynomial.C c) = Polynomial.C c := eval₂Hom_C ..
theorem read_X (u v : Poly) (z a : L) : read u v z a xVar = dial a := eval₂Hom_X' ..
theorem read_Z (u v : Poly) (z a : L) : read u v z a zVar = Polynomial.C z := eval₂Hom_X' ..
theorem read_U (u v : Poly) (z a : L) : read u v z a uVar = u := eval₂Hom_X' ..
theorem read_V (u v : Poly) (z a : L) : read u v z a vVar = v := eval₂Hom_X' ..
theorem read_zp (u v : Poly) (z a : L) (p : Poly) :
    read u v z a (zp p) = Polynomial.C (p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
      map_mul,map_pow,read_C,read_Z,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
theorem read_power (h : xVar^n ∣ P) (u v : Poly) (z a : L) :
    Polynomial.X^n ∣ read u v z a P := by
  have hh := map_dvd (read u v z a) h
  rw [map_pow,read_X,dial,mul_pow] at hh
  exact (dvd_mul_left ..).trans hh
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeWarp -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
def liftU (u v : Poly) (a b : L) : Poly :=
  -Polynomial.C b * dial a + dial a^2*v + dial a^3*u
def liftV (v : Poly) (a b : L) : Poly := -Polynomial.C b + 2*dial a*v
theorem dial_inv (ha : a ≠ 0) :
    Polynomial.C a*dial a = Polynomial.X := by
  rw [dial,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem read_chart (hw : degreeOf 1 P ≤ w) (ha : s.eval z ≠ 0) {g : Poly}
    (hv : liftV v (s.eval z) (t.eval z) = Polynomial.C (s.eval z) * g) (u : Poly) :
    read u v z (s.eval z) (chart s t w P) =
      Polynomial.C (s.eval z)^w * insert (liftU u v (s.eval z) (t.eval z)) g z P := by
  have hU : read u v z (s.eval z) (ordinate t) = liftU u v (s.eval z) (t.eval z) := by
    simp only [ordinate,liftU,map_add,map_mul,map_pow,map_neg,read_zp,read_X,read_V,read_U]
  have hV : read u v z (s.eval z) (tangent t) = Polynomial.C (s.eval z)*g := by
    rw [← hv,tangent,liftV,map_add,map_mul,map_mul,map_neg,read_zp,read_C,map_ofNat,
      read_X,read_V]
  rw [P.as_sum,map_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := degreeOf_le_iff.mp hw d hd
  rw [mono,term,map_mul,read_C,map_mul,map_mul,map_mul,map_mul,map_pow,read_zp,map_pow,hU,
    map_pow,hV,map_pow,map_mul,read_zp,read_X,dial_inv ha,map_pow,read_Z,insert_monomial,mul_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel h,pow_add]
  ring
theorem split (hf : f.eval 0 = 0) :
    ∃ p : Poly, f = Polynomial.X * (Polynomial.C (f.derivative.eval 0) + Polynomial.X*p) := by
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr
    (show f.coeff 0 = 0 by rwa [Polynomial.coeff_zero_eq_eval_zero])
  have h : f.derivative.eval 0 = g.eval 0 := by
    rw [hg,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
  obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr
    (show (g-Polynomial.C (f.derivative.eval 0)).coeff 0 = 0 by
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self])
  refine ⟨p,?_⟩
  rw [← hp,add_sub_cancel, hg]
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeTangent -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem lift (ha : a ≠ 0) (hf : f.eval 0 = 0) (he : a*f.derivative.eval 0+b = 0) :
    ∃ u v, liftU u v a b = f ∧ liftV v a b = Polynomial.C a * f.derivative := by
  obtain ⟨p,hp⟩ := split hf
  obtain ⟨q,hq⟩ : (2:Poly) ∣ p.derivative := by
    refine ⟨Polynomial.C (2:L)⁻¹ * p.derivative,?_⟩
    rw [← mul_assoc,← show Polynomial.C (2:L) = (2:Poly) from map_ofNat _ _,
      ← map_mul,mul_inv_cancel₀ Rigid.double_nz,map_one,one_mul]
  let s := Polynomial.C a
  have hx : s*dial a = Polynomial.X := dial_inv ha
  have hb : -Polynomial.C b = s * Polynomial.C (f.derivative.eval 0) := by
    rw [← map_neg,show -b = _ from (eq_neg_of_add_eq_zero_left he).symm,map_mul]
  refine ⟨-s^3*q,s^2*(p+Polynomial.X*q),?_,?_⟩
  · conv_rhs => rw [hp]
    rw [liftU,hb,← hx]
    ring
  · have hd : f.derivative = Polynomial.C (f.derivative.eval 0) +
        2*Polynomial.X*p + Polynomial.X^2*(2*q) := by
      conv_lhs => rw [hp]
      rw [Polynomial.derivative_mul,Polynomial.derivative_X,map_add,Polynomial.derivative_C,
        Polynomial.derivative_mul,Polynomial.derivative_X,hq]
      ring
    conv_rhs => rw [hd]
    rw [liftV,hb,← hx]
    change _ = s * _
    ring
theorem transfer (hw : degreeOf 1 Q ≤ w)
    (ha : s.eval z ≠ 0) (hf : f.eval 0 = 0)
    (he : s.eval z * f.derivative.eval 0 + t.eval z = 0)
    (hp : sample f z P = 0) (hv : degreeOf 1 P ≤ 1) (R : Panel)
    (ht : xVar^n ∣ chart s t w Q - chart s t 1 P * R) :
    Polynomial.X^n ∣ sample f z Q := by
  obtain ⟨u,v,hu,hv'⟩ := lift ha hf he
  have hh := read_power ht u v z (s.eval z)
  unfold sample at hp
  rw [map_sub,map_mul,read_chart hw ha hv',read_chart hv ha hv',hu,
    hp,mul_zero,zero_mul,sub_zero] at hh
  exact (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow w).dvd_mul_left.mp hh
theorem contact (j : Branch P A D) (hw : degreeOf 1 Q ≤ w)
    (hv : degreeOf 1 P ≤ 1) (hs : sample f z P = 0) (hd : D.hit f z)
    (hk : (key (D.shift P)).eval z ≠ 0)
    (R : Panel) (ht : xVar^n ∣
      chart (grad (D.shift P)) (bias (D.shift P)) w (D.move Q) -
      chart (grad (D.shift P)) (bias (D.shift P)) 1 (D.move P)*R) :
    (Polynomial.X - Polynomial.C D.α)^n ∣ sample f z Q := by
  apply Sheet.remove_taylor
  rw [← moved]
  refine transfer ((D.move_slope _).trans hw) (key_live j hs hd hk) ?_
    (determine j hs hd) ?_ ((D.move_slope _).trans hv) R ht
  · rw [delta_zero,sub_eq_zero]; exact hd
  · rw [moved,hs,map_zero]
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeDifference -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem insert_congr {d : Poly} (hu : d ∣ u-v) (f : Poly)
    (Q : Panel) (z : L) :
    d ∣ insert u f z Q - insert v f z Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [insert_C,insert_C,sub_self]; exact dvd_zero _
  | add P Q hP hQ =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul,map_mul]
    apply sub_product hP
    fin_cases i
    · change d ∣ insert u f z uVar - insert v f z uVar
      rw [insert_U,insert_U]
      exact hu
    · change d ∣ insert u f z vVar - insert v f z vVar
      rw [insert_V,insert_V,sub_self]
      exact dvd_zero _
    · change d ∣ insert u f z xVar - insert v f z xVar
      rw [insert_X,insert_X,sub_self]
      exact dvd_zero _
    · change d ∣ insert u f z zVar - insert v f z zVar
      rw [insert_Z,insert_Z,sub_self]
      exact dvd_zero _
theorem residue (h : Ready P) (hu : Polynomial.X^3 ∣ u-v)
    (hf : Polynomial.X^4 ∣ insert u f z P - insert v f z P) :
    Polynomial.X^4 ∣ (u-v)*difference P z u v := by
  obtain ⟨Q,hQ⟩ := h.form
  have hc : Polynomial.X^4 ∣ Polynomial.X^2*(insert u f z Q - insert v f z Q) := by
    rw [show (Polynomial.X:Poly)^4 = Polynomial.X^2*Polynomial.X^2 from pow_add _ 2 2]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans (insert_congr hu f Q z))
  have hx : Polynomial.X^4 ∣ Polynomial.X *
      (small P z u + ramp P z u*f - (small P z v + ramp P z v*f)) := by
    rw [pow_succ',add_sub_add_comm,← sub_mul]
    exact mul_dvd_mul_left _ (dvd_add (small_congr hu _ _) (dvd_mul_of_dvd_left (ramp_congr hu _ _) _))
  rw [hQ,hQ,add_sub_add_comm,add_sub_add_comm,← mul_sub,← mul_sub,lower_diff] at hf
  exact (dvd_add_left hx).mp ((dvd_add_left hc).mp hf)
theorem distinguished (h : Ready P) (hl : (line P).eval z ≠ 0)
    (ht : (top P).eval z*c = (line P).eval z) (hu : u.eval 0 = c) (hv : v.eval 0 = c)
    (hd : u-v = Polynomial.X^3) (f : Poly) :
    ¬ Polynomial.X^4 ∣ insert u f z P - insert v f z P := by
  intro hh
  have hr := residue h (show Polynomial.X^3 ∣ u-v by rw [hd]) hh
  rw [hd,pow_succ (Polynomial.X:Poly) 3] at hr
  have hg := (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hg
  simp only [difference,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_C,hu,hv,ht,sub_self,mul_zero,add_zero] at hg
  exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul (ht.trans_ne hl)))
    (left_ne_zero_of_mul (ht.trans_ne hl)) hg
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeSharp -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem test_order (j : Branch P A D) (hv : degreeOf 1 P ≤ 1)
    (ha : s.eval z ≠ 0) (hl : (line (A.move P)).eval z ≠ 0)
    (t : Poly) : ¬ xVar^4 ∣ chart s t 1 (D.move P) := by
  intro hd
  let a := s.eval z
  let b := t.eval z
  let shift := D.c z - A.c z
  let g : Poly := -Polynomial.C (b/a)
  let rep (u : Poly) := liftU u 0 a b + Polynomial.C shift
  have he : liftV 0 (s.eval z) (t.eval z) = Polynomial.C (s.eval z)*g := by
    unfold liftV g
    rw [mul_zero,add_zero,mul_neg,← map_mul,mul_div_cancel₀ _ ha]
  have hh (u : Poly) : Polynomial.X^4 ∣ insert (rep u) g z (A.move P) := by
    have hx := read_power hd u 0 z (s.eval z)
    rw [read_chart ((D.move_slope P).trans hv) ha he,move_to j.same] at hx
    exact (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow 1).dvd_mul_left.mp hx
  have hn (u : Poly) : (rep u).eval 0 = shift := by simp [rep,liftU,dial]
  have hm : rep (Polynomial.C a^3) - rep 0 = Polynomial.X^3 := by
    rw [← dial_inv (show a ≠ 0 from ha)]
    unfold rep liftU
    ring
  exact distinguished j.ready hl (j.root z) (hn _) (hn _) hm g (dvd_sub (hh _) (hh _))
theorem sharp (j : Branch P A D) (hv : degreeOf 1 P ≤ 1) (hs : s ≠ 0) (t : Poly) :
    ¬ xVar^4 ∣ chart s t 1 (D.move P) := by
  obtain ⟨z,hz⟩ : ∃ z, (s * line (A.move P)).eval z ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hs j.active (Polynomial.funext (fun z => by rw [hn,Polynomial.eval_zero]))
  rw [Polynomial.eval_mul] at hz
  exact test_order j hv (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) t
theorem free (j : Branch P A D) (hv : degreeOf 1 P ≤ 1)
    (hs : s ≠ 0) (t : Poly) (h : xVar^n ∣ chart s t 1 (D.move P)*Q) :
    xVar^(n-3) ∣ Q := by
  by_cases hn : n ≤ 3
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero]
    exact one_dvd _
  exact Axis.Biform.strip (n := 3) (prime_X (i := (2:Fin 4))) (sharp j hv hs t)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)])
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeShape -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def fits (E H : ℕ) (d : Exp) :=
  d 1+3*d 0 ≤ d 2 ∧ d 3+E*(2*d 1+3*d 0) ≤ H+E*d 2
def Shape (E H : ℕ) (P : Panel) := ∀ d ∈ P.support, fits E H d
namespace Shape
theorem extend (p : Shape E H P) (h : H ≤ J) : Shape E J P :=
  fun d hd => ⟨(p d hd).1,(p d hd).2.trans (Nat.add_le_add_right h _)⟩
theorem add (p : Shape E H P) (q : Shape E H Q) : Shape E H (P+Q) := by
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (p d) (q d)
theorem mul (p : Shape E H P) (q : Shape E J Q) : Shape E (H+J) (P*Q) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  obtain ⟨h₁,h₂⟩ := p a ha
  obtain ⟨h₃,h₄⟩ := q b hb
  simp only [fits,Finsupp.add_apply,Nat.mul_add] at *
  omega
theorem pow (p : Shape E H P) (n : ℕ) : Shape E (n*H) (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro d hd
    rw [support_one,mem_singleton] at hd
    simp [fits,hd]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul p
theorem sum {ι : Type} {s : Finset ι} {f : ι → Panel}
    (h : ∀ i ∈ s, Shape E H (f i)) : Shape E H (∑ i ∈ s, f i) := by
  intro d hd
  obtain ⟨i,hi,hf⟩ := mem_biUnion.mp (support_sum hd)
  exact h i hi _ hf
theorem neg (p : Shape E H P) : Shape E H (-P) := by
  intro d hd
  rw [support_neg] at hd
  exact p d hd
theorem constant (c : L) : Shape E 0 (MvPolynomial.C c) := by
  intro d hd
  have h : d = 0 := by
    rw [MvPolynomial.C_apply,support_monomial] at hd
    split at hd
    · exact (notMem_empty _ hd).elim
    exact mem_singleton.mp hd
  simp [h,fits]
theorem variableZ : Shape E 1 zVar := by
  intro d hd
  rw [zVar,support_X,mem_singleton] at hd
  simp [hd,fits]
theorem seed (h : s.natDegree ≤ H) : Shape E H (zp s) := by
  intro d hd
  have h₁ := jdeg_le.mp (zp_jdeg s).le d hd
  have h₂ := (le_degreeOf_of_mem_support 3 hd).trans ((zp_degree _).trans h)
  have h₃ : d 0 = 0 := by omega
  have h₄ : d 1 = 0 := by omega
  simp only [fits,h₃,h₄,Nat.mul_zero]
  omega
theorem later (p : Shape E E P) : Shape E 0 (P*xVar) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [xVar,support_X,mem_singleton] at hb
  obtain ⟨h₁,h₂⟩ := p a ha
  simp [fits,hb,Nat.mul_add]
  rw [Nat.mul_add] at h₂
  omega
theorem atom {i : Fin 4} {k : ℕ}
    (hh : fits E H (Finsupp.single 2 k + Finsupp.single i 1)) :
    Shape E H (xVar^k * MvPolynomial.X i) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
  rw [support_X,mem_singleton] at hb
  rwa [ha,hb]
theorem ordinary (h : t.natDegree ≤ E) : Shape E 0 (ordinate t) := by
  refine ((seed h).neg.later.add (atom ?_)).add (atom ?_) <;> simp [fits] <;> omega
theorem differential (h : t.natDegree ≤ E) : Shape E E (tangent t) := by
  rw [tangent,mul_assoc]
  apply (seed h).neg.add
  have hc : Shape E E (xVar*vVar) := by
    simpa only [pow_one] using (atom (k := 1) (H := E) (E := E) (i := 1)
      (by simp [fits]; omega))
  simpa only [zero_add] using (constant 2).mul hc
end Shape
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeCap -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
theorem term_shape (hs : s.natDegree ≤ E) (ht : t.natDegree ≤ E) (hv : d 1 ≤ w)
    (hz : d 3 ≤ H) : Shape E (H+w*E) (term s t w d) := by
  have h := (((((Shape.seed (E := E) hs).pow (w-d 1)).mul ((Shape.ordinary ht).pow (d 0))).mul
    ((Shape.differential ht).pow (d 1))).mul ((Shape.seed (E := E) hs).later.pow (d 2))).mul
      ((Shape.variableZ (E := E)).pow (d 3))
  refine h.extend ?_
  rw [Nat.sub_mul,Nat.mul_zero,Nat.mul_zero,Nat.mul_one]
  have := Nat.mul_le_mul_right E hv
  omega
theorem chart_shape (hs : s.natDegree ≤ E) (ht : t.natDegree ≤ E)
    (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P ≤ H) :
    Shape E (H+w*E) (chart s t w P) := by
  rw [P.as_sum,map_sum]
  apply Shape.sum
  intro d hd
  rw [mono]
  simpa only [zero_add] using (Shape.constant (E := E) (P.coeff d)).mul (term_shape (d := d) hs ht
    (degreeOf_le_iff.mp hv d hd) ((le_degreeOf_of_mem_support 3 hd).trans hz))
theorem seed_shift (D : Frame) (hu : jdeg P ≤ 4) (he : degreeOf 3 P + 4 ≤ E) :
    degreeOf 3 (D.shift P) ≤ E := by
  rw [D.shift_scale]
  exact (Projection.seed_scale _).trans
    ((D.move_seed _).trans ((Nat.add_le_add_left hu _).trans he))
def project (D : Frame) (P : Panel) (w : ℕ) :=
  (chart (grad (D.shift P)) (bias (D.shift P)) w).comp D.move.toLinearMap
theorem law_shape (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (D : Frame) :
    Shape E (2*E) (project D P 1 P) := by
  have hs := seed_shift D hu he
  have hz := (D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  rw [show 2*E = E+1*E by omega]
  exact chart_shape (s := grad (D.shift P)) (t := bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
    ((D.move_slope P).trans hv) hz
theorem report_shape (hu : jdeg P ≤ 4) (he : degreeOf 3 P+4 ≤ E) (D : Frame)
    (hp : Q ∈ box B w S h) :
    Shape E (S+B+w*E) (project D P w Q) := by
  have hs := seed_shift D hu he
  by_cases hn : Q = 0
  · rw [hn,map_zero]
    intro d hd
    rw [support_zero] at hd
    exact (notMem_empty d hd).elim
  obtain ⟨hu',hv',hz,_⟩ := box_caps hp hn
  exact chart_shape (s := grad (D.shift P)) (t := bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
    ((D.move_slope Q).trans hv') ((D.move_seed _).trans (Nat.add_le_add hz.le hu'))
end Slope
end Pressure
end Quartz72
end
end
end UnitRevisedSky079

section UnitRevisedSky080
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSlopeTick -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def width (E H l i : ℕ) := H + 1 + E*(l-i) - E*i
@[ext] structure Tick (E H n : ℕ) where
  j : ℕ
  l : ℕ
  i : ℕ
  z : ℕ
  hj : j < n
  hl : l < n-3*j
  hi : i ≤ l
  hz : z < width E H l i
namespace Tick
def bundle (E H n : ℕ) :
    Tick E H n ≃ ((j : Fin n) × (l : Fin (n-3*j.val)) ×
      (i : Fin (l.val+1)) × Fin (width E H l.val i.val)) where
  toFun t := ⟨⟨t.j,t.hj⟩,⟨t.l,t.hl⟩,⟨t.i,Nat.lt_succ_of_le t.hi⟩,⟨t.z,t.hz⟩⟩
  invFun t := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,t.1.isLt,t.2.1.isLt,Nat.le_of_lt_succ t.2.2.1.isLt,
    t.2.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance finite (E H n : ℕ) : Fintype (Tick E H n) :=
  Fintype.ofEquiv _ (bundle E H n).symm
def jet (t : Tick E H n) := vector t.j t.i (t.l+3*t.j) t.z
theorem injective : Function.Injective (jet (E := E) (H := H) (n := n)) := by
  intro t s he
  have h₁ : t.j = s.j := DFunLike.congr_fun he 0
  have h₂ : t.l+3*t.j = s.l+3*s.j := DFunLike.congr_fun he 2
  exact Tick.ext h₁ (by omega) (DFunLike.congr_fun he 1) (DFunLike.congr_fun he 3)
theorem width_iff {j l i z : ℕ} (hi : i ≤ l) :
    z < width E H l i ↔ z+E*(2*i+3*j) ≤ H+E*(l+3*j) := by
  unfold width
  rw [Nat.mul_sub,two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have := Nat.mul_le_mul_left E hi
  omega
theorem mem :
    d ∈ Set.range (jet : Tick E H n → Exp) ↔ fits E H d ∧ d 2 < n := by
  constructor
  · rintro ⟨t,rfl⟩
    simp only [jet,fits,vector₀,vector₁,vector₂,vector₃]
    have hh := t.hl
    exact ⟨⟨Nat.add_le_add_right t.hi _,(width_iff t.hi).mp t.hz⟩,by omega⟩
  · rintro ⟨⟨hi,hz⟩,hl⟩
    refine ⟨⟨d 0,d 2-3*d 0,d 1,d 3,by omega,by omega,by omega,?_⟩,?_⟩
    · rw [width_iff (j := d 0) (by omega), Nat.sub_add_cancel (by omega)]
      exact hz
    · ext i
      fin_cases i <;> simp [jet] <;> omega
end Tick
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeTickCount -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def size (n : ℕ) := ∑ j ∈ range n, ∑ l ∈ range (n-3*j), (l+1)
theorem sum_width {l : ℕ} (h : E*l ≤ H+1) :
    ∑ i ∈ range (l+1), width E H l i = (l+1)*(H+1) := by
  have he (i : ℕ) (hi : i ∈ range (l+1)) :
      width E H l i + E*i = H + 1 + E*(l-i) := by
    apply Nat.sub_add_cancel
    exact (Nat.mul_le_mul_left E (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (h.trans (Nat.le_add_right ..))
  have ht := sum_congr (s₁ := range (l+1)) rfl he
  have hm := sum_range_reflect (fun i => E*i) (l+1)
  simp only [Nat.add_sub_cancel] at hm
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,hm] at ht
  exact Nat.add_right_cancel ht
theorem card (h : E*n ≤ H+1) : Fintype.card (Tick E H n) = size n*(H+1) := by
  rw [Fintype.card_congr (Tick.bundle E H n)]
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [size,sum_mul,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => width E H l.val i)]
  exact sum_width ((Nat.mul_le_mul_left E (l.isLt.le.trans (Nat.sub_le ..))).trans h)
open Module
def shade (E H n : ℕ) : Submodule L Panel :=
  restrictSupport L (Set.range (Tick.jet : Tick E H n → Exp))
def shadeBasis (E H n : ℕ) : Basis (Tick E H n) L (shade E H n) :=
  (basisRestrictSupport L (Set.range (Tick.jet : Tick E H n → Exp))).reindex
    (Equiv.ofInjective _ Tick.injective).symm
instance (E H n : ℕ) : Module.Finite L (shade E H n) := .of_basis (shadeBasis E H n)
theorem shade_rank (hh : E*n ≤ H+1) : finrank L (shade E H n) = size n*(H+1) :=
  (finrank_eq_card_basis (shadeBasis E H n)).trans (card hh)
theorem mem_shade (h : P ∈ shade E H n) (hd : d ∈ P.support) : fits E H d ∧ d 2 < n := by
  rw [shade,mem_restrictSupport_iff] at h
  exact Tick.mem.mp (h hd)
theorem shade_shape (Q : shade E H n) : Shape E H Q.val :=
  fun _ hd => (mem_shade Q.property hd).1
theorem shade_zero (Q : shade E H n) (h : xVar^n ∣ Q.val) : Q = 0 := by
  apply Subtype.ext
  change Q.val = 0
  by_contra hn
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  exact (mem_shade Q.property hd).2.not_ge (divide_iff.mp h d hd)
def test (E H n : ℕ) : Panel →ₗ[L] (Tick E H n → L) :=
  LinearMap.pi (fun i => MvPolynomial.lcoeff L (Tick.jet i))
theorem test_zero (h : Shape E H P) (hz : test E H n P = 0) : xVar^n ∣ P := by
  refine divide_iff.mpr fun d hd => le_of_not_gt fun h' => ?_
  obtain ⟨i,rfl⟩ := Tick.mem.mpr ⟨h d hd,h'⟩
  exact mem_support_iff.mp hd (congrFun hz i)
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeReport -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
open Module
abbrev reserve (B w S E : ℕ) := S+B+w*E
abbrev Pad (B w S E n : ℕ) := shade E (reserve B w S E - 2*E) (n-3)
def board (P : Panel) (D : Frame) (B w S h E n : ℕ) :
    (box B w S h × Pad B w S E n) →ₗ[L] (Tick E (reserve B w S E) n → L) :=
  (test E (reserve B w S E) n).comp (LinearMap.coprod
    ((project D P w).comp (box B w S h).subtype)
    ((LinearMap.mulLeft L (project D P 1 P)).comp
      (shade E (reserve B w S E - 2*E) (n-3)).subtype))
def Active (P : Panel) (A D : Frame) (n : ℕ) :=
  n ≠ 0 → Branch P A D ∧ grad (D.shift P) ≠ 0
theorem board_zero (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    {R : Pad B w S E n} {U : box B w S h}
    (hz : board P D B w S h E n (U,R) = 0) :
    xVar^n ∣ project D P w U.val + project D P 1 P * R.val := by
  have hm : 2*E + (reserve B w S E - 2*E) = reserve B w S E := by
    unfold reserve
    rw [add_mul] at hs
    omega
  have ht := (law_shape hu hv he D).mul (shade_shape R)
  rw [hm] at ht
  exact test_zero ((report_shape hu he D U.property).add ht) hz
theorem inject (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n)
    (R : Pad B w S E n) (hz : board P D B w S h E n (0,R) = 0) : R = 0 := by
  have hd := board_zero hu hv he hs hz
  rw [Submodule.coe_zero,map_zero,zero_add] at hd
  apply shade_zero
  by_cases hn : n = 0
  · subst n; change xVar^0 ∣ R.val; rw [pow_zero]; exact one_dvd _
  obtain ⟨j,hj⟩ := ha hn
  exact free j hv hj (bias (D.shift P)) hd
abbrev Report (P : Panel) (D : Frame) (B w S h E n : ℕ) :=
  Discount.Space (board P D B w S h E n)
def cost (B w S E n : ℕ) :=
  size n*(reserve B w S E+1) - size (n-3)*(reserve B w S E - 2*E+1)
theorem rank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n) (B w h : ℕ) :
    finrank L (Report P D B w S h E n) = cost B w S E n := by
  have hh := Discount.rank _ (inject (h := h) (B := B) (w := w) hu hv he hs ha)
  have h₀ : E*n ≤ reserve B w S E+1 := by
    unfold reserve
    rw [add_mul,mul_comm n E] at hs
    omega
  have h₁ : E*(n-3) ≤ reserve B w S E-2*E+1 := by
    unfold reserve
    rw [add_mul,mul_comm n E] at hs
    rw [Nat.mul_sub]
    omega
  rw [finrank_pi L,card h₀,shade_rank h₁] at hh
  exact Nat.eq_sub_of_add_eq hh
theorem report_contact (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (n+2)*E ≤ S)
    (ha : Active P A D n) {U : box B w S h}
    (hz : Discount.outer (board P D B w S h E n) U = 0)
    (hp : sample f z P = 0) (hd : D.hit f z) (hk : (key (D.shift P)).eval z ≠ 0) :
    (Polynomial.X - Polynomial.C D.α)^n ∣ sample f z U.val := by
  by_cases hn : n = 0
  · rw [hn,pow_zero]; exact one_dvd _
  obtain ⟨R,hR⟩ := Discount.lift hz
  have ht := board_zero hu hv he hs hR
  have hw : degreeOf 1 U.val ≤ w := degreeOf_le_iff.mpr fun d hd => (mem_box.mp U.property d hd).2.1
  apply contact (ha hn).1 hw hv hp hd hk (-R.val)
  rw [mul_neg,sub_neg_eq_add]
  exact ht
end Slope
end Pressure
end Quartz72
end
end

/- QuartzSlopeGroup -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
namespace Cards
variable (R : Cards P A q)
def order (d : Plan) (i : I) :=
  if R.tags i = .once ∧ Slope.grad ((R.alt i).shift P) ≠ 0 then d.b₁ else 0
def slopeFee (d : Plan) (S E : ℕ) (t : Tag) :=
  if t = .once then Slope.cost d.B d.w S E d.b₁ else 0
abbrev Slopes (d : Plan) (S h E : ℕ) :=
  (i : I) → Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)
instance (d : Plan) (S h E : ℕ) : Module.Finite L (R.Slopes d S h E) := by
  unfold Slopes
  infer_instance
def slopeGate (d : Plan) (S h E : ℕ) :
    box d.B d.w S h →ₗ[L] R.Slopes d S h E :=
  LinearMap.pi fun i => Discount.outer (Slope.board P (R.alt i) d.B d.w S h E (R.order d i))
theorem live (d : Plan) (i : I) : Slope.Active P (A i) (R.alt i) (R.order d i) := by
  intro hn
  rw [order] at hn
  split at hn
  · rename_i h
    exact ⟨(R i).branch (Or.inl h.1),h.2⟩
  · contradiction
theorem room (hs : (d.b₁+2)*E ≤ S) (i : I) : (R.order d i+2)*E ≤ S := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) hs
  unfold order
  split <;> omega
theorem rank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (d.b₁+2)*E ≤ S) (h : ℕ) :
    finrank L (R.Slopes d S h E) ≤ ∑ i, slopeFee d S E (R.tags i) := by
  let _ : ∀ i : I, Module.Free L (Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)) :=
    fun _ => inferInstance
  unfold Slopes
  rw [finrank_pi_fintype]
  refine sum_le_sum fun i _ => ?_
  rw [Slope.rank hu hv he (R.room hs i) (R.live d i)]
  unfold order slopeFee
  split
  · rename_i h
    rw [ite_eq_left h.1]
  · simp only [Slope.cost,Slope.size,range_zero,sum_empty,zero_mul,zero_tsub,zero_le]
def inclined (d : Plan) (P' : Panel) (f : K → Polynomial L) (Γ : Finset K) :=
  ∀ y ∈ Γ, ∀ i, (R i).tag = .once → (R.alt i).hit (f y) (label y) →
    (Slope.key ((R.alt i).shift P)).eval (label y) ≠ 0 →
    (Polynomial.X-Polynomial.C (A i).α)^d.b₁ ∣ sample (f y) (label y) P'
theorem incline (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (hs : (d.b₁+2)*E ≤ S)
    (hp : Solves f Γ P) {U : box d.B d.w S h}
    (hz : R.slopeGate d S h E U = 0) : R.inclined d U.val f Γ := by
  intro y hy i ho hh hk
  have hg := Slope.key_live ((R i).branch (Or.inl ho)) (hp y hy) hh hk
  have hn : Slope.grad ((R.alt i).shift P) ≠ 0 :=
    fun e => hg (by rw [show (R i).D = R.alt i from rfl,e,Polynomial.eval_zero])
  have hx := Slope.report_contact hu hv he (R.room hs i) (R.live d i) (U := U)
    (congrFun hz i) (hp y hy) hh hk
  have hi : (R.alt i).α = (A i).α := (R i).same
  rwa [hi,order,ite_eq_left (And.intro (show R.tags i = .once from ho) hn)] at hx
end Cards
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopePlan -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
def charge (m : Bool) (t : Tag) :=
  if m = true ∧ (t.simple ∨ t.moving) then 4 else t.credit
def gain (m : Bool) (d : Plan) (t : Tag) := d.bonus t + d.k*charge m t
def need (m : Bool) (d : Plan) (t : Tag) := d.m + gain m d t - d.k*t.main
def limit (m : Bool) (d : Plan) :=
  max (max (gain m d .once) (gain m d .twice))
    (max (gain m d .mobile) (max (gain m d .forced) (gain m d .five)))
def backup (d : Plan) (t : Tag) := if t = .twice then d.b₂ else 0
def primary (m : Bool) (d : Plan) (t : I → Tag) : Scheme :=
  ⟨d.B,d.w,fun i => need m d (t i)⟩
def secondary (d : Plan) (t : I → Tag) : Scheme :=
  ⟨d.B,d.w,fun i => backup d (t i)⟩
theorem under (m : Bool) (d : Plan) {t : Tag} (h : 4 ≤ t.main) :
    gain m d t ≤ limit m d := by
  unfold limit
  cases t <;> first | contradiction | simp [Tag.main] at h | omega
  all_goals omega
variable {A : Frame} {n : ℕ} (e : Entry P A n) (u : Polynomial L) (z : L)
def mark (e : Entry P A n) :=
  Entry.fixedMark P A * if e.tag = .once then Slope.key (e.D.shift P) else 1
def loss := ¬ A.hit u z ∧ 4 ≤ n ∧ (mark e).eval z = 0
theorem held (hh : ¬loss e u z) : ¬ e.stationary u z := by
  intro hs
  apply hh
  refine ⟨hs.1,e.order_ge (Or.imp_right Or.inl hs.2.1),?_⟩
  rw [mark,Polynomial.eval_mul,hs.2.2,zero_mul]
theorem unmarked (hm : ¬ A.hit u z) (hh : ¬loss e u z)
    (hs : e.tag.simple ∨ e.tag.moving) : (line (A.move P)).eval z ≠ 0 := by
  have hn : line (A.move P) ≠ 0 :=
    hs.elim (fun g => (e.branch g).active) (fun g => (e.mobile g).line_ne)
  have hc := e.order_ge (Or.imp_right Or.inr hs)
  intro he
  apply hh
  refine ⟨hm,hc,?_⟩
  rw [mark,Entry.fixedMark,ite_eq_right hn,Polynomial.eval_mul,he,zero_mul]
theorem live (hm : ¬ A.hit u z) (hh : ¬loss e u z) (hs : e.tag = .once) :
    (Slope.key (e.D.shift P)).eval z ≠ 0 := by
  intro he
  apply hh
  refine ⟨hm,e.order_ge (Or.inl (Or.inl hs)),?_⟩
  rw [mark,ite_eq_left hs,Polynomial.eval_mul,he,mul_zero]
def loan (m : Bool) := if A.hit u z then n else if loss e u z then 0 else charge m e.tag
def value (m : Bool) (d : Plan) := if A.hit u z then need m d e.tag else
    if loss e u z ∨ e.variableMiss d.bM u z then 0 else d.bonus e.tag
theorem local_credit (m : Bool) (d : Plan) :
    (if A.hit u z then d.m else 0) + gain m d e.tag ≤
    value e u z m d + d.k*loan e u z m +
      (if loss e u z then limit m d else 0) +
      (if e.variableMiss d.bM u z then d.bM else 0) := by
  by_cases hh : A.hit u z
  · rw [ite_eq_left hh,value,ite_eq_left hh,loan,ite_eq_left hh,need,e.main]
    omega
  rw [ite_eq_right hh,value,ite_eq_right hh,loan,ite_eq_right hh,zero_add]
  by_cases hx : loss e u z
  · simp only [ite_eq_left hx]
    have hp := under m d (t := e.tag) (by rw [e.main]; exact hx.2.1)
    omega
  simp only [ite_eq_right hx,add_zero]
  by_cases hy : e.variableMiss d.bM u z
  · rw [ite_eq_left hy]
    have hb : e.tag = .mobile := hy.2.1
    rw [gain,hb,Plan.bonus]
    omega
  · rw [ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),gain]
    omega
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopeDebit -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
theorem marked {D : Frame} {n : ℕ} (e : Entry P D n)
    (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : xVar^n ∣ D.shift P) (hn : 4 ≤ n) :
    mark e ≠ 0 ∧ (mark e).natDegree ≤ 2*E := by
  have hr := Flank.ready hi hu hv ((pow_dvd_pow _ hn).trans hh)
  have hm := (D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  have hj := Entry.fixedMark_ne hr
  have hd := Entry.fixedMark_bound hm
  rw [mark,two_mul]
  split
  · rename_i ht
    have hs := e.sharp
    rw [ht,Tag.second] at hs
    exact ⟨mul_ne_zero hj (Slope.key_ne (e.branch (Or.inl ht)) hs),
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ((Slope.key_degree _).trans
        (Slope.seed_shift e.D hu he)))⟩
  rw [mul_one]
  exact ⟨hj,hd.trans (Nat.le_add_right ..)⟩
def faults (f : Polynomial L) (z : L) := (univ.filter fun i => loss (R i) f z).card
theorem debit (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q) (f : K → Polynomial L)
    (Γ : Finset K) (μ : ℕ) :
    (μ+1)*(Γ.filter fun y => μ < faults R (f y) (label y)).card ≤ 2*cnt q 4 * E := by
  have hc : Cards.count R.tags (fun t => 4 ≤ t.main) = cnt q 4 := by
    simp only [Cards.count,Cards.tags,Entry.main,cnt]
  rw [← hc,mul_comm 2,mul_assoc]
  refine R.debit (fun y i => loss (R i) (f y) (label y)) ?_
  intro i
  simp only [Cards.tags,Entry.main]
  split
  · rename_i hn
    obtain ⟨hm,hd⟩ := marked (R i) hi hu hv he (hh.vanish i) hn
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
      (fun _ h => (mem_filter.mp h).2.2.2)).trans hd
  · rename_i hn
    have hz : (Γ.filter fun y => loss (R i) (f y) (label y)) = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.2.1)
    rw [hz,card_empty]
def total (m : Bool) (d : Plan) := ∑ i, gain m d (R.tags i)
def Loan (m : Bool) (f : Polynomial L) (z : L) := (∑ i, loan (R i) f z m) ≤ ht P
theorem credit {f : Polynomial L} {z : L} (ha : target ≤ score A f z)
    (hl : Loan R m f z) (hs : faults R f z ≤ μ) (hm : R.movingLoss d f z ≤ ν) :
    d.m*target + total R m d ≤ (∑ i, value (R i) f z m d) +
      d.k*ht P + limit m d*μ + d.bM*ν := by
  have ht := sum_le_sum (s := univ) fun i _ => local_credit (R i) f z m d
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at ht
  have hc := Nat.mul_le_mul_left d.m ha
  have hd := Nat.mul_le_mul_left d.k hl
  have hf := Nat.mul_le_mul_left (limit m d) hs
  have hg := Nat.mul_le_mul_left d.bM hm
  unfold score at hc
  unfold faults at hf
  unfold Cards.movingLoss Cards.drift at hg
  unfold total Cards.tags
  rw [Nat.mul_comm d.m (Finset.card _)] at hc
  rw [Nat.mul_comm (limit m d) (Finset.card _)] at hf
  rw [Nat.mul_comm d.bM (Finset.card _)] at hg
  exact (Nat.add_le_add_right hc _).trans (ht.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _) hf) hg))
theorem basic {u : Polynomial L} {z : L} (hh : Exact A P q) (hp : sample u z P = 0)
    (hl : Projection.Loan A P u z) : Loan R false u z := by
  apply hl
  intro i
  dsimp only [loan]
  split
  · exact ⟨A i,rfl,by assumption,hh.vanish i⟩
  split
  · exact Projection.Allowed.zero _ _ _ _
  · have he : charge false (R i).tag = (R i).tag.credit := by simp [charge]
    rw [he]
    exact (R i).alt_credit hp (by assumption) (held _ _ _ (by assumption))
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopeAdvance -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
open Deck.Adjust
theorem extra_loan {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (hy : y ∈ C₀.Γ) (hn : sample (raw C₀.f y) (label y) J.Q ≠ 0) :
    Adjust.Loan R true (raw C₀.f y) (label y) := by
  have hp := C₀.solves _ hy
  refine (degree_floor C₀.grid.injective (C₀.grid.degree y hy) hn _ ?_).trans J.height
  intro i
  dsimp only [loan]
  have hx := C₀.exact_order.vanish i
  split
  · exact (frame r B V F w i).contact_at (by assumption) (J.contact _ _ hx)
  · rename_i hf
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hh
      by_cases hb : (R i).tag.simple ∨ (R i).tag.moving
      · rw [charge,ite_eq_left (And.intro rfl hb)]
        have h₄ := (R i).order_ge (Or.imp_right Or.inr hb)
        exact C₀.sweep R hJ he i ((pow_dvd_pow _ h₄).trans hx) hp (unmarked _ _ _ hf hh hb)
      have hc : charge true (R i).tag = 0 := by
        rw [charge,ite_eq_right (by simp [hb])]
        cases hi : (R i).tag <;> simp [hi,Tag.simple,Tag.moving,Tag.credit] at hb ⊢
      rw [hc,pow_zero]
      exact one_dvd _
theorem favorable (hs : 1000000000 ≤ degreeOf 3 C₀.P)
    {m : Bool} (he : m = true → Exceptional C₀ R) :
    ∃ Δ ⊆ C₀.Γ, C₀.Γ.card ≤ Δ.card + 109*E ∧
      ∀ z ∈ Δ, Adjust.Loan R m (raw C₀.f z) (label z) := by
  obtain ⟨U⟩ := C₀.witness hs
  let Δ := C₀.Γ.filter (fun y => ¬sample (raw C₀.f y) (label y) U.J.Q = 0)
  have hΔ : Δ ⊆ C₀.Γ := filter_subset ..
  refine ⟨Δ,hΔ,?_,?_⟩
  · have hc : (C₀.Exc U.J).card + Δ.card = C₀.Γ.card := card_filter_add_card_filter_not _
    have := C₀.exc_budget U.J
    omega
  · intro z hz
    have hn := (mem_filter.mp hz).2
    cases m
    · exact basic R C₀.exact_order (C₀.solves _ (hΔ hz)) (U.J.loan C₀.grid (hΔ hz) hn)
    · exact C₀.extra_loan R U.split (he rfl) (hΔ hz) hn
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzSlopeContact -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
theorem contact (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) {y : K} (hy : y ∈ Γ) (hp : sample (f y) (label y) P = 0)
    (ht : trained₄ A q (primary m d R.tags) P Q)
    (ht' : trained₄ R.alt R.second (secondary d R.tags) P Q)
    (hm : Pulse.trained P Q A f Γ (R.mobile d)) (hl : R.inclined d Q f Γ) (i : I) :
    (Polynomial.X-Polynomial.C (A i).α)^(value (R i) (f y) (label y) m d) ∣ sample (f y) (label y) Q := by
  let e := R i
  rw [value]
  split
  · exact Cards.trained_at ht hp i (by assumption)
  · rename_i hmiss
    split
    · rw [pow_zero]; exact one_dvd _
    · rename_i hn
      obtain ⟨hk,hy'⟩ := not_or.mp hn
      have hx := held _ _ _ hk
      by_cases hs : e.tag.simple
      · have hh := e.at_branch hp hs hmiss hx
        rcases hs with h₁|h₂
        · rw [show (R i).tag = .once from h₁,Plan.bonus]
          exact hl y hy i h₁ hh (live _ _ _ hmiss hk h₁)
        · have hd := Cards.trained_at ht' hp i hh
          have ha : (R.alt i).α = (A i).α := e.same
          have hb : (secondary d R.tags).need i = d.bonus (R i).tag := by
            simp only [secondary,backup,Cards.tags,show (R i).tag = .twice from h₂,
              ite_true,Plan.bonus]
          rwa [ha,hb] at hd
      by_cases hm' : e.tag.moving
      · have hz : (Pulse.Site.mark ((A i).move P) (R.mobile d i)).eval (label y) ≠ 0 := by
          have hd : R.mobile d i = d.bM := ite_eq_left hm'
          rw [hd]
          exact fun hh => hy' ⟨hmiss,hm',hh⟩
        have hh := hm y hy i hmiss hz
        have hb : R.mobile d i = d.bonus (R i).tag := by
          unfold Cards.mobile Cards.tags Plan.pulse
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
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopeTrain -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {f : K → Polynomial L} {Γ : Finset K}
variable {m : Bool}
namespace Adjust
namespace Ledger
variable {Samples₀ Rows₀ k Space₀ : Type*} [Field k] [AddCommGroup Space₀] [Module k Space₀]

/-- Charge each incidence once, by summing over the supporting indices. -/
theorem tally [Fintype Rows₀] (Γ : Finset Samples₀) (U : Samples₀ → Rows₀ → Prop) (s : Rows₀ → Prop)
    [∀ z, DecidablePred (U z)] [∀ j, DecidablePred fun z => U z j] [DecidablePred s]
    {E : ℕ} (hb : ∀ j, (Γ.filter fun z => U z j).card ≤ if s j then E else 0) :
    (∑ z ∈ Γ, (univ.filter (U z)).card) ≤ (univ.filter s).card * E := by
  calc
    _ = ∑ j, (Γ.filter fun z => U z j).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ j, if s j then E else 0 := sum_le_sum fun j _ => hb j
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul]

/-- The slots at each sample record coefficients in decreasing degree order. -/
abbrev Slots (Γ : Finset Samples₀) (δ : Samples₀ → ℕ) := Σ z : Γ, Fin (δ z)

def gate (Γ : Finset Samples₀) (δ : Samples₀ → ℕ) (h : ℕ) (F : Samples₀ → Space₀ →ₗ[k] Polynomial k) :
    Space₀ →ₗ[k] (Slots Γ δ → k) :=
  LinearMap.pi fun t => (Polynomial.lcoeff k (h - 1 - t.2.val)).comp (F t.1)

theorem rank (k : Type*) [Field k] (Γ : Finset Samples₀) (δ : Samples₀ → ℕ) :
    finrank k (Slots Γ δ → k) = ∑ z ∈ Γ, δ z := by
  simp only [Module.finrank_pi, Slots, Fintype.card_sigma, Fintype.card_fin,
    Finset.univ_eq_attach, Finset.sum_attach]

theorem degree {Γ : Finset Samples₀} {δ : Samples₀ → ℕ} {h : ℕ} {F : Samples₀ → Space₀ →ₗ[k] Polynomial k}
    {Q : Space₀} {z : Samples₀} (hg : gate Γ δ h F Q = 0) (hz : z ∈ Γ)
    (hn : F z Q ≠ 0) (hh : (F z Q).natDegree < h) :
    (F z Q).natDegree + δ z < h := by
  by_contra! bad
  let n := (F z Q).natDegree
  have hx : h - 1 - n < δ z := by unfold n; omega
  have hc := congrFun hg (⟨⟨z, hz⟩, ⟨h - 1 - n, hx⟩⟩ : Slots Γ δ)
  change (F z Q).coeff (h - 1 - (h - 1 - n)) = 0 at hc
  rw [show h - 1 - (h - 1 - n) = (F z Q).natDegree by unfold n; omega,
    Polynomial.coeff_natDegree] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr hn hc

set_option backward.isDefEq.respectTransparency true in
/-- Count forced zeros before applying the above per-sample saving. -/
theorem floor [Fintype Rows₀] {D F : Polynomial k} {u : ℕ} {α : Rows₀ → k}
    (ha : Function.Injective α) (hn : F ≠ 0) (hd : D^u ∣ F)
    (hs : ∀ j, D.eval (α j) ≠ 0) (m : Rows₀ → ℕ)
    (hm : ∀ j, (Polynomial.X - Polynomial.C (α j))^(m j) ∣ F) :
    (∑ j, m j) + u*D.natDegree ≤ F.natDegree := by
  let b (j : Rows₀) := (Polynomial.X - Polynomial.C (α j))^m j
  have hg : (∏ j, b j) ∣ F :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hp : IsCoprime (∏ j, b j) (D^u) := by
    refine IsCoprime.prod_left fun i _ => ?_
    exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun h => hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
  have hh := Polynomial.natDegree_le_of_dvd (hp.mul_dvd hg hd) hn
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hh
  simpa only [b, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] using hh

end Ledger

def excess (R : Cards P A q) (m : Bool) (d : Plan) (f : K → Polynomial L) (z : K) :=
  limit m d * faults R (f z) (label z) + d.bM * R.movingLoss d (f z) (label z)

theorem fault_sum (R : Cards P A q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (f : K → Polynomial L) (Γ : Finset K) :
    (∑ z ∈ Γ, faults R (f z) (label z)) ≤ 2*cnt q 4 * E := by
  let U (z : K) (i : I) := loss (R i) (f z) (label z)
  have hbound (i : I) :
      (Γ.filter fun z => U z i).card ≤ if 4 ≤ q i then 2*E else 0 := by
    unfold U
    split
    · rename_i hn
      obtain ⟨hm,hd⟩ := marked (R i) hi hu hv he (hh.vanish i) hn
      exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
        (fun _ h => (mem_filter.mp h).2.2.2)).trans hd
    · rename_i hn
      have hz : (Γ.filter fun y => loss (R i) (f y) (label y)) = ∅ :=
        eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.2.1)
      rw [hz,card_empty]
  unfold faults cnt
  rw [mul_comm 2, mul_assoc]
  calc
    _ = ∑ i, (Γ.filter fun z => U z i).card := by
      unfold U
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ i, if 4 ≤ q i then 2*E else 0 := sum_le_sum fun i _ => hbound i
    _ = _ := by rw [← sum_filter, sum_const, smul_eq_mul]

theorem moving_sum (R : Cards P A q) (hu : jdeg P ≤ 4) (he : degreeOf 3 P + 4 ≤ E)
    (hd : d.bM ≤ 128) (f : K → Polynomial L) (Γ : Finset K) :
    (∑ z ∈ Γ, R.movingLoss d (f z) (label z)) ≤
      Cards.count R.tags Tag.moving * ((d.bM+4)*E) := by
  refine Ledger.tally Γ (fun z => R.drift d (f z) (label z))
    (fun i => Tag.moving (R.tags i)) (E := (d.bM+4)*E) ?_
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

theorem excess_rank (R : Cards P A q) (m : Bool) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E) (hh : Exact A P q)
    (hd : d.bM ≤ 128) (f : K → Polynomial L) (Γ : Finset K) :
    finrank L (Ledger.Slots Γ (excess R m d f) → L) ≤
      E * (2 * cnt q 4 * limit m d + Cards.count R.tags Tag.moving * d.bM * (d.bM+4)) := by
  rw [Ledger.rank]
  simp only [excess, sum_add_distrib, ← mul_sum]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (fault_sum R hi hu hv he hh f Γ))
    (Nat.mul_le_mul_left _ (moving_sum R hu he hd f Γ))).trans ?_
  exact le_of_eq (by ring)

set_option backward.isDefEq.respectTransparency true in
def sampleMap (U : Submodule L Panel) (f : K → Polynomial L) (z : K) :
    U →ₗ[L] Polynomial L where
  toFun Q := sample (f z) (label z) Q.val
  map_add' Q T := by
    change sample (f z) (label z) (Q.val + T.val) = _
    rw [map_add]
  map_smul' c Q := by
    change sample (f z) (label z) (c • Q.val) = c • sample (f z) (label z) Q.val
    rw [MvPolynomial.smul_eq_C_mul, map_mul, sample, insert_C, Polynomial.smul_eq_C_mul]

def fit (R : Cards P A q) (m : Bool) (d : Plan) (S h a u E : ℕ) :=
  Discount.combined P (primary m d R.tags) (fun i => backup d (R.tags i)) q R.second S h a u
    ((Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i)) +
      E * (2 * cnt q 4 * limit m d + Cards.count R.tags Tag.moving * d.bM * (d.bM+4)))
theorem train {a : ℕ} {f : K → Polynomial L} (R : Cards P A q)
    {J : Switch} (hJ : Layout J a)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q) (hz : Solves f Γ P) (he : degreeOf 3 P + 4 ≤ E)
    (hs : (d.b₁+2)*E ≤ S) (hd : d.bM ≤ 128)
    (hb : Bounds (primary m d R.tags) P u S h) (hc : fit R m d S h a u E) :
    ∃ Q ∈ box d.B d.w S h, ¬P ∣ Q ∧ trained₄ A q (primary m d R.tags) P Q ∧
      trained₄ R.alt R.second (secondary d R.tags) P Q ∧ residue J P Q d.B u ∧
      Pulse.trained P Q A f Γ (R.mobile d) ∧ R.inclined d Q f Γ ∧
      ∀ z ∈ Γ, (f z).natDegree ≤ d₀ → sample (f z) (label z) Q ≠ 0 →
        (sample (f z) (label z) Q).natDegree + excess R m d f z < h := by
  have H := R.sites d hi hu.le hv he hh hz
  have hh' : finrank L ((Pulse.Reports H d.B d.w S × R.Slopes d S h E) ×
      (Ledger.Slots Γ (excess R m d f) → L)) ≤
      (Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i)) +
      E * (2 * cnt q 4 * limit m d + Cards.count R.tags Tag.moving * d.bM * (d.bM+4)) := by
    rw [finrank_prod, finrank_prod]
    exact Nat.add_le_add
      (Nat.add_le_add (Pulse.rank H d.B d.w S) (R.rank hu.le hv.le he hs h))
      (excess_rank R m hi hu.le hv he hh hd f Γ)
  let F := sampleMap (box d.B d.w S h) f
  obtain ⟨Q,hn,ht,ht',hr,hq⟩ := @Discount.train
    ((Pulse.Reports H d.B d.w S × R.Slopes d S h E) × (Ledger.Slots Γ (excess R m d f) → L))
    inferInstance inferInstance P (primary m d R.tags) A R.alt q R.second J a u S h
    ((Pulse.prices (R.mobile d) d.B d.w S E + ∑ i, Cards.slopeFee d S E (R.tags i)) +
      E * (2 * cnt q 4 * limit m d + Cards.count R.tags Tag.moving * d.bM * (d.bM+4)))
    (fun i => backup d (R.tags i)) hJ hi hu hv hh R.exact hb inferInstance
    (((Pulse.gate H d.B d.w S h).prod (R.slopeGate d S h E)).prod
      (Ledger.gate Γ (excess R m d f) h F)) hh' hc
  have hpair := congrArg Prod.fst hq
  refine ⟨Q,Q.property,hn,ht,ht',hr,Pulse.gate_zero H (Q := Q) (congrArg Prod.fst hpair),
    R.incline hu.le hv.le he hs hz (U := Q) (congrArg Prod.snd hpair), ?_⟩
  intro z hz' hf hne
  have hn' : Q.val ≠ 0 := by
    intro heq
    apply hn
    rw [heq]
    exact dvd_zero _
  have htop : Pressure.ht Q.val < h := (box_caps Q.property hn').2.2.2
  have hgate : Ledger.gate Γ (excess R m d f) h F Q = 0 := congrArg Prod.snd hq
  have hstep := Ledger.degree hgate hz'
  have heval : F z Q = sample (f z) (label z) Q.val := rfl
  rw [heval] at hstep
  exact hstep hne ((sample_degree hf (label z) Q.val).trans_lt htop)
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopeReach -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
theorem zero (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hg : GridData (frame r B V F w) (raw f) Γ)
    (hΓ : Γ ⊆ t) (hy : z ∈ Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hp : Exact (frame r B V F w) P q)
    (he : sample (raw f z) (label z) P = 0) (hq : jdeg Q ≤ d.B)
    (ht : trained₄ (frame r B V F w) q (primary m d R.tags) P Q)
    (ht' : trained₄ R.alt R.second (secondary d R.tags) P Q)
    (hr : residue (bank B V F w) P Q d.B u)
    (hm : Pulse.trained P Q (frame r B V F w) (raw f) Γ (R.mobile d))
    (hi' : R.inclined d Q (raw f) Γ)
    (hl : Loan R m (raw f z) (label z))
    (hdeg : sample (raw f z) (label z) Q ≠ 0 →
      (sample (raw f z) (label z) Q).natDegree + excess R m d (raw f) z < h)
    (hx : h + d.k*Pressure.ht P ≤ d.m*target + total R m d + u*a) :
    sample (raw f z) (label z) Q = 0 := by
  by_contra hn
  have hz := hΓ hy
  have h₀ := residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
    (bank_coprime hh hz _) hu hq he
  rw [bank_value hh] at h₀
  have h₁ := Ledger.floor hg.injective hn h₀ (lift_clean (hh.safe z hz))
    _ (contact R hi hu.le hv hp hy he ht ht' hm hi')
  rw [lift_degree,hh.height z hz] at h₁
  have h₂ := credit (d := d) R (hg.hits z hy) hl le_rfl le_rfl
  have h₃ := hdeg hn
  unfold excess at h₃
  omega
theorem reach (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hp : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hb : Bounds (primary m d R.tags) P u S h)
    (hs' : (d.b₁+2)*E ≤ S)
    (hl : ∀ z ∈ Γ, Loan R m (raw f z) (label z))
    (hd : d.bM ≤ 128)
    (hx : h + d.k*ht P ≤ d.m*target + total R m d + u*a)
    (hc : fit R m d S h a u E) :
    let n := d.B+3*d.w
    let c := S+d.w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,ht,ht',hr,hm,hi',hdeg⟩ := train R (layout hh ho) hi hu hv hp hz he hs' hd hb hc
  have hn : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := box_caps hQ hn
  have he' := (cancel_seed P h₁).trans
    (Nat.add_le_add h₂.le (Nat.mul_le_mul_left _ (show degreeOf 3 P ≤ E by omega)))
  have hmin : 2 ≤ d.B+3*d.w := by have : 4 ≤ d.B := hb.regular.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hmin hb.size ?_
  intro z hy
  exact cancel_zero h₁ (hz z hy)
    (zero R hh ho hg hΓ hy hi hu hv hp (hz z hy) h₀ ht ht' hr hm hi' (hl z hy)
      (hdeg z hy (ho.degree hh (hΓ hy))) hx)
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopePrice -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
def outside (d : Plan) (t : I → Tag) (q : I → ℕ) (μ ν : ℕ) : ℕ := 0
theorem filter_reach (R : Cards P (frame r B V F w) q)
    (hh : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hg : GridData (frame r B V F w) (raw f) Γ)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hp : Exact (frame r B V F w) P q) (hz : Solves (raw f) Γ P)
    (he : degreeOf 3 P + 4 ≤ E) (hmin : 1000000000 ≤ degreeOf 3 P)
    (hb : Bounds (primary m d R.tags) P u (s*(degreeOf 3 P+4)) h)
    (hs' : d.b₁+2 ≤ s)
    (hl : ∀ z ∈ Γ, Loan R m (raw f z) (label z))
    (hx : h + d.k*ht P + limit m d*μ + d.bM*ν ≤ d.m*target + total R m d + u*a)
    (hc : fit R m d (s*(degreeOf 3 P+4)) h a u (degreeOf 3 P+4))
    (hd : d.bM ≤ 128)
    (hp' : (10000+89000*(d.B+3*d.w-1))*(s+d.w) + 10000*(outside d R.tags q μ ν+1)
      ≤ 10000*391863) : Γ.card ≤ 391863*E := by
  have hx' : h + d.k*ht P ≤ d.m*target + total R m d + u*a := by omega
  have hc' := reach R hh ho hΓ hg hi hu hv hp hz le_rfl hb (Nat.mul_le_mul_right _ hs')
    hl hd hx' hc
  have hcost := price (hmin.trans (Nat.le_add_right _ 4)) he
    (show d.B+3*d.w ≤ 448 from hb.size) hp'
  unfold usage at hcost
  rw [add_mul s d.w] at hcost
  dsimp only at hc'
  omega
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzSlopeTall -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : Frame} {n g l E : ℕ} {z : L}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {h : Input r g t B V F a w} (C₀ : Axis.Shared.Fixed h E)
open Congruence
namespace Adjust
def Valid (R : Cards C₀.P (frame r B V F w) C₀.q) (m : Bool) (d : Plan) (s H u μ ν : ℕ) : Prop :=
  let e := degreeOf 3 C₀.P+4
  (m = true → C₀.Exceptional R) ∧ d.b₁+2 ≤ s ∧
  Bounds (primary m d R.tags) C₀.P u (s*e) H ∧
  H + d.k*ht C₀.P + limit m d*μ + d.bM*ν ≤ d.m*target + total R m d + u*a ∧
  fit R m d (s*e) H a u e ∧ d.bM ≤ 128 ∧
  (10000+89000*(d.B+3*d.w-1))*(s+d.w) + 10000*(outside d R.tags C₀.q μ ν+1) ≤ 10000*391863
def Approved (h : Input r g t B V F a w) (E : ℕ) : Prop :=
  ∀ C : Axis.Shared.Fixed h E, 1000000000 ≤ degreeOf 3 C.P →
    ∀ R : Cards C.P (frame r B V F w) C.q, ∃ m d s H u μ ν, Valid C R m d s H u μ ν
theorem tall (hc : Approved h E) : Axis.Shared.Tall h E := by
  intro C hs
  obtain ⟨R⟩ := classify_all C
  obtain ⟨m,d,s,H,u,μ,ν,hc',hb',hb,hx,hf,hd,hp⟩ := hc C hs R
  obtain ⟨Δ,hΔ,hsize,hl⟩ := C.favorable R hs hc'
  have ht := filter_reach R h C.out (hΔ.trans C.sub) (C.grid.mono hΔ)
    C.irr C.jet C.slope_deg C.exact_order (fun z hz => C.solves z (hΔ hz))
    C.seed hs hb hb' hl hx hf hd hp
  have hh := C.size
  omega
end Adjust
end Deck
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.quartic_of_adjusted (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 450000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H)
    (hl : Pressure.Deck.Adjust.Approved h (p*b+(degreeOf 2 H+100))) :
    Γ.card ≤ 392000*(p*b+(degreeOf 2 H+100)) := by
  exact h.quartic_of_tall hΓ hn hx hv hw ha hb hc (Pressure.Deck.Adjust.tall hl)
end Quartz72
end
end

/- QuartzRound -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
structure Bill where
  low : ℕ
  third : ℕ
  mobile : ℕ
  once : ℕ
  twice : ℕ
  fifth : ℕ
def Bill.atTag (v : Bill) : Tag → ℕ
  | .n₃ => v.third
  | .five => v.fifth
  | .mobile | .forced => v.mobile
  | .once => v.once
  | .twice => v.twice
  | _ => v.low
structure Round where
  d : Plan
  boost : Bool
  s : ℕ
  u : ℕ
  μ : ℕ
  ν : ℕ
  drop : ℕ
  full : ℕ
  big : ℕ
  sub : ℕ
  small : ℕ
  primaryRate : ℕ
  bank : ℕ
  bill : Bill
namespace Round
variable (p : Round)
def main (t : Tag) := need p.boost p.d t
def allFee (t : Tag) := area p.d.B p.d.w (p.main t) + area p.d.B p.d.w (backup p.d t)
def shadow (t : Tag) :=
  area (p.d.B-4) (p.d.w-1) (p.main t-t.main) +
  area (p.d.B-4) (p.d.w-1) (backup p.d t-t.second)
def mobileFee (t : Tag) :=
  let v := p.d.pulse t
  v*(p.s+p.d.B)+(v*(v-1)+v*p.d.w)*(v+3)
def plus (t : Tag) := if t = .once then Slope.size p.d.b₁ else 0
def minus (t : Tag) := if t = .once then Slope.size (p.d.b₁-3) else 0
def extra (t : Tag) := p.mobileFee t + p.plus t*(p.s+p.d.w) - p.minus t*(p.s+p.d.w-2)
def Good (t : Tag) :=
  p.s*p.allFee t+p.extra t ≤ p.bill.atTag t + (p.s-1)*p.shadow t ∧
  p.allFee t+p.shadow t+p.d.pulse t+p.plus t ≤ 10000000 ∧
  p.minus t*(p.s+p.d.w-2) ≤ p.plus t*(p.s+p.d.w)
def Safe :=
  4 ≤ p.d.B ∧ p.d.B ≤ 170 ∧ 1 ≤ p.d.w ∧ p.d.w ≤ 45 ∧ p.d.B+3*p.d.w ≤ 448 ∧
  4 ≤ p.u ∧ p.u ≤ 250 ∧ p.d.bM ≤ 128 ∧ p.d.b₁+2 ≤ p.s ∧
  p.d.b₄ = gain p.boost p.d .mobile ∧
  (10000+89000*(p.d.B+3*p.d.w-1))*(p.s+p.d.w) + 10000*(p.drop+1) ≤ 10000*391863
def Match :=
  cols p.d.B p.d.w = p.full ∧ weights p.d.B p.d.w = p.big ∧
  cols (p.d.B-4) (p.d.w-1) = p.sub ∧ weights (p.d.B-4) (p.d.w-1) = p.small ∧
  p.s*p.full = p.primaryRate + (p.s-1)*p.sub ∧
  p.s*(p.d.w+1)*tri p.u = p.bank + (p.s-1)*p.d.w*tri (p.u-4) ∧
  tri p.u ≤ 32000 ∧ p.sub ≤ 10000
def Checked :=
  p.Good .n₀ ∧ p.Good .n₁ ∧ p.Good .n₂ ∧ p.Good .n₃ ∧ p.Good .mobile ∧
  p.Good .once ∧ p.Good .twice ∧ p.Good .forced ∧ p.Good .five
structure Sound : Prop where
  safe : p.Safe
  match_eq : p.Match
  checked : p.Checked
theorem good (h : p.Checked) (t : Tag) : p.Good t := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  cases t <;> assumption
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundEval -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
def pulse (d : Plan) : Tag → ℕ
  | .mobile => d.bM
  | _ => 0
theorem pulse_eq (d : Plan) (t : Tag) : d.pulse t = pulse d t := by
  cases t <;> simp [pulse,Plan.pulse,Tag.moving]
def contact (m : Bool) : Tag → ℕ
  | .mobile => if m then 4 else 0
  | .once => if m then 4 else 1
  | .twice => if m then 4 else 2
  | _ => 0
theorem charge_eq (m : Bool) (t : Tag) : charge m t = contact m t := by
  cases m <;> cases t <;> simp [contact,charge,Tag.simple,Tag.moving,Tag.credit]
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundProfile -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
structure Profile where
  a : ℕ
  b : ℕ
  m : ℕ
  n : ℕ
  j : ℕ
  x : ℕ
  M : ℕ
  R : ℕ
  low : ℕ
  third : ℕ
  once : ℕ
namespace Profile
variable (v : Profile)
def Condition := (v.a+1004 ≤ v.b ∧ 1004 ≤ v.b+v.a) ∧ v.b ≤ v.a+5516 ∧ v.b ≤ 21100 ∧
  v.m + v.low = sites ∧ v.n + v.third = v.m ∧ v.j + v.M + v.R + v.once = v.n ∧
  d₀+3*v.x ≤ v.m+2*v.n+v.j ∧ v.n+3*v.b ≤ v.x ∧
  2*v.m+v.n+3*v.j+6*v.b ≤ 3*d₀+3*v.x ∧ 3*v.m+v.n+4*v.j+8*v.b ≤ 4*d₀+5*v.x ∧
  3*d₀+2*v.x+3*v.a+v.b ≤ 2*v.m+v.n+2*v.j ∧
  8*d₀+5*v.x+6*v.a+2*v.b ≤ 2*sites+3*v.m+3*v.n+4*v.j ∧
  205060*1476+2052*v.x ≤ 1476*v.m+1452*v.n+1428*v.j ∧
  5932 ≤ v.n ∧ 32000 ≤ v.x
def ordinary := 3*v.m+2*v.n+4*v.j+6*v.b ≤ 4*d₀+5*v.x+v.M
def balanced := 2*v.m+2*v.n+2*v.j+2*v.b ≤ 3*d₀+3*v.x
def cubic := 2*v.m+v.n+3*v.j+v.R+4*v.b ≤ 3*d₀+3*v.x
def second := 5*v.m+3*v.n+4*v.j+4*v.b ≤ 8*d₀+5*v.x
def thirdBound := 3*v.m+2*v.n+2*v.j+2*v.b ≤ 5*d₀+3*v.x
def charge (p : Round) := v.low*p.bill.low + v.third*p.bill.third + v.M*p.bill.mobile +
    v.once*p.bill.once + v.R*p.bill.twice + v.j*p.bill.fifth
def penalty (p : Round) :=
  2*v.n*limit p.boost p.d + v.M*p.d.bM*(p.d.bM+4)
def credit (p : Round) :=
    v.M*gain p.boost p.d .mobile + v.once*gain p.boost p.d .once +
    v.R*gain p.boost p.d .twice + v.j*p.d.b₅
end Profile
namespace Round
variable (p : Round) (v : Profile)
def income := p.d.m*target + v.credit p + p.u*v.a
def debt := p.d.k*(4*d₀+v.x) + limit p.boost p.d*p.μ + p.d.bM*p.ν
def balance :=
    (v.charge p + v.penalty p) + p.bank*v.a + 1000000 + p.s*d₀*p.big + p.primaryRate*p.debt v ≤
    p.primaryRate*p.income v + (p.s-1)*(d₀*p.small+p.sub*(4*d₀+v.x))
def floor := d₀*p.d.B+v.x+p.debt v ≤ p.income v
def ceiling := p.income v ≤ 80000000+p.debt v
def Ready := p.balance v ∧ p.floor v ∧ p.ceiling v
def Failure := ¬p.balance v ∨ ¬p.floor v ∨ ¬p.ceiling v
theorem failure (h : ¬p.Ready v) : p.Failure v := by
  unfold Failure
  unfold Ready at h
  tauto
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundTally -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
def mobile (t : Tag) := t = Tag.mobile ∨ t = .forced
def profile (R : Cards P A q) (a b : ℕ) : Profile :=
  ⟨a,b,cnt q 3,cnt q 4,cnt q 5,ht P - 4*d₀,
   Cards.count R.tags mobile, Cards.count R.tags (· = .twice),
   Cards.count R.tags (fun t => t.main ≤ 2), Cards.count R.tags (· = .n₃),
   Cards.count R.tags (· = .once)⟩
def Profile.weight (v : Profile) (b : Bill) :=
  v.low*b.low + v.third*b.third + v.M*b.mobile + v.once*b.once + v.R*b.twice + v.j*b.fifth
theorem tag_eq (t : Tag) (b : Bill) : b.atTag t =
    (if t.main ≤ 2 then b.low else 0) +
    (if t = .n₃ then b.third else 0) +
    (if mobile t then b.mobile else 0) +
    (if t = .once then b.once else 0) +
    (if t = .twice then b.twice else 0) +
    (if 5 ≤ t.main then b.fifth else 0) := by
  cases t <;> simp [Tag.main,Bill.atTag,mobile]
theorem weight (R : Cards P A q) (a b : ℕ) (B : Bill) :
    ∑ i, B.atTag (R.tags i) = (profile R a b).weight B := by
  simp only [tag_eq,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Profile.weight,profile,
    Cards.count,Cards.tags,Entry.main,cnt]
theorem sum_tag (R : Cards P A q) (a b : ℕ) (B : Bill) (c : Tag → ℕ)
    (h : ∀ t, c t = B.atTag t) :
    ∑ i, c (R.tags i) = (profile R a b).weight B := by
  rw [← weight]
  exact sum_congr rfl fun i _ => h _
theorem sum_at (R : Cards P A q) (a b k : ℕ) (B : Bill)
    (h : ∀ t, (if k ≤ t.main then 1 else 0) = B.atTag t) :
    cnt q k = (profile R a b).weight B := by
  have hh := sum_tag R a b B _ h
  simp only [Cards.tags,Entry.main,← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  exact hh
theorem generic_all {ι : Type} [Fintype ι] {v : ℕ} (hc : Fintype.card ι = sites)
    (hs : (∑ _ : ι, 1) = v) : sites = v := by
  rwa [sum_const,smul_eq_mul,mul_one,card_univ,hc] at hs
theorem sum_all (R : Cards P A q) (a b : ℕ) :
    sites = (profile R a b).weight ⟨1,1,1,1,1,1⟩ := by
  have hh := sum_tag R a b ⟨1,1,1,1,1,1⟩ (fun _ => 1) (fun t => by cases t <;> rfl)
  exact generic_all (ι := I) (by rw [IRSProfile.card_index]) hh
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundFacts -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
variable (R : Cards P A q)
variable (b : ℕ)
theorem tally₃ : (profile R a b).m = (profile R a b).weight ⟨0,1,1,1,1,1⟩ := by
  dsimp only [profile]
  exact sum_at R a b 3 ⟨0,1,1,1,1,1⟩ (by intro t; cases t <;> decide)
theorem tally₄ : (profile R a b).n = (profile R a b).weight ⟨0,0,1,1,1,1⟩ := by
  simp only [profile]
  exact sum_at R a b 4 ⟨0,0,1,1,1,1⟩ (by intro t; cases t <;> decide)
theorem totals :
    (profile R a b).m + (profile R a b).low = sites ∧
    (profile R a b).n + (profile R a b).third = (profile R a b).m ∧
    (profile R a b).j + (profile R a b).M + (profile R a b).R + (profile R a b).once =
      (profile R a b).n := by
  have ht := sum_all R a b
  have h₁ := tally₃ (a := a) R b
  have h₂ := tally₄ (a := a) R b
  simp only [Profile.weight,mul_one,mul_zero] at ht h₁ h₂
  omega
theorem mobile_le : Cards.count R.tags Tag.moving ≤ (profile R a b).M := by
  simp only [profile,Cards.count]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hi).2⟩
theorem sum_charge (p : Round) :
    (∑ i, p.bill.atTag (R.tags i)) = (profile R a b).charge p :=
  weight R a b p.bill
theorem sum_credit {p : Round} (hs : p.Safe) :
    total R p.boost p.d = (profile R a b).credit p := by
  have he := hs.2.2.2.2.2.2.2.2.2.1
  let B₀ : Bill := ⟨0,0,gain p.boost p.d .mobile,gain p.boost p.d .once,
    gain p.boost p.d .twice,p.d.b₅⟩
  have equal (t : Tag) : gain p.boost p.d t = B₀.atTag t := by
    cases t <;> simp [B₀,gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving,Bill.atTag]
    simpa [gain,Plan.bonus,charge,Tag.credit,Tag.simple,Tag.moving] using he
  have ht := sum_tag R a b B₀ _ equal
  unfold total Profile.credit
  simpa only [B₀,Profile.weight,mul_zero,zero_add] using ht
end Adjust
end Deck
end Pressure
end Quartz72
end
end

/- QuartzRoundInputs -/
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
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
abbrev facts := profile R a B.natDegree
theorem ceiling : ht C₀.P-4*d₀ ≤ 243346 := by
  have := C₀.ordered
  have := C₀.triple_height
  have := C₀.moment_paid
  have := cnt_le C₀.q 3
  have := h.lower
  unfold d₀ sites at *
  omega
theorem condition : (C₀.facts R).Condition := by
  obtain ⟨h₁,h₂,h₃⟩ := totals (a := a) R B.natDegree
  simp only [Profile.Condition,facts,profile] at h₁ h₂ h₃ ⊢
  refine ⟨by have := h.lower; omega,by have := h.upper; omega,h.cap,h₁,h₂,h₃,?_,C₀.triple_height,C₀.moment_paid,C₀.flow_paid,
    C₀.cost.le,?_,?_,C₀.high.le,C₀.height.le⟩
  · have := C₀.ordered
    omega
  · have := C₀.joint
    have := cnt_le C₀.q 2
    omega
  · have hh := C₀.range
    rw [min_eq_left (C₀.ceiling.trans (by decide))] at hh
    omega
theorem ordinary_profile (hc : Ordinary C₀ R) : (C₀.facts R).ordinary := by
  have ht := sum_tag R a B.natDegree ⟨0,3,4,5,5,9⟩ pWeight (by intro t; cases t <;> rfl)
  unfold Ordinary at hc
  rw [ht] at hc
  have hh := C₀.condition R
  unfold Profile.Condition at hh
  change (C₀.facts R).weight _+6*(C₀.facts R).b ≤ 4*d₀+5*(C₀.facts R).x at hc
  simp only [Profile.weight] at hc
  unfold Profile.ordinary
  omega
theorem cubic_profile (hc : CubicBound C₀ R) : (C₀.facts R).cubic := by
  have ht := sum_tag R a B.natDegree ⟨0,2,3,3,4,6⟩ Cubic.row (by intro t; cases t <;> rfl)
  unfold CubicBound at hc
  rw [ht] at hc
  have hh := C₀.condition R
  unfold Profile.Condition at hh
  change (C₀.facts R).weight _+4*(C₀.facts R).b ≤ 3*d₀+3*(C₀.facts R).x at hc
  simp only [Profile.weight] at hc
  unfold Profile.cubic
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz72
end
end

/- QuartzRoundFee -/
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
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
variable (p : Round)
variable {e : ℕ} (t : Tag)
theorem width (hs : p.Safe) : 2 ≤ p.s := by
  have h := hs.2.2.2.2.2.2.2.2.1
  omega
theorem delta (hs : p.Safe) :
    (p.s-1)*E+E = p.s*E := by
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans (p.width hs))]
theorem slope (hs : p.Safe) :
    Cards.slopeFee p.d (p.s*E) E t =
    p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
    p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) := by
  have hh : Slope.reserve p.d.B p.d.w (p.s*E) E = (p.s+p.d.w)*E+p.d.B := by
    unfold Slope.reserve
    ring
  have h₂ : (p.s+p.d.w)*E+p.d.B-2*E = (p.s+p.d.w-2)*E+p.d.B := by
    have h := Nat.mul_le_mul_right E (show 2 ≤ p.s+p.d.w from
      (p.width hs).trans (Nat.le_add_right _ _))
    rw [Nat.sub_mul]
    omega
  by_cases ht : t = .once
  · simp only [Cards.slopeFee,ht,ite_true,Slope.cost,plus,minus,hh,h₂]
  · simp [Cards.slopeFee,ht,plus,minus]
theorem extra_le (hs : p.Sound) :
    Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
      Cards.slopeFee p.d (p.s*E) E t ≤
    E*p.extra t + (p.d.B+1)*(p.d.pulse t+p.plus t) := by
  have he := (p.good hs.checked t).2.2
  have hl := Nat.sub_add_cancel (he.trans (Nat.le_add_left _ (p.mobileFee t)))
  have hm : Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) =
      E*p.mobileFee t+(p.d.B+1)*p.d.pulse t := by
    unfold Pulse.Site.cost mobileFee
    ring
  rw [hm,p.slope t hs.safe]
  have hd : p.mobileFee t+p.plus t*(p.s+p.d.w) = p.extra t+p.minus t*(p.s+p.d.w-2) := hl.symm
  have hz : p.plus t*((p.s+p.d.w)*E+p.d.B+1) -
      p.minus t*((p.s+p.d.w-2)*E+p.d.B+1) ≤
      E*(p.plus t*(p.s+p.d.w)-p.minus t*(p.s+p.d.w-2)) + (p.d.B+1)*p.plus t := by
    rw [Nat.sub_le_iff_le_add]
    have hx := Nat.sub_add_cancel he
    linarith only [congrArg (E*·) hx, Nat.zero_le ((p.d.B+1)*p.minus t)]
  linarith only [hz,congrArg (E*·) hd,congrArg (E*·) (Nat.sub_add_cancel he)]
theorem per_site (hs : p.Sound) (he : e ≤ E) :
    (p.s*E+p.d.B)*p.allFee t +
        (Pulse.Site.cost p.d.B p.d.w (p.s*E) E (p.d.pulse t) +
          Cards.slopeFee p.d (p.s*E) E t) ≤
      E*p.bill.atTag t + (p.s*E-e-p.d.B)*p.shadow t + (p.d.B+1)*10000000 := by
  obtain ⟨h₁,h₂,_⟩ := p.good hs.checked t
  have hh : (p.s-1)*E ≤ p.s*E-e-p.d.B + p.d.B := by
    have := p.delta (E := E) hs.safe
    omega
  linarith only [p.extra_le (E := E) t hs,Nat.mul_le_mul_left E h₁,
    Nat.mul_le_mul_left (p.d.B+1) h₂,Nat.mul_le_mul_right (p.shadow t) hh,
    Nat.zero_le (p.allFee t),Nat.zero_le (p.shadow t)]
end Round
end Adjust
end Deck
end Pressure
end Quartz72
end
end
end UnitRevisedSky080

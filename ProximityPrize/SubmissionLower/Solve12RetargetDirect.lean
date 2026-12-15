import ProximityPrize.SubmissionLower.Solve12PackedPayment
import ProximityPrize.SubmissionLower.Solve12ExactMix

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

namespace Koala6979.Solve12.Retarget
noncomputable section

open Finset Join03
open P1 (K)
open K1_13 (Shape InBox)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore
open Proof07 (Eligible smallCost)
open Part41 (bank chart ch clip residual lowerBox supportSize)
open scoped Classical BigOperators

abbrev source : ℕ := 610669894942562097

def weight (x : Shape) : ℕ := x.b + 5*x.j

def proposed (x : Shape) (v cut : ℕ) : ℕ :=
  max 11 ((weight x*source + v*(source-cut*supportSize) -
    (81*101794^5/(10*131^3))-1)/(weight x*supportSize)+1)

def DelayTest (x : Shape) (v cut e : ℕ) : Prop :=
  e = 11 ∨ 81*101794^5 < 10*131^3 *
    (weight x*(source-(e-1)*Part28.supportSize)+v*(source-cut*Part28.supportSize))

instance (x : Shape) (v cut e : ℕ) : Decidable (DelayTest x v cut e) := by
  unfold DelayTest
  infer_instance

def Lower (x : Shape) (p u : ℕ) (v : Shape) : Prop :=
  u * ExactMix.naturalCost (chart (lowerBox x)) (ch x) (clip (lowerBox x)) ≤ smallCost p v x

instance (x : Shape) (p u : ℕ) (v : Shape) : Decidable (Lower x p u v) := by
  unfold Lower
  infer_instance

def Upper (x cut : Shape) (p u e : ℕ) (v : Shape) : Prop :=
  u * ExactMix.fastPrice x (clip (residual cut (e-10))) ≤ (e-3)*smallCost p v x

instance (x cut : Shape) (p u e : ℕ) (v : Shape) : Decidable (Upper x cut p u e v) := by
  unfold Upper
  infer_instance

theorem upper_of_box {x x' cut : Shape} {p u e : ℕ} {v : Shape}
    (ht : 0 < x.t) (hx : InBox x x') (hj : 3*x.t ≤ x.j)
    (hb : x.b = x'.b) (hi : x.j = x'.j) (h : Upper x' cut p u e v) :
    Upper x cut p u e v := by
  unfold Upper at h ⊢
  rw [← ExactMix.fastPrice_eq] at h ⊢
  have hz : smallCost p v x = smallCost p v x' := by simp only [smallCost,Proof07.debit,hb,hi]
  rw [hz]
  exact (Nat.mul_le_mul_left _ (enlarge ht hj hx hx ⟨le_rfl,le_rfl,le_rfl⟩)).trans h

variable {w : Word} {Γ : Finset K} {s : Messages} {hm : Part19.Messages6979 w Γ s}
variable {H : Head w} {f E : Jets}

theorem delay_eleven (full : H.Full) (hi : Irreducible f) (ht : 0 < (shape4 f).t)
    (havoid : ¬ f ∣ H.product) : 11 ≤ delay w f := by
  by_contra! h
  exact havoid (full f hi ht (by omega))

/-- A second coprime factor may be the early product or a delay-eleven
auxiliary. Only its weight and delay cutoff enter the numerical test. -/
theorem delay_of_test (hmass : Part28.mass = source) (hf : f ≠ 0) (hE : E ≠ 0)
    (hcop : IsRelPrime f E) (hne : f ≠ E) {d v cut e : ℕ} (hd : DelayLE w E d) (hdc : d ≤ cut)
    (hv : v ≤ weight (shape4 E)) (hmin : 11 ≤ delay w f)
    (h : DelayTest (shape4 f) v cut e) : e ≤ delay w f := by
  rcases h with rfl | h
  · exact hmin
  have hbudget := delay_budget (w:=w) ({f,E} : Finset Jets)
    (fun q => if q = f then delay w f else d)
    (by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
    (by
      intro q hq q' hq' hne
      simp only [mem_insert,mem_singleton] at hq hq'
      rcases hq with hq | hq <;> rcases hq' with hq' | hq'
      · exact (hne (hq.trans hq'.symm)).elim
      · rw [hq,hq']; exact hcop
      · rw [hq,hq']; exact hcop.symm
      · exact (hne (hq.trans hq'.symm)).elim)
    (by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq,if_pos rfl]; exact delay_spec w f
      · rw [hq,if_neg (Ne.symm hne)]; exact hd)
  unfold Part28.DelayBudget at hbudget
  rw [hmass] at hbudget
  have htest := Part28.delay_test_at (M:=source) (cut:=cut) ({E} : Finset Jets) f
    (by simpa using hne) ν (fun q => if q = f then delay w f else d) hbudget
    (by intro q hq; rw [mem_singleton.mp hq,if_neg (Ne.symm hne)]; exact hdc)
    v e (by rw [sum_singleton]; exact hv) (by exact h)
  simpa using htest

/-- A checked price can be used on the actual head even if the computation
used only a lower box for that head. -/
theorem small_of_rate (D : Proof07.Retained hm) (hi : Irreducible f)
    (hf : InBox (shape4 f) bank) {cut v : Shape} {p u : ℕ}
    (hc : InBox cut (shape4 H.product))
    (rate : D.meets f → Eligible bank (shape4 f) →
      ((shape4 f).t = 0 → Lower (shape4 f) p u v) ∧
      (0 < (shape4 f).t → ∃ e,11 ≤ e ∧ e ≤ delay w f ∧ Upper (shape4 f) cut p u e v)) :
    Small H D.T u f (smallCost p v (shape4 f)) := by
  by_cases hm : D.meets f
  · obtain ⟨P,hP,hfP⟩ := hm
    obtain ⟨hj,hb⟩ := D.indices hP hi.ne_zero hfP
    have hel : Eligible bank (shape4 f) :=
      ⟨hf,hb,hj,(Proof07.index_range f).2,(Proof07.index_range f).1⟩
    obtain ⟨hbottom,htop⟩ := rate ⟨P,hP,hfP⟩ hel
    by_cases hz : (shape4 f).t = 0
    · obtain ⟨L,_,hLt,hLb,hL⟩ := D.lower_lift hi hz (hf.1.trans_lt (by decide)) ⟨P,hP,hfP⟩
      refine Or.inr (Or.inl ⟨hz,⟨L,hLt,hLb,hL⟩,?_⟩)
      rw [ExactMix.naturalCost_eq]
      exact hbottom hz
    · have ht := Nat.pos_of_ne_zero hz
      obtain ⟨e,he,hd,hpay⟩ := htop ht
      refine Or.inr (Or.inr ⟨hi,ht,hf.2.2.trans_lt (by decide),e,he,hd,?_⟩)
      have hr : InBox (residual (shape4 H.product) (e-10)) (residual cut (e-10)) :=
        ⟨Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.1) _,
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.2.1) _,
          Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.2.2) _⟩
      unfold Upper at hpay
      rw [← ExactMix.fastPrice_eq] at hpay
      exact (Nat.mul_le_mul_left _ (enlarge ht (Proof07.index_range f).2
        ⟨le_rfl,le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl,le_rfl⟩ hr)).trans hpay
  · exact Or.inl fun P hP hfP => hm ⟨P,hP,hfP⟩

/-- The source quotient gives an individual lower bound on the delay before
any choice of retained primes. -/
theorem individual_delay (hf : f ≠ 0) {e stop : ℕ}
    (hs : ∃ t,source ≤ Part41.prefixMass (dim w) t)
    (hc : ShapeVolume.EarlyTest source (e-1) stop (shape4 f)) : e ≤ delay w f := by
  by_contra! h
  refine ShapeVolume.early_incompatible hc (Part21.dim_le w) hs ?_
  intro i hi
  have hd : ∀ W ∈ Part21.U w (e-1+i),f^i ∣ W := by
    intro W hW
    exact (pow_dvd_pow _ (by omega : i ≤ e-1+i-delay w f)).trans
      ((delay_spec w f).span _ hW)
  exact ShapeVolume.division_rank (fun W hW => mem_box4Submodule_iff.mpr (bank_box _ hW))
    (Part21.dim_le w _) hf i hd

end
end Koala6979.Solve12.Retarget

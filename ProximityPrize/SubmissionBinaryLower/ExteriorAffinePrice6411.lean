import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
import ProximityPrize.SubmissionBinaryLower.ExteriorRemainder6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open B6407GradedShear B6401ContactKerD B6402LocalMoments B6402ExceptionalSystem
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000


def exteriorUnits6411 (tag : Bool) : ℕ := if tag then 7028736 else 9928960

theorem exteriorUnits_eq6411 (tag : Bool) :
    (∑ i : Fin 256, ((selectedPlan tag).J+3*(selectedPlan tag).s+8*i.val+1)) = exteriorUnits6411 tag := by
  have total (a : ℕ) : (∑ i : Fin 256, (a+8*i.val+1)) = 256*(a+1)+8*(256*255/2) := by
    have eq (i : Fin 256) : a+8*i.val+1 = (a+1)+8*i.val := by omega
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_fin_eq_sum_range]
    have cut : (∑ i ∈ Finset.range 256, if h : i<256 then (⟨i,h⟩ : Fin 256).val else 0) =
        ∑ i ∈ Finset.range 256, i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    rw [cut,Finset.sum_range_id]
    omega
  rw [total]
  cases tag <;> decide

def exteriorSlope6411 (M : Fin 8→ℕ) (T q h : ℤ) : ℤ :=
  (T+1)*M 0-q*M 1-h*M 2

def exteriorDelta6411 (tag : Bool) (q H h : ℕ) : ℤ :=
  let p := selectedPlan tag
  let T : ℤ := q*p.seed
  512*(exteriorSlope6411 (sourceMoments tag) T q h -
       exteriorSlope6411 (cofactorMoments tag) (T-H) q h) -
  2*(exteriorUnits6411 tag:ℤ)*(T+(p.s:ℤ)*H+1)

def exteriorRaw6411 (tag : Bool) (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  rawMargin tag q H h a + exteriorDelta6411 tag q H h * r

def ExteriorLowerPass6411 (tag : Bool) (a : Profile) (r : ℤ) : Prop :=
  0 ≤ lowerRoomSource tag a + 512*r ∧ 0 ≤ lowerRoomCofactor tag a + 512*r ∧
  0 < lowerMargin tag a + (if tag then 19800 else 15950)*r

theorem exterior_encoded6411 (tag : Bool) (a : Profile) (r : ℤ) (hr : 0≤r)
    (wt : 5242874≤a.wf) (tau : 0≤a.tau) (n₀ : 0≤a.n0) (n₁ : 0≤a.n1)
    (n₃ : 0≤a.n3) (e₂ : 0≤a.e2) (e₁ : 0≤a.e1)
    (pass : ExteriorLowerPass6411 tag a r) :
    let p := selectedPlan tag
    let W := planWidth tag a.counts+512*r
    1048575*((p.J:ℤ)+p.s)+a.tau*p.s≤W ∧
    1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf ∧
    ∀ q : ℕ, q=1 ∨ q=2 → ∀ c : Fin 3, 0<exteriorRaw6411 tag q (cornerHeight q c) (cornerSpectral q c) a r := by
  rcases pass with ⟨sr,cr,pos⟩
  refine ⟨?_,?_,?_⟩
  · cases tag <;> norm_num [lowerRoomSource] at sr <;>
      norm_num [selectedPlan,plan13,plan16,planWidth,Profile.counts,Plan.base,classMiss,Fin.sum_univ_succ] <;>
      linarith only [sr]
  · cases tag <;> norm_num [lowerRoomCofactor] at cr <;>
      norm_num [selectedPlan,plan13,plan16,planWidth,Profile.counts,Plan.base,classMiss,Fin.sum_univ_succ] <;>
      linarith only [cr]
  · intro q hq c
    unfold exteriorRaw6411
    rw [corner_eq tag q hq c a]
    rcases hq with rfl|rfl <;> cases tag <;> fin_cases c <;>
      norm_num [encodedMargin,cornerRows,lowerMargin,exteriorDelta6411,exteriorSlope6411,
        sourceMoments,cofactorMoments,exteriorUnits6411,selectedPlan,plan13,plan16,cornerHeight,cornerSpectral] at pos ⊢ <;>
      linarith only [wt,tau,n₀,n₁,n₃,e₂,e₁,hr,pos]
private theorem moments_line (M : Fin 8→ℕ) (q H h W T tau a k : ℤ) :
    35*q*momentFormula M W (T-k*H) q h tau a =
      (40*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a+
      (H-5*q-h)*momentFormula M W (T-k*(40*q)) q 0 tau a+
      h*momentFormula M W (T-k*(40*q)) q (35*q) tau a := by
  unfold momentFormula
  ring

theorem exterior_positive6411 (tag : Bool) (q H h : ℕ) (hq : q=1 ∨ q=2) (hi : H≤40*q) (room : h+5*q≤H)
    (a : Profile) (r : ℤ) (positive : ∀ c : Fin 3, 0<exteriorRaw6411 tag q (cornerHeight q c) (cornerSpectral q c) a r) :
    0<exteriorRaw6411 tag q H h a r := by
  have p₀ : 0<exteriorRaw6411 tag q (5*q) 0 a r := positive 0
  have p₁ : 0<exteriorRaw6411 tag q (40*q) 0 a r := positive 1
  have p₂ : 0<exteriorRaw6411 tag q (40*q) (35*q) a r := positive 2
  have debtLine : 35*(q:ℤ)*debtFormula tag q H a.counts =
      (40*(q:ℤ)-H)*debtFormula tag q (5*q) a.counts+
      ((H:ℤ)-5*q-h)*debtFormula tag q (40*q) a.counts+
      h*debtFormula tag q (40*q) a.counts := by
    unfold debtFormula
    push_cast
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have eq : 35*(q:ℤ)*rawMargin tag q H h a =
      (40*(q:ℤ)-H)*rawMargin tag q (5*q) 0 a +
      ((H:ℤ)-5*q-h)*rawMargin tag q (40*q) 0 a +
      h*rawMargin tag q (40*q) (35*q) a := by
    unfold rawMargin
    push_cast
    have lhs := moments_line (sourceMoments tag) q H h (planWidth tag a.counts)
      (q*(selectedPlan tag).seed) a.tau 1 0
    have rhs := moments_line (cofactorMoments tag) q H h (planWidth tag a.counts-a.wf)
      (q*(selectedPlan tag).seed) a.tau 2 1
    simp only [zero_mul,sub_zero,one_mul] at lhs rhs
    linear_combination lhs-rhs-2*debtLine
  have delta : 35*(q:ℤ)*exteriorDelta6411 tag q H h =
      (40*(q:ℤ)-H)*exteriorDelta6411 tag q (5*q) 0 +
      ((H:ℤ)-5*q-h)*exteriorDelta6411 tag q (40*q) 0 +
      h*exteriorDelta6411 tag q (40*q) (35*q) := by
    unfold exteriorDelta6411 exteriorSlope6411
    push_cast
    ring
  have eq' : 35*(q:ℤ)*exteriorRaw6411 tag q H h a r =
      (40*(q:ℤ)-H)*exteriorRaw6411 tag q (5*q) 0 a r +
      ((H:ℤ)-5*q-h)*exteriorRaw6411 tag q (40*q) 0 a r +
      h*exteriorRaw6411 tag q (40*q) (35*q) a r := by
    unfold exteriorRaw6411
    linear_combination eq+r*delta
  have qp : 0<q := by omega
  have z₀ : 0≤40*(q:ℤ)-H := by omega
  have z₁ : 0≤(H:ℤ)-5*q-h := by omega
  have z₂ : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) bad
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have a := mul_pos e p₀
    have b := mul_nonneg z₁ p₁.le
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_pos e p₁
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_nonneg z₁ p₁.le
    have c := mul_pos e p₂
    omega


#print axioms exterior_positive6411
#print axioms exterior_encoded6411
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

import ProximityPrize.SubmissionLower.PluckerExtra7063
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Columns.Tight
noncomputable section
open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
namespace Clip
open Band
variable {D w g A s l cap q k : ℕ}

def cut (D w s l cap q : ℕ) := max (w+l+cap) (cutoff D w q s)
def stop (w l cap q : ℕ) := max (w+l+cap) (w+l+q)
def clipDelta (D w g s l cap q k : ℕ) : ℤ :=
  let z := cut D w s l cap q
  let u := stop w l cap q
  (-(if z ≤ k then
    ((k:ℤ)-(w+l+cap:ℕ))*((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) g q k) else 0) +
    (if u ≤ k then ((k:ℤ)-u)*cCount w w (w/2) (D+w) q k else 0))
def localClip (D w g A s l cap q k : ℕ) :=
  localGain D w g A s l q k + clipDelta D w g s l cap q k

lemma local_le_clip (hq : q ≤ D) (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    localClip D w g A s l cap q k ≤
      ((A:ℤ)+1+(min (k-(w+l)) cap:ℕ)-q)*uCount w w (w/2) (D+w) g q k -
        ((min (k-(w+l)) cap-q:ℕ):ℤ)*cCount w w (w/2) (D+w) q k := by
  by_cases hT : w+l+cap ≤ k
  · have hm : min (k-(w+l)) cap = cap := min_eq_right (by omega)
    rw [hm]
    unfold localClip localGain clipDelta cut stop
    dsimp only
    have he : (-(↑(k-(w+l)-q:ℕ):ℤ) +
      (if max (w+l+cap) (w+l+q) ≤ k then (k:ℤ)-max (w+l+cap) (w+l+q) else 0)) = -((cap-q:ℕ):ℤ) := by
      split_ifs with h <;> omega
    have hp : 0 ≤ (A:ℤ)+1+cap-q := by omega
    have hx : (if max (w+l+cap) (cutoff D w q s) ≤ k then
      ((k:ℤ)-(w+l+cap:ℕ))*((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) g q k) else 0) =
      if cutoff D w q s ≤ k then
      ((k:ℤ)-(w+l+cap:ℕ))*((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) g q k) else 0 := by
      simp [max_le_iff,hT]
    rw [hx]
    have hy : ((if cutoff D w q s ≤ k then
      (start D w A q s l + k - cutoff D w q s) *
        ((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) g q k) else 0) -
      (if cutoff D w q s ≤ k then
        ((k:ℤ)-(w+l+cap:ℕ))*((cCount w w (w/2) (D+w) q k:ℤ)-rCount w (D+w) g q k) else 0)) ≤
      ((A:ℤ)+1+cap-q)*uCount w w (w/2) (D+w) g q k := by
      split_ifs with h
      · have eqc : start D w A q s l + k - cutoff D w q s - ((k:ℤ)-(w+l+cap:ℕ)) =
          (A:ℤ)+1+cap-q := by unfold start;push_cast;ring
        rw [←sub_mul,eqc]
        refine mul_le_mul_of_nonneg_left ?_ hp
        unfold uCount
        omega
      · rw [sub_zero]
        exact mul_nonneg hp (Int.ofNat_nonneg _)
    have hz : (if max (w+l+cap) (w+l+q) ≤ k then
      ((k:ℤ)-max (w+l+cap) (w+l+q))*cCount w w (w/2) (D+w) q k else 0) =
      (if max (w+l+cap) (w+l+q) ≤ k then ((k:ℤ)-max (w+l+cap) (w+l+q)) else 0)*cCount w w (w/2) (D+w) q k := by
      split_ifs <;> simp
    rw [hz]
    nlinarith only [hy, congrArg (fun v : ℤ => v*(cCount w w (w/2) (D+w) q k:ℤ)) he]
  · have hm : min (k-(w+l)) cap = k-(w+l) := min_eq_left (by omega)
    rw [hm]
    unfold localClip clipDelta cut stop
    dsimp only
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [neg_zero,zero_add,add_zero]
    exact local_le hq hh hA

lemma at_grade_clip (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    (∑ q ∈ range (D+1), localClip D w g A s l cap q k) ≤
      ((A:ℤ)+1)*gradeU D w w (w/2) (D+w) g k-gradeG D w w (w/2) (D+w) g k := by
  have h := Int.ofNat_le.mpr (grade_dual D w w (w/2) (D+w) g k (min (k-(w+l)) cap))
  rw [gradeNum] at h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at h
  rw [le_sub_iff_add_le]
  apply le_of_add_le_add_right (a := ((min (k-(w+l)) cap:ℕ):ℤ)*gradeU D w w (w/2) (D+w) g k)
  rw [add_assoc]
  refine (add_le_add le_rfl h).trans ?_
  unfold gradeU
  rw [Nat.cast_sum,←sum_add_distrib,←sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  refine (add_le_add (local_le_clip (Nat.le_of_lt_succ (mem_range.mp hq)) hh hA) le_rfl).trans_eq ?_
  ring

def bankInt (θ ξ : ℤ) (q g : ℕ) := ∑ p ∈ zone q, block θ (ξ-2*p.2+3*min p.2 g-p.1)
def vaultInt (θ ξ : ℤ) (q g : ℕ) : ℤ :=
  let j := min (q+1) (g+1)
  let k := q+1-j
  rampUp θ ξ 1 j - rampUp θ (ξ-q-1) 2 j +
    (rampDown θ (ξ-2*j+3*g) 2 k - rampDown θ (ξ-q-1-j+3*g) 1 k)
lemma depositsInt (θ ξ : ℤ) (q g : ℕ) :
    3 * bankInt θ ξ q g =
    ∑ i ∈ range (q+1),
      (cube θ (ξ-2*i+3*min i g) - cube θ (ξ-q-1-i+3*min i g)) := by
  rw [bankInt,zone_by,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp
  rw [slice]
  congr 2
  omega
lemma vaultInt_sum (θ ξ : ℤ) (q g : ℕ) :
    36 * bankInt θ ξ q g = vaultInt θ ξ q g := by
  let j := min (q+1) (g+1)
  let k := q+1-j
  have hx :
      (∑ i ∈ range (q+1),
      (cube θ (ξ-2*i+3*min i g) - cube θ (ξ-q-1-i+3*min i g))) =
      (∑ i ∈ range j, (cube θ (ξ+↑(1:ℕ)*i) - cube θ (ξ-q-1+↑(2:ℕ)*i))) +
      ∑ i ∈ range k, (cube θ (ξ-2*j+3*g-↑(2:ℕ)*i) -
        cube θ (ξ-q-1-j+3*g-↑(1:ℕ)*i)) := by
    refine portions (min_le_left _ _) ?_ ?_
    · intro i hi
      rw [min_eq_left (by omega : i ≤ g)]
      norm_num
      congr 2 <;> ring
    intro i hi
    rw [min_eq_right (by omega : g ≤ min (q+1) (g+1)+i)]
    unfold j
    push_cast
    congr 2 <;> ring
  rw [show (36:ℤ) = 12*3 by decide,mul_assoc,depositsInt,hx,mul_add,
    sum_sub_distrib,sum_sub_distrib,mul_sub,mul_sub,up _ _ (by decide),up _ _ (by decide),
    down _ _ (by decide),down _ _ (by decide)]
  rfl
lemma row_stackInt (θ : ℤ) (D w q g z : ℕ) :
    2*(∑ k ∈ range (w+(D+w)), ∑ p ∈ zone q,
      term θ (w+(D+w)) z (p.1+q+2*p.2) (3*min p.2 g) k) =
      bankInt θ ((w+(D+w):ℕ)-q-z:ℤ) q g := by
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [zone_mem] at hp
  rw [term_sum θ _ _ _ _ (by omega)]
  congr 1
  push_cast
  ring
lemma delta_expansion (D w g s l cap q k : ℕ) :
    clipDelta D w g s l cap q k =
      -(∑ p ∈ layer q w, term ((cut D w s l cap q:ℤ)-(w+l+cap:ℕ))
        (w+(D+w)) (cut D w s l cap q) (depth p) 0 k) +
      (∑ p ∈ zone q, term ((cut D w s l cap q:ℤ)-(w+l+cap:ℕ))
        (w+(D+w)) (cut D w s l cap q) (p.1+q+2*p.2) (3*min p.2 g) k) +
      ∑ p ∈ layer q w, term 0 (w+(D+w)) (stop w l cap q) (depth p) 0 k := by
  have hz : w ≤ cut D w s l cap q := by unfold cut;omega
  have hu : w ≤ stop w l cap q := by unfold stop;omega
  rw [←col_sum _ hz,←Band.row_sum,←col_sum _ hu]
  unfold clipDelta
  dsimp only
  split_ifs <;> ring

def clipFee (D w g s l cap q : ℕ) : ℤ :=
  let z := cut D w s l cap q
  let u := stop w l cap q
  let θ : ℤ := (z:ℤ)-(w+l+cap:ℕ)
  let K : ℤ := w+(D+w:ℕ)
  (-shelf θ (K-z) q w + vaultInt θ (K-q-z) q g + shelf 0 (K-u) q w)

lemma clipFee_eq (D w g s l cap q : ℕ) :
    72*(∑ k ∈ range (w+(D+w)), clipDelta D w g s l cap q k) =
      clipFee D w g s l cap q := by
  simp only [delta_expansion,Finset.sum_add_distrib,Finset.sum_neg_distrib,mul_add,mul_neg]
  unfold clipFee
  rw [show (72:ℤ) = 36*2 by decide, mul_assoc, mul_assoc, mul_assoc]
  rw [col_stack,row_stackInt,col_stack,shelf_sum,vaultInt_sum,shelf_sum]
  push_cast
  rfl

def clipBonus (D w g A s l cap : ℕ) :=
  Fast.bonus D w g A s l + tally (clipFee D w g s l cap) (D+1)

lemma clipEarn (hw : w ≤ D) (hg : g ≤ D) (hs : s ≤ w)
    (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    Earn D w g A (clipBonus D w g A s l cap) := by
  unfold Earn clipBonus
  rw [←Fast.bonus_eq hw hg hs A l,tally_eq,amount,tally_eq]
  have he : ∀ q ∈ range (D+1), line D w g A s l q =
      72 * ∑ k ∈ range (w+(D+w)), localGain D w g A s l q k :=
    fun _ hq => line_eq hs (Nat.le_of_lt_succ (mem_range.mp hq))
  rw [sum_congr rfl he]
  simp_rw [←clipFee_eq]
  rw [←sum_add_distrib]
  simp only [←mul_add,←sum_add_distrib]
  rw [←mul_sum,sum_comm]
  unfold pluckerU pluckerG
  rw [Nat.cast_sum,Nat.cast_sum,Finset.mul_sum (a:=((A:ℤ)+1)),←sum_sub_distrib]
  change 72*(∑ k ∈ range (w+(D+w)), ∑ q ∈ range (D+1), localClip D w g A s l cap q k) ≤ _
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => at_grade_clip hh hA) (by decide)

def checkClip (D w g A s l cap : ℕ) (ρ : ℤ) :=
  decide (w≤D) && decide (g≤D) && decide (s≤w) && decide (D+s+l≤A+1+w) &&
    decide (D≤A+1) && decide (ρ≤clipBonus D w g A s l cap)
lemma approveClip (D w g A s l cap : ℕ) (ρ : ℤ) (h : checkClip D w g A s l cap ρ = true) :
    Earn D w g A ρ := by
  simp only [checkClip,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hg⟩,hs⟩,hh⟩,ha⟩,hr⟩ := h
  exact le_trans hr (clipEarn hw hg hs hh ha)
#print axioms approveClip
end Clip
end
end Koala7054.Columns.Tight

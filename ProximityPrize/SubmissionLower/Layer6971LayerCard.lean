import ProximityPrize.SubmissionLower.Layer6971PoleLayerTests
import ProximityPrize.SubmissionLower.Layer6971PoleCounts

section Merged_Layer6971IndexPrefix

section Merged_Layer6971IndexCard

set_option Elab.async false
namespace Koala6971.IndexCard
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6971.TrimBank
open scoped BigOperators

theorem excess_prefix (n s : ℕ) : (∑ i ∈ range n, (i-s)) = tri (n-s) := by
  by_cases h : n≤s
  · rw [Nat.sub_eq_zero_of_le h]
    exact sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le ((mem_range.mp hi).le.trans h)
  · have eq : n=s+(n-s) := by omega
    conv_lhs => rw [eq,sum_range_add]
    have hz : (∑ i∈range s,(i-s))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    rw [hz,zero_add]
    simp only [Nat.add_sub_cancel_left,tri,Finset.sum_range_id]

theorem excess_slice (a n s : ℕ) :
    (∑ i ∈ range n, (a+i-s)) + tri (a-s) = tri (a+n-s) := by
  rw [←excess_prefix,←excess_prefix,Finset.sum_range_add,add_comm]

theorem slice (a n s : ℕ) :
    (∑ i ∈ range n, max s (a+i)) = n*s+(tri (a+n-s)-tri (a-s)) := by
  have h : (∑ i∈range n, (a+i-s)) = tri (a+n-s)-tri (a-s) := by
    have := excess_slice a n s
    omega
  calc
    _ = ∑ i ∈ range n, (s+(a+i-s)) := sum_congr rfl fun i _ => by omega
    _ = _ := by rw [sum_add_distrib,h]; simp

def row (a : Shape) (q s : ℕ) := ∑ k ∈ range (min q (min a.t (a.j/2))+1),
  ∑ l ∈ range (min (q-k) (a.j-2*k)+1), max s (2*k+l)

theorem indexed_card (a : Shape) (u q : ℕ) :
    Fintype.card (IndexedTests a u q)=row a q (a.b+a.j-u-q) := by
  unfold IndexedTests row Slot
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  simp [exponent,weight,Nat.add_comm,max_comm]

def fast (a : Shape) (q s : ℕ) : ℕ :=
  let n := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (n*tri (a.j+1-s) - sumN (fun k => tri (2*k-s)) n)

theorem row_eq (a : Shape) (q s : ℕ) (full : s<a.j → a.j ≤ q) : row a q s=fast a q s := by
  let n := min q (min a.t (a.j/2))+1
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have kfit (k : ℕ) (hk : k∈range n) : 2*k≤a.j := by
    have := mem_range.mp hk
    dsimp [n] at this
    omega
  have hcount : (∑ k∈range n,len k)=count a.j a.t q := grade_count a q
  change (∑ k∈range n, ∑ l∈range (len k),max s (2*k+l))=_
  by_cases lt : a.j≤s
  · rw [fast,if_pos lt,←hcount,Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    have h := kfit k hk
    calc
      _ = ∑ _l∈range (len k),s := by
        apply sum_congr rfl
        intro l hl
        have hh := mem_range.mp hl
        dsimp [len] at hh
        exact max_eq_left (by omega)
      _ = _ := by simp
  · have fq := full (by omega)
    have cap (k : ℕ) (hk : k∈range n) : 2*k+len k=a.j+1 := by
      have h := kfit k hk
      dsimp [len]
      omega
    let base := tri (a.j+1-s)
    have one (k : ℕ) (hk : k∈range n) :
        (∑ l∈range (len k),max s (2*k+l)) + tri (2*k-s) = len k*s + base := by
      rw [slice,cap k hk]
      have hb := excess_slice (2*k) (len k) s
      rw [cap k hk] at hb
      dsimp [base]
      omega
    have total := Finset.sum_congr rfl one
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,hcount,Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
    rw [fast,if_neg lt,sumN_eq]
    change _=count a.j a.t q*s+(n*base-∑ k∈range n,tri (2*k-s))
    have costs : (∑ k∈range n,tri (2*k-s)) ≤ n*base := by
      have h := sum_le_sum (s:=range n) (f:=fun k => tri (2*k-s)) (g:=fun _=>base) fun k hk => by
        have hb:=excess_slice (2*k) (len k) s
        rw [cap k hk] at hb
        dsimp [base]
        omega
      simpa using h
    omega

theorem actual (a : Shape) (u : ℕ) (hu : u+a.j≤a.b) (C : ℕ) :
    Koala6971.PoleRanks.testDebit a C (fun q => IndexedTests a u q.val) =
      sumN (fun q => fast a q (a.b+a.j-u-q)*(C+1+(a.b-q))) (a.b+1) := by
  unfold Koala6971.PoleRanks.testDebit
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [indexed_card,row_eq _ _ _ (by omega)]
end Koala6971.IndexCard
#print axioms Koala6971.IndexCard.actual

end Merged_Layer6971IndexCard


set_option Elab.async false
namespace Koala6971.IndexCard
open K1_13 Koala6971.TrimBank
private theorem tri_choose (n : ℕ) : tri n = n.choose 2 := (Nat.choose_two_right n).symm
private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  rw [tri_choose,tri_choose,Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
private theorem twice (n : ℕ) : tri (2*n) = 4*tri n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,tri_succ,tri_succ,ih,tri_succ]
    omega

def choose3 (n : ℕ) := n.descFactorial 3 / 6
theorem choose3_eq (n : ℕ) : choose3 n=n.choose 3 := (Nat.choose_eq_descFactorial_div_factorial n 3).symm

def pref (d n : ℕ) := 4*choose3 n+(1+2*d)*tri n
theorem pref_succ (d n : ℕ) (hd : d≤1) : pref d (n+1) = pref d n + tri (2*n+d) := by
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_zero,Nat.add_zero,one_mul,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_one,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega

def correction (s n : ℕ) : ℕ :=
  let k := (s+1)/2
  pref (2*k-s) (n-k)

theorem correction_eq (s n : ℕ) : sumN (fun i => tri (2*i-s)) n=correction s n := by
  let k := (s+1)/2
  have hd : 2*k-s≤1 := by dsimp [k]; omega
  induction n with
  | zero => simp [sumN, correction, pref, choose3, tri]
  | succ n ih =>
    rw [sumN,ih]
    change pref (2*k-s) (n-k)+tri (2*n-s) = pref (2*k-s) ((n+1)-k)
    by_cases small : n<k
    · have z1 : (n+1)-k=0 := by omega
      have z2 : 2*n-s=0 := by dsimp [k] at small; omega
      rw [z1,z2,show n-k=0 by omega]; rfl
    · rw [show n+1-k=(n-k)+1 by omega,pref_succ _ _ hd]
      congr 2
      dsimp [k] at *
      omega

def feeRow (a : Shape) (q s : ℕ) : ℕ :=
  let k := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (k*tri (a.j+1-s) - correction s k)

theorem feeRow_eq (a : Shape) (q s : ℕ) : fast a q s=feeRow a q s := by
  simp only [fast,feeRow,correction_eq]

end Koala6971.IndexCard
#print axioms Koala6971.IndexCard.feeRow_eq

end Merged_Layer6971IndexPrefix


set_option Elab.async false
namespace Koala6971.LayerCard
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1 Finset
open Koala6971.TrimBank Koala6971.IndexCard
open scoped BigOperators

private noncomputable def w (a : Shape) (q : ℕ) (s : Slot a q) : ℕ := weight (exponent a q s)
private theorem bound (a : Shape) (q : ℕ) (s : Slot a q) : w a q s ≤ a.j := by
  have h := s.2.isLt
  have k := s.1.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h k
  simp [w,weight,exponent]
  omega
private theorem slots (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=count a.j a.t q := by
  rw [←grade_count]
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _
private theorem max_sum (a : Shape) (q s : ℕ) :
    (∑ x : Slot a q, max s (w a q x)) = row a q s := by
  unfold row
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp [w,weight,exponent,Nat.add_comm]

def charge (a : Shape) (T q c : ℕ) : ℕ :=
  if q<a.j then count a.j a.t q*(T-q) else
    feeRow a q c + feeRow a q (T+c-q) - (count a.j a.t q*c + feeRow a q 0)

theorem card (a : Shape) (T q c : ℕ) (hc : c≤q)
    (small : q<a.j → c=0 ∧ a.j≤T-q) :
    Fintype.card (LayerTests a T q c) = charge a T q c := by
  classical
  change Fintype.card ((Σ x : Slot a q, Fin (w a q x-c)) ⊕
    (Σ x : Slot a q, Fin (T-(q+w a q x-c)))) = _
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,charge]
  split
  · rename_i h
    obtain ⟨rfl,hq⟩ := small h
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Slot a q, (T - q) := by
        apply sum_congr rfl
        intro x _
        have := bound a q x
        omega
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, slots]
  · rename_i h
    have full : ∀ s, row a q s=feeRow a q s := fun s =>
      (row_eq a q s (by omega)).trans (feeRow_eq ..)
    have eq : ∀ x : Slot a q,
        ((w a q x-c)+(T-(q+w a q x-c)))+(c+w a q x) =
          max c (w a q x)+max (T+c-q) (w a q x) := by
      intro x
      omega
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      slots, max_sum, full] at tot
    have wsum : (∑ x : Slot a q, w a q x) = feeRow a q 0 := by
      simpa using (max_sum a q 0).trans (full 0)
    rw [wsum] at tot
    omega

def cdf (J n : ℕ) := ((min (J+1) n +1)^2)/4
def locate (J T q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    if l≥r then l else
    let m := (l+r)/2
    if cdf J (J+1) - cdf J (m+1) ≤ cdf J (T+m+1-q) then locate J T q n l m
    else locate J T q n (m+1) r
def center (a : Shape) (T q : ℕ) :=
  if q<a.j then 0 else min q (locate a.j T q 12 0 a.j)
theorem center_le (a : Shape) (T q : ℕ) : center a T q≤q := by
  unfold center; split
  · omega
  · exact min_le_left .. 
def cost (a : Shape) (u C : ℕ) := sumN (fun q =>
    charge a (a.b+a.j-u) q (center a (a.b+a.j-u) q)*(C+1+(a.b-q))) (a.b+1)
theorem debit (a : Shape) (u C : ℕ) (hu : u+a.j≤a.b) :
    Koala6971.PoleRanks.testDebit a C (fun q => LayerTests a (a.b+a.j-u) q.val (center a (a.b+a.j-u) q.val)) =
      cost a u C := by
  unfold Koala6971.PoleRanks.testDebit cost
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [card _ _ _ _ (center_le ..) (fun h => ⟨by simp [center,h],by omega⟩)]

end Koala6971.LayerCard
#print axioms Koala6971.LayerCard.debit

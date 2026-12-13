import ProximityPrize.SubmissionLower.Layer6971PoleCounts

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

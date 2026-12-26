import ProximityPrize.SubmissionLower.Arc005
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DenseCensus
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Idx" => Fin 4
abbrev Row := Idx →₀ ℕ
variable {E : Type} [Field E] {I : Ideal (MvPolynomial Idx E)}
  {n : ℕ} {e : Row}

def rows (I : Ideal (MvPolynomial Idx E)) (n : ℕ) : Finset Row :=
  ((Finsupp.finite_of_degree_le n).subset (show
    {x : Row | x ∈ MonomialOrder.degLex.standardExponents I ∧ x.degree ≤ n} ⊆
      {x : Row | x.degree ≤ n} from fun _ h => h.2)).toFinset

theorem count_rows (I : Ideal (MvPolynomial Idx E)) (n : ℕ) :
    (rows I n).card = affineHilbertFunction I n := by
  rw [affineHilbertFunction_eq_standard_count,rows]
  exact (Set.ncard_eq_toFinset_card {x : Row | x ∈ MonomialOrder.degLex.standardExponents I ∧ x.degree ≤ n} ((Finsupp.finite_of_degree_le n).subset fun _ h => h.2)).symm

theorem row_mem : e ∈ rows I n ↔
    e ∈ MonomialOrder.degLex.standardExponents I ∧ e.degree ≤ n := by
  rw [rows,Set.Finite.mem_toFinset]; rfl

theorem deg (e : Row) : e.degree = e 0+e 1+e 2+e 3 := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simp [Fin.sum_univ_succ,smul_eq_mul,add_assoc]

theorem coord (he : e ∈ rows I n) (i : Idx) : e i ≤ n := by
  have h := (row_mem.mp he).2
  rw [deg] at h
  fin_cases i <;> simp <;> omega

def row (f : Idx → ℕ) : Row := Finsupp.equivFunOnFinite.symm f

@[simp] theorem at_row (f : Idx → ℕ) (i : Idx) : row f i = f i := by
  simp [row]

theorem lowered (he : e ∈ rows I n) (f : Idx → ℕ)
    (hl : ∀ i,f i ≤ e i) (ht : f 0+f 1+f 2+f 3 ≤ 3870000) :
    row f ∈ rows I 3870000 := by
  refine row_mem.mpr ⟨MonomialOrder.degLex.isLowerSet_standardExponents I ?_
    (row_mem.mp he).1,by simpa only [deg,at_row] using ht⟩
  intro i; simpa only [at_row] using hl i

def Pair (e : Row) (q : Idx × Idx) :=
  q.1 < q.2 ∧ 1710000 ≤ e q.1 ∧ 1710000 ≤ e q.2

def large (e : Row) := ∃ q, Pair e q

def which (e : Row) : Idx × Idx :=
  if h : large e then Classical.choose h else (0,0)

theorem paired (he : large e) : Pair e (which e) := by
  rw [which,dite_eq_left he]; exact Classical.choose_spec he

def high (I : Ideal (MvPolynomial Idx E)) (n : ℕ) :=
  (rows I n).filter large

def low (I : Ideal (MvPolynomial Idx E)) (n : ℕ) :=
  (rows I n).filter fun x => ¬ large x

def single (e : Row) : Idx :=
  if h : ∃ i,1710000 ≤ e i then Classical.choose h else 0

theorem below (he : ¬ large e) (i : Idx) (hi : i ≠ single e) : e i < 1710000 := by
  by_contra! hx
  have hh : ∃ j,1710000 ≤ e j := ⟨i,hx⟩
  have ht : 1710000 ≤ e (single e) := by
    rw [single,dite_eq_left hh];exact Classical.choose_spec hh
  rcases lt_or_gt_of_ne hi with h|h
  · exact he ⟨(i,single e),h,hx,ht⟩
  exact he ⟨(single e,i),h,ht,hx⟩

def lowkey (e : Row) : (Idx × ℕ) × (Idx → Fin 1710000) :=
  ((single e,e (single e)),fun i => ⟨min (e i) 1709999, by omega⟩)

theorem low_count (I : Ideal (MvPolynomial Idx E)) (n : ℕ) :
    (low I n).card ≤ 4*(n+1)*1710000^4 := by
  let s : Finset ((Idx × ℕ) × (Idx → Fin 1710000)) :=
    (univ ×ˢ range (n+1)) ×ˢ univ
  have hs : s.card = 4*(n+1)*1710000^4 := by
    unfold s; rw [card_product,card_product,card_univ,card_range,card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [←hs]
  refine card_le_card_of_injOn lowkey ?_ ?_
  · intro x hx
    change lowkey x ∈ s
    simp only [s,mem_product,mem_univ,true_and,and_true,mem_range]
    exact Nat.lt_succ_of_le (coord (mem_filter.mp hx).1 (single x))
  intro x hx y hy he
  have hp : single x = single y := congrArg (fun v => v.1.1) he
  have hh : x (single x) = y (single y) := congrArg (fun v => v.1.2) he
  ext i
  by_cases hi : i = single x
  · rw [hi,hh,hp]
  have hk : min (x i) 1709999 = min (y i) 1709999 :=
    congrArg (fun v => (v.2 i).val) he
  have hx' := below (mem_filter.mp hx).2 i hi
  have hy' := below (mem_filter.mp hy).2 i (by rwa [←hp])
  omega

def rest (e : Row) (q : Idx × Idx) (i : Idx) :=
  if i = q.1 then 0 else if i = q.2 then 0 else e i

def takeRow (r : Idx → ℕ) (z : ℕ) : Idx → ℕ :=
  ![min z (r 0),min (z-r 0) (r 1),min (z-r 0-r 1) (r 2),
    min (z-r 0-r 1-r 2) (r 3)]

theorem take_le (r : Idx → ℕ) (z : ℕ) (i : Idx) : takeRow r z i ≤ r i := by
  fin_cases i <;> simp [takeRow]

theorem take_sum (r : Idx → ℕ) (z : ℕ) (h : z ≤ ∑ i,r i) :
    ∑ i,takeRow r z i = z := by
  simp [Fin.sum_univ_succ,takeRow] at h ⊢
  omega

set_option linter.constructorNameAsVariable false in
theorem triple (he : e ∈ rows I n) {q : Idx × Idx} (hq : Pair e q)
    (hl : 450000 ≤ ∑ i,rest e q i) :
    1710000*1710000*450000 ≤ affineHilbertFunction I 3870000 := by
  let f := fun (v : (ℕ × ℕ) × ℕ) (i : Idx) =>
    (if i = q.1 then v.1.1 else 0)+(if i = q.2 then v.1.2 else 0)+
      takeRow (rest e q) v.2 i
  have hq₀ := hq.1.ne'
  have first (v : (ℕ × ℕ) × ℕ) : f v q.1 = v.1.1 := by
    have hz : takeRow (rest e q) v.2 q.1 = 0 := Nat.eq_zero_of_le_zero
      ((take_le (rest e q) v.2 q.1).trans (by simp [rest]))
    simp [f,hq.1.ne,hz]
  have second (v : (ℕ × ℕ) × ℕ) : f v q.2 = v.1.2 := by
    have hz : takeRow (rest e q) v.2 q.2 = 0 := Nat.eq_zero_of_le_zero
      ((take_le (rest e q) v.2 q.2).trans (by simp [rest]))
    simp [f,hq₀,hz]
  let s := (range 1710000 ×ˢ range 1710000) ×ˢ range 450000
  have hs : s.card = 1710000*1710000*450000 := by
    simp only [s,card_product,card_range]
  have count (v : (ℕ × ℕ) × ℕ) (hv : v.2 < 450000) : (∑ i,f v i) = v.1.1+v.1.2+v.2 := by
    simp [f,sum_add_distrib,take_sum (rest e q) v.2 (hv.le.trans hl)]
  rw [←count_rows,←hs]
  refine card_le_card_of_injOn (fun v => row (f v)) ?_ ?_
  · intro v hv
    change v ∈ s at hv
    simp only [s,mem_product,mem_range] at hv
    have ht := count v hv.2
    refine lowered he _ ?_ ?_
    · intro i
      by_cases h₁ : i=q.1
      · rw [h₁,first]; exact hv.1.1.le.trans hq.2.1
      by_cases h₂ : i=q.2
      · rw [h₂,second]; exact hv.1.2.le.trans hq.2.2
      simp only [f,ite_eq_right h₁,ite_eq_right h₂,zero_add]
      exact (take_le (rest e q) v.2 i).trans (by simp [rest,h₁,h₂])
    simpa [Fin.sum_univ_succ,add_assoc] using ht.trans_le (by omega : v.1.1+v.1.2+v.2 ≤ 3870000)
  intro v hv w hw h
  have heq (i : Idx) : f v i = f w i := by simpa only [at_row] using DFunLike.congr_fun h i
  have ha := heq q.1
  have hb := heq q.2
  rw [first,first] at ha
  rw [second,second] at hb
  have hc : (∑ i,f v i) = ∑ i,f w i := sum_congr rfl fun i _ => heq i
  change v ∈ s at hv
  change w ∈ s at hw
  simp only [s,mem_product,mem_range] at hv hw
  rw [count v hv.2,count w hw.2,ha,hb] at hc
  exact Prod.ext (Prod.ext ha hb) (Nat.add_left_cancel hc)

end Aster71.DenseCensus
end

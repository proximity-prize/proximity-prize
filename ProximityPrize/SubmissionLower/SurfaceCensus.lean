import ProximityPrize.SubmissionLower.Arc005
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.SurfaceCensus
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
    (hl : ∀ i,f i ≤ e i) (ht : f 0+f 1+f 2+f 3 ≤ 3800000) :
    row f ∈ rows I 3800000 := by
  refine row_mem.mpr ⟨MonomialOrder.degLex.isLowerSet_standardExponents I ?_
    (row_mem.mp he).1,by simpa only [deg,at_row] using ht⟩
  intro i; simpa only [at_row] using hl i

def Pair (e : Row) (q : Idx × Idx) :=
  q.1 < q.2 ∧ 1450000 ≤ e q.1 ∧ 1450000 ≤ e q.2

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
  if h : ∃ i,1450000 ≤ e i then Classical.choose h else 0

theorem below (he : ¬ large e) (i : Idx) (hi : i ≠ single e) : e i < 1450000 := by
  by_contra! hx
  have hh : ∃ j,1450000 ≤ e j := ⟨i,hx⟩
  have ht : 1450000 ≤ e (single e) := by
    rw [single,dite_eq_left hh];exact Classical.choose_spec hh
  rcases lt_or_gt_of_ne hi with h|h
  · exact he ⟨(i,single e),h,hx,ht⟩
  exact he ⟨(single e,i),h,ht,hx⟩

def lowkey (e : Row) : (Idx × ℕ) × (Idx → Fin 1450000) :=
  ((single e,e (single e)),fun i => ⟨min (e i) 1449999, by omega⟩)

theorem low_count (I : Ideal (MvPolynomial Idx E)) (n : ℕ) :
    (low I n).card ≤ 4*(n+1)*1450000^4 := by
  let s : Finset ((Idx × ℕ) × (Idx → Fin 1450000)) :=
    (univ ×ˢ range (n+1)) ×ˢ univ
  have hs : s.card = 4*(n+1)*1450000^4 := by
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
  have hk : min (x i) 1449999 = min (y i) 1449999 :=
    congrArg (fun v => (v.2 i).val) he
  have hx' := below (mem_filter.mp hx).2 i hi
  have hy' := below (mem_filter.mp hy).2 i (by rwa [←hp])
  omega

set_option linter.constructorNameAsVariable false in
theorem triple (he : e ∈ rows I n) {q : Idx × Idx} (hq : Pair e q)
    (k : Idx) (hk₁ : k ≠ q.1) (hk₂ : k ≠ q.2) (hl : 450000 ≤ e k) :
    1450000*1450000*450000 ≤ affineHilbertFunction I 3800000 := by
  let f := fun (v : (ℕ × ℕ) × ℕ) (i : Idx) =>
    if i = q.1 then v.1.1 else if i = q.2 then v.1.2 else if i = k then v.2 else 0
  have hq₀ := hq.1.ne'
  let s := (range 1450000 ×ˢ range 1450000) ×ˢ range 450000
  have hs : s.card = 1450000*1450000*450000 := by
    simp only [s,card_product,card_range]
  rw [←count_rows,←hs]
  refine card_le_card_of_injOn (fun v => row (f v)) ?_ ?_
  · intro v hv
    change v ∈ s at hv
    simp only [s,mem_product,mem_range] at hv
    refine lowered he _ ?_ ?_
    · intro i
      unfold f
      split_ifs with h₁ h₂ h₃
      · rw [h₁]; exact hv.1.1.le.trans hq.2.1
      · rw [h₂]; exact hv.1.2.le.trans hq.2.2
      · rw [h₃]; exact hv.2.le.trans hl
      exact Nat.zero_le _
    have sum_eq (p : Idx) (b : ℕ) :
        (∑ i : Idx, if i=p then b else 0) = b := by simp
    have ht : (∑ i : Idx, f v i) ≤ v.1.1+v.1.2+v.2 := by
      conv_rhs => rw [←sum_eq q.1 v.1.1,←sum_eq q.2 v.1.2,←sum_eq k v.2]
      rw [←sum_add_distrib,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      unfold f
      split_ifs <;> omega
    simp [Fin.sum_univ_succ] at ht
    simpa [add_assoc] using ht.trans (by omega : v.1.1+v.1.2+v.2 ≤ 3800000)
  intro v _ w _ h
  have ha := DFunLike.congr_fun h q.1
  have hb := DFunLike.congr_fun h q.2
  have hc := DFunLike.congr_fun h k
  simp only [at_row,f,ite_eq_right hq₀,ite_eq_right hk₁,ite_eq_right hk₂] at ha hb hc
  exact Prod.ext (Prod.ext ha hb) hc

end Aster71.SurfaceCensus
end

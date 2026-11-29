import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarDirectionCount

open scoped BigOperators
set_option autoImplicit false

/-- Cauchy–Schwarz for the incidence multiplicities on an arbitrary set of sites. -/
theorem incidence_second_moment {I : Type*} (sites : Finset I) (multiplicity : I→ℕ) :
    (∑ i∈sites,multiplicity i)^2≤sites.card*(∑ i∈sites,(multiplicity i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℕ) sites (fun _ => 1) multiplicity

theorem incidence_sums {I J : Type*} [Fintype J] [DecidableEq I]
    (sites : Finset I) (fits : J→Finset I) (cover : ∀ j,fits j⊆sites) :
    let multiplicity (i : I) := (Finset.univ.filter fun j => i∈fits j).card
    (∑ i∈sites,multiplicity i)=(∑ j,(fits j).card) ∧
      (∑ i∈sites,(multiplicity i)^2)=∑ j,∑ l,(fits j∩fits l).card := by
  classical
  let v (j : J) (i : I) : ℕ := if i∈fits j then 1 else 0
  have count (i : I) : (Finset.univ.filter fun j => i∈fits j).card=∑ j,v j i := by
    simp [v]
  have countOne (j : J) : (∑ i∈sites,v j i)=(fits j).card := by
    simp only [v,Finset.sum_boole]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨cover j h,h⟩⟩
  have countTwo (j l : J) : (∑ i∈sites,v j i*v l i)=(fits j∩fits l).card := by
    have term (i : I) : v j i*v l i = if i∈fits j∩fits l then 1 else 0 := by
      by_cases h : i∈fits j <;> by_cases g : i∈fits l <;> simp [v,h,g]
    simp only [term,Finset.sum_boole]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact ⟨And.right,fun h => ⟨cover j h.1,h⟩⟩
  dsimp only
  simp only [count]
  constructor
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => countOne j)
  · simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    calc
      (∑ i∈sites,∑ j : J,∑ l : J,v l i*v j i) =
        (∑ j : J,∑ i∈sites,∑ l : J,v l i*v j i) := Finset.sum_comm
      _ = ∑ j,∑ l,(fits j∩fits l).card := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          (∑ i∈sites,∑ l : J,v l i*v j i) =
            (∑ l : J,∑ i∈sites,v l i*v j i) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun l _ => by simpa only [mul_comm] using countTwo j l)

/-- At least one anchor has at most 578 peers below the overlap threshold.
The assumed ordered-pair inequality is obtained by combining the second
moment with a 126373 loss for each low-overlap peer. -/
theorem anchor_exists (low : Fin 91681→ℕ)
    (ordered :
      (91681*1482349)^2 + 2097152*126373*(∑ i,low i) ≤
        2097152*91681*(1482349+91680*1048575)) :
    ∃ i,low i≤578 := by
  by_contra no
  push Not at no
  have avg : 91681*579≤∑ i,low i := by
    calc
      91681*579 = ∑ _i : Fin 91681,579 := by simp
      _ ≤ ∑ i,low i := Finset.sum_le_sum (fun i _ => no i)
  omega


private theorem row_cap {J : Type*} [Fintype J] [DecidableEq J] (i : J)
    (f : J→ℕ) (a b : ℕ) (same : f i≤a) (other : ∀ j,j≠i → f j≤b) :
    (∑ j,f j)≤a+(Fintype.card J-1)*b := by
  have e := Finset.sum_erase_add (s:=Finset.univ) f (Finset.mem_univ i)
  rw [←e]
  have h : (∑ j∈Finset.univ.erase i,f j)≤(Fintype.card J-1)*b := by
    calc
      _ ≤ ∑ _j∈Finset.univ.erase i,b :=
        Finset.sum_le_sum (fun j hj => other j (Finset.ne_of_mem_erase hj))
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  omega

private theorem full_moment {I J : Type*} [Fintype J] [DecidableEq I]
    (sites : Finset I) (fits : J→Finset I) (a : ℕ)
    (cover : ∀ j,fits j⊆sites) (exactA : ∀ j,(fits j).card=a) :
    (Fintype.card J*a)^2≤sites.card*(∑ j,∑ l,(fits j∩fits l).card) := by
  obtain ⟨one,two⟩ := incidence_sums sites fits cover
  have moment := incidence_second_moment sites (fun i => (Finset.univ.filter fun j => i∈fits j).card)
  dsimp only at one two
  rw [one,two] at moment
  simpa [exactA] using moment


/-- The anchor applies to the original fit overlaps while the second moment uses
subsets of a common cardinality. -/
theorem anchor_of_fits {I : Type*} [DecidableEq I] (sites : Finset I)
    (fits full : Fin 91681→Finset I) (u_le : sites.card≤2097152)
    (cover : ∀ j,fits j⊆sites) (sub : ∀ j,fits j⊆full j) (exactA : ∀ j,(fits j).card=1482349)
    (overlap : ∀ j l,j≠l → (full j∩full l).card≤1048575) :
    ∃ i, (Finset.univ.filter fun j => j≠i ∧ (full i∩full j).card≤1048575-126373).card≤578 := by
  classical
  let low (i j : Fin 91681) : Prop := j≠i ∧ (full i∩full j).card≤1048575-126373
  let bad (i : Fin 91681) : ℕ := (Finset.univ.filter (low i)).card
  have pair (i j : Fin 91681) : (fits i∩fits j).card≤(full i∩full j).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_inter] at hx ⊢
    exact ⟨sub i hx.1,sub j hx.2⟩
  have row (i : Fin 91681) :
      (∑ j,(fits i∩fits j).card)+126373*bad i≤1482349+91680*1048575 := by
    have row' := row_cap i (fun j => (fits i∩fits j).card+(if low i j then 126373 else 0))
      1482349 1048575 (by simp [low,exactA]) (by
        intro j ne
        by_cases h : low i j
        · rw [ite_eq_left h]
          exact (Nat.add_le_add_right ((pair i j).trans h.2) _).trans (by decide)
        · rw [ite_eq_right h,add_zero]
          exact (pair i j).trans (overlap i j ne.symm))
    have count : (∑ j,if low i j then 126373 else 0)=126373*bad i := by
      rw [←Finset.sum_filter]
      simp [bad,mul_comm]
    have num : (91681:ℕ)-1=91680 := by decide
    simp only [Finset.sum_add_distrib,count,Fintype.card_fin,num] at row'
    exact row'
  have rows := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => row i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at rows
  have moment := (full_moment sites fits 1482349 cover exactA).trans
    (Nat.mul_le_mul_right _ u_le)
  simp only [Fintype.card_fin] at moment
  have bound := (Nat.add_le_add_right moment (2097152*(126373*(∑ i,bad i)))).trans
    (by simpa only [Nat.mul_add] using Nat.mul_le_mul_left 2097152 rows)
  change ∃ i,bad i≤578
  apply anchor_exists bad
  have transfer (x : ℕ) (h : (91681*1482349)^2+2097152*(126373*x)≤
        2097152*(91681*1482349)+2097152*(91680*(91681*1048575))) :
      (91681*1482349)^2+2097152*126373*x≤2097152*91681*(1482349+91680*1048575) := by
    omega
  exact transfer _ bound


theorem anchor_of_full_fits {I : Type*} [DecidableEq I] (sites : Finset I)
    (fits : Fin 91681→Finset I) (u_le : sites.card≤2097152)
    (cover : ∀ j,fits j⊆sites) (many : ∀ j,1482349≤(fits j).card)
    (overlap : ∀ j l,j≠l → (fits j∩fits l).card≤1048575) :
    ∃ i, (Finset.univ.filter fun j => j≠i ∧ (fits i∩fits j).card≤1048575-126373).card≤578 := by
  classical
  choose small sub exactA using fun j => Finset.exists_subset_card_eq (many j)
  exact anchor_of_fits sites small fits u_le (fun j => (sub j).trans (cover j)) sub exactA overlap

end ProximityPrize.SubmissionBinaryLower.B6407ScalarDirectionCount

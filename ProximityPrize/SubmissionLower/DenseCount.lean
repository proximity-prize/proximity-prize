import ProximityPrize.SubmissionLower.DenseCensus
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
variable {E : Type} [Field E] {I : Ideal (MvPolynomial Idx E)}
  {n : ℕ} {e : Row}

def collapse (x : Row) (u v : ℕ) (i : Idx) :=
  if i = (which x).1 then u+450000 else if i = (which x).2 then v+450000 else x i

def key (a : Row × ℕ × ℕ) : Row × ℕ × ℕ :=
  (row (collapse a.1 a.2.1 a.2.2),a.1 (which a.1).1,a.1 (which a.1).2)

theorem high_coord (hc : affineHilbertFunction I 3870000 < 1710000*1710000*450000)
    (he : e ∈ high I n) (k : Idx) (h₁ : k ≠ (which e).1) (h₂ : k ≠ (which e).2) :
    e k < 450000 := by
  obtain ⟨hx,hy⟩ := mem_filter.mp he
  have hu := lt_of_not_ge (fun h => hc.not_ge (triple hx (paired hy) h))
  have hh : rest e (which e) k ≤ ∑ i,rest e (which e) i :=
    single_le_sum (f:=rest e (which e)) (fun i _ => Nat.zero_le _) (mem_univ k)
  simpa [rest,h₁,h₂] using hh.trans_lt hu

theorem marked (hc : affineHilbertFunction I 3870000 < 1710000*1710000*450000)
    (he : e ∈ high I n) (u v : ℕ) (i : Idx) :
    450000 ≤ row (collapse e u v) i ↔ i = (which e).1 ∨ i = (which e).2 := by
  simp only [at_row,collapse]
  split_ifs with hi hi'
  · omega
  · omega
  exact iff_of_false (high_coord hc he i hi hi').not_ge (not_or.mpr ⟨hi,hi'⟩)

theorem key_injective (hc : affineHilbertFunction I 3870000 < 1710000*1710000*450000)
    {x y : Row} (hx : x ∈ high I n) (hy : y ∈ high I n)
    {u v z w : ℕ} (he : key (x,u,v) = key (y,z,w)) : (x,u,v) = (y,z,w) := by
  have hk : row (collapse x u v) = row (collapse y z w) := congrArg Prod.fst he
  have ha : x (which x).1 = y (which y).1 := congrArg (fun t => t.2.1) he
  have hb : x (which x).2 = y (which y).2 := congrArg (fun t => t.2.2) he
  have hpair (i : Idx) : i = (which x).1 ∨ i = (which x).2 ↔
      i = (which y).1 ∨ i = (which y).2 := by
    rw [←marked hc hx u v,←marked hc hy z w,hk]
  have h₁ := (hpair (which x).1).mp (Or.inl rfl)
  have h₂ := (hpair (which x).2).mp (Or.inr rfl)
  have h₃ := (paired (mem_filter.mp hx).2).1
  have h₄ := (paired (mem_filter.mp hy).2).1
  have hp : which x = which y := by
    apply Prod.ext <;> omega
  rw [←hp] at ha hb
  have hj (i : Idx) : collapse x u v i = collapse y z w i := by
    simpa only [at_row] using DFunLike.congr_fun hk i
  have hxy : x=y := by
    ext i
    by_cases h : i = (which x).1
    · rwa [h]
    by_cases h' : i = (which x).2
    · rwa [h']
    simpa only [collapse,←hp,ite_eq_right h,ite_eq_right h'] using hj i
  subst y
  have hu := hj (which x).1
  have hv := hj (which x).2
  simp only [collapse,ite_eq_right h₃.ne'] at hu hv
  exact Prod.ext rfl (Prod.ext (Nat.add_right_cancel hu) (Nat.add_right_cancel hv))

set_option linter.constructorNameAsVariable false in
theorem high_count (hc : affineHilbertFunction I 3870000 < 1710000*1710000*450000) (n : ℕ) :
    (high I n).card*(1260000*1260000) ≤ affineHilbertFunction I 3870000*((n+1)*(n+1)) := by
  let s := high I n ×ˢ (range 1260000 ×ˢ range 1260000)
  let t := rows I 3870000 ×ˢ (range (n+1) ×ˢ range (n+1))
  have h : s.card ≤ t.card := by
    refine card_le_card_of_injOn key ?_ ?_
    · rintro ⟨x,u,v⟩ hx
      change (x,u,v) ∈ s at hx
      change key (x,u,v) ∈ t
      simp only [s,mem_product,mem_range] at hx
      obtain ⟨he,hu,hv⟩ := hx
      have hw := (mem_filter.mp he).1
      have hp := paired (mem_filter.mp he).2
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (coord hw _)),
        mem_range.mpr (Nat.lt_succ_of_le (coord hw _))⟩⟩
      change row (collapse x u v) ∈ rows I 3870000
      refine lowered hw _ ?_ ?_
      · intro i
        unfold collapse
        split_ifs with h₁ h₂
        · rw [h₁]; exact le_trans (by omega) hp.2.1
        · rw [h₂]; exact le_trans (by omega) hp.2.2
        exact le_rfl
      have ht : (∑ i,rest x (which x) i) < 450000 :=
        lt_of_not_ge fun h => hc.not_ge (triple hw hp h)
      have hsum : (∑ i : Idx,collapse x u v i) ≤
          ∑ i : Idx, (rest x (which x) i+(if i = (which x).1 then u+450000 else 0)+
            (if i = (which x).2 then v+450000 else 0)) := by
        apply sum_le_sum
        intro i _
        unfold collapse rest
        split_ifs <;> omega
      have heq : (∑ i : Idx,collapse x u v i) ≤
          (∑ i,rest x (which x) i)+(u+450000)+(v+450000) := by
        simpa [sum_add_distrib] using hsum
      have hl : (∑ i : Idx,collapse x u v i) ≤ 3870000 :=
        heq.trans (Nat.add_le_add (Nat.add_le_add ht.le (Nat.add_le_add_right hu.le 450000))
          (Nat.add_le_add_right hv.le 450000))
      simpa [Fin.sum_univ_succ,add_assoc] using hl
    rintro ⟨x,u,v⟩ hx ⟨y,z,w⟩ hy he
    exact key_injective hc (mem_product.mp hx).1 (mem_product.mp hy).1 he
  simpa only [s,t,card_product,card_range,count_rows] using h

theorem rows_count (hc : affineHilbertFunction I 3870000 < 1710000*1710000*450000) (n : ℕ) :
    affineHilbertFunction I n*1587600000000 ≤
      affineHilbertFunction I 3870000*((n+1)*(n+1)) + 4*(n+1)*1710000^4*1587600000000 := by
  have he : (high I n).card+(low I n).card = (rows I n).card :=
    card_filter_add_card_filter_not ..
  rw [←count_rows,←he,add_mul]
  exact Nat.add_le_add (high_count hc n) (Nat.mul_le_mul_right _ (low_count I n))

end Aster71.DenseCensus
end

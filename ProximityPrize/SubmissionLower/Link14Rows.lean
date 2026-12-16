import ProximityPrize.SubmissionLower.Link14Chart

/-! Native Taylor entries in the precise (total, index, fifth) direction.
The first four entries need no denominator. This matters in short prefixes
when the index cap per step is one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section

open K1_13 (Row Geom atJet)
open K1_13_6 (GenericField separant)
open K1_13_6_2_2 (lift4 numerator denominator padded)
open K1_13_6_2_2_1 (fifthWeight support_bounds)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric polyToGeneric_injective)
open MvPolynomial (weightedTotalDegree)
open Proof04 (rowMap mark5)
open Part23 (five Caps)
open scoped Classical BigOperators

variable {F:Row 4} {T:Polynomial Geom} {v:Caps 3} {m:ℕ}

structure Fits (F:Row 4) (v:Caps 3):Prop where
  pos: ∀ i,0 < v i
  tot:weightedTotalDegree 1 F ≤ v 0 + 1
  idx:weightedTotalDegree Fin.val F ≤ v 1 + 2

def room (v:Caps 3) (m:ℕ):=five.box GenericField (m • v)

theorem coord_mem (hv: ∀ i,0 < v i) {i:Fin 5} (hi:i.val ≤ m) (hm:0 < m) :
    MvPolynomial.X i ∈ room v m:=by
  apply five.mem_box.mpr
  intro r
  have hx:weightedTotalDegree (five.wt r) (MvPolynomial.X i:Five) ≤ five.wt r i:=
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (MvPolynomial.X_mem_restrictWeightedDegree _ _ _ le_rfl)
  refine hx.trans (le_trans ?_ (show m ≤ (m • v) r by
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (hv r)))
  fin_cases r
  · exact hm
  · exact hi
  · change (Pi.single (4:Fin 5) 1:Fin 5 → ℕ) i ≤ m
    rw [Pi.single_apply]
    split <;> omega

theorem room_C (c:GenericField):MvPolynomial.C c ∈ room v m:=by
  apply five.mem_box.mpr
  intro r
  simp [Part23.Weights.degrees]

theorem Fits.pads (fit:Fits F v) (k:ℕ) :
    rowMap (denominator F k) ∈ room v (k+4) ∧
      ∀ i ≤ k+4,rowMap (padded F k i) ∈ room v (k+4):=by
  have hb:weightedTotalDegree ((1:Fin 5 → ℕ) ∘ Fin.castSucc) F ≤ v 0 + 1:=fit.tot
  have hj:weightedTotalDegree ((Fin.val:Fin 5 → ℕ) ∘ Fin.castSucc) F ≤ v 1 + 2:=fit.idx
  have hf:weightedTotalDegree (fifthWeight ∘ Fin.castSucc) F ≤ 0:=by
    have hw:fifthWeight ∘ Fin.castSucc = (0:Fin 4 → ℕ):=by
      funext i
      change (Pi.single (Fin.last 4) 1:Fin 5 → ℕ) i.castSucc = 0
      rw [Pi.single_apply,if_neg (Fin.castSucc_ne_last i)]
    rw [hw]
    apply Finset.sup_le
    intro a _
    simp [Finsupp.weight_eq_sum]
  have h1:= (support_bounds 1 0 (fun _ => le_rfl) (by decide)
    (fun _ => le_rfl) hb (Nat.succ_pos _)).2 k
  have h2:= (support_bounds Fin.val 1 (fun _ => le_rfl) (by decide)
    (fun i => i.isLt.le) hj (show 3 ≤ v 1+2 by have:=fit.pos 1; omega)).2 k
  have h3:= (support_bounds fifthWeight 1 (fun i => by fin_cases i <;> decide) (by decide)
    (fun i => by fin_cases i <;> decide) hf (by decide)).2 k
  have bound {P:Row 5} (ht:weightedTotalDegree 1 P ≤ 1+k*(v 0+1-1+0))
      (hi:weightedTotalDegree Fin.val P ≤ 4+k*(v 1+2-3+1))
      (hl:weightedTotalDegree fifthWeight P ≤ 1+k*(0-0+1)) :
      rowMap P ∈ room v (k+4):=by
    apply five.mem_box.mpr
    intro i
    rw [Part23.Weights.degrees,Proof04.rowMap_wt,Pi.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.add_mul]
    fin_cases i
    · have hv:=fit.pos 0
      refine ht.trans ?_
      rw [Nat.add_sub_cancel,add_zero]
      change _ ≤ k*v 0+4*v 0
      omega
    · have hv:=fit.pos 1
      rw [show v 1+2-3+1 = v 1 by omega] at hi
      exact hi.trans (show 4+k*v 1 ≤ k*v 1+4*v 1 by omega)
    · have hv:=fit.pos 2
      refine hl.trans ?_
      change 1+k*(0-0+1) ≤ k*v 2+4*v 2
      have hk:=Nat.le_mul_of_pos_right k hv
      simp only [Nat.sub_zero,zero_add,mul_one]
      omega
  exact ⟨bound h1.1 h2.1 h3.1,fun i hi =>
    bound (h1.2 i hi) (h2.2 i hi) (h3.2 i hi)⟩

/-- The physical tests W_i used at and beyond the message cutoff. -/
def testRow (F:Row 4) (i:ℕ):=rowMap (numerator F (i-4))

theorem Fits.test (fit:Fits F v) {i:ℕ} (hi:4 ≤ i):testRow F i ∈ room v i:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hi
  rw [add_comm 4 k,testRow,Nat.add_sub_cancel,← K1_13_6_2_2.padded_last]
  exact (fit.pads k).2 _ le_rfl

theorem test_zero (hf:atJet F T = 0) (hs:atJet (separant F) T ≠ 0)
    {i:ℕ} (hi:4 ≤ i) (hd:T.natDegree < i):testRow F i ∈ mark5 T:=by
  change evalGeneric5 T (rowMap (numerator F (i-4))) = 0
  rw [eval_num hf hs,Nat.sub_add_cancel hi,K1_13_6_2_2.ordinary_eq_hasse,
    Polynomial.hasseDeriv_eq_zero_of_lt_natDegree T i hd,mul_zero,map_zero,zero_mul]

theorem Fits.read (fit:Fits F v) (pos:0 < m) (small:m ≤ 133500) :
    ∃ D ∈ room v m,∃ N:Fin m → Five,(∀ i,N i ∈ room v m) ∧
      ∀ T:Polynomial Geom,atJet F T = 0 → atJet (separant F) T ≠ 0 →
        evalGeneric5 T D ≠ 0 ∧ ∀ i,evalGeneric5 T (N i) =
          evalGeneric5 T D * polyToGeneric (Polynomial.hasseDeriv i.val T):=by
  by_cases hm:m < 4
  · let j (i:Fin m):Fin 5:= ⟨i.val,by omega⟩
    refine ⟨MvPolynomial.C 1,room_C _,fun i => MvPolynomial.X (j i),
      fun i => coord_mem fit.pos i.isLt.le pos,?_⟩
    intro T _ _
    simp [evalGeneric5,jetPoint5,K1_13.jet,j]
  let k:=m-4
  have eq:k+4 = m:=by omega
  have h:=fit.pads k
  rw [eq] at h
  let z (i:Fin m):=polyToGeneric (Polynomial.C (i.val.factorial:Geom))
  refine ⟨_,h.1,fun i => MvPolynomial.C (z i)⁻¹ * rowMap (padded F k i.val),
    fun i => by
      change MvPolynomial.C (z i)⁻¹ * rowMap (padded F k i.val) ∈ room v m
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (h.2 _ i.isLt.le),?_⟩
  intro T hf hs
  have den:evalGeneric5 T (rowMap (denominator F k)) =
      polyToGeneric (atJet (separant F) T)^k:=by
    rw [denominator,map_pow,map_pow,eval_old]
  rw [den]
  refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ polyToGeneric_injective).mpr hs),?_⟩
  intro i
  have hn:z i ≠ 0:=
    (map_ne_zero_iff _ polyToGeneric_injective).mpr
      ((map_ne_zero_iff _ Polynomial.C_injective).mpr
        (K1_13_7_1.factorial_cast_ne_zero (i.isLt.trans_le (small.trans (by decide)))))
  have ci:evalGeneric5 T (MvPolynomial.C (z i)⁻¹) = (z i)⁻¹:=MvPolynomial.eval_C _
  rw [map_mul,ci,eval_padded hf hs k i.val (by omega),K1_13_6_2_2.ordinary_eq_hasse,map_mul]
  change (z i)⁻¹ * (z i * _ * _) = _
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_comm]


end
end Koala6979.Link14

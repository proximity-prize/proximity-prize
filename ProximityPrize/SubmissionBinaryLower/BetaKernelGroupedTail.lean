import ProximityPrize.SubmissionBinaryLower.GradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GradedTailRoot6407
set_option Elab.async false

open Lean Elab Command

namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedTail

open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407GradedTailRoot BCHKSSubstitutionVanish
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2500000
local notation (priority := high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval


def tailCost (T d H e s : ℕ) : ℕ :=
  (∑ l : Fin s, (s-l.val))*(e*(T+1)+H*(d+1))

/-- A separate depth and ordinate bound at every selected tail site. -/
theorem interpolate {K I : Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q) (r : I→ℕ)
    (E : Finset I) (tail : I→Polynomial K[X]) (e s : I→ℕ)
    (nonzero : ∀ i∈E,tail i≠0) (bounded : ∀ i∈E,InBox (tail i) (e i) H)
    (span : w*d≤W) (seed : q*d≤T)
    (width : ∀ i∈E,e i*s i≤d) (height : ∀ i∈E,H*s i≤T)
    (fee : Fintype.card (OrdRows r q T)+(∑ i∈E,tailCost T d H (e i) (s i)) <
      Fintype.card (Columns w q W T d)) :
    ∃ G : BiPoly (Polynomial K), G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      P64Caps.Weighted.weightedSupportDegree G w≤W ∧
      (∀ i,P64LineOrder.OrdGE G (x i) (y i) (r i)) ∧
      ∀ i∈E,∀ l<s i, (tail i)^(s i-l)∣
        (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l := by
  classical
  let C₀ := Columns w q W T d
  let R₀ := OrdRows r q T
  let L := Σ i : E, Fin (s i.val)
  let b (j : L) := s j.1.val-j.2.val
  let dh (j : L) := e j.1.val*b j
  let sh (j : L) := H*b j
  let D (j : L) := d-dh j
  let ZH (j : L) := T-sh j
  have bd (j : L) : dh j≤d := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (width j.1 j.1.property)
  have bs (j : L) : sh j≤T := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
  have completeD (j : L) : D j+dh j=d := Nat.sub_add_cancel (bd j)
  have completeH (j : L) : ZH j+sh j=T := Nat.sub_add_cancel (bs j)
  let shifted (i : I) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K](R₀→K) :=
    { toFun := fun v ⟨i,j,k,a⟩ => (((shifted i v).coeff j.val).coeff k.val).coeff a.val
      map_add' := fun u v => by funext ⟨i,j,k,a⟩; simp [coeff_add]
      map_smul' := fun a v => by funext ⟨i,j,k,l⟩; simp [Polynomial.coeff_smul] }
  let J (j : L) : (C₀→K)→ₗ[K]Polynomial K[X] :=
    ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
      ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
  let Q (j : L) := (tail j.1)^(b j)
  have qcap (j : L) : InBox (Q j) (dh j) (sh j) := by
    simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
      using box_pow (bounded j.1 j.1.property) (b j)
  have jq (j : L) (v : C₀→K) : InBox (J j v) (D j+dh j) (ZH j+sh j) := by
    rw [completeD,completeH]
    exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
  have growth (j : L) :
      (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1) + b j*(e j.1.val*(T+1)+H*(d+1)) := by
    rw [completeD,completeH]
    calc
      _ ≤ (D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1) :=
        rectangle_deficit d T (dh j) (sh j) (bd j) (bs j)
      _ = _ := by dsimp only [dh,sh]; ring
  have all := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => growth j)
  rw [Finset.sum_add_distrib] at all
  have fees : (∑ j : L,b j*(e j.1.val*(T+1)+H*(d+1))) =
      ∑ i∈E,tailCost T d H (e i) (s i) := by
    rw [Fintype.sum_sigma, ←Finset.sum_coe_sort E]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [tailCost,b,Finset.sum_mul]
  rw [fees] at all
  have sc : Fintype.card R₀+(∑ j : L,(D j+dh j+1)*(ZH j+sh j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    have fee' : Fintype.card R₀+(∑ i∈E,tailCost T d H (e i) (s i))<Fintype.card C₀ := fee
    omega
  obtain ⟨v,vne,vord,vjets⟩ := exists_interpolant_with_tail_boxes O J Q D ZH dh sh
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
  have pzero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly v,fun h => vne (poly_injective w q W T d (h.trans pzero.symm)),poly_degree v,
    (poly_solve_degrees v span).1, ?_, ?_, ?_, ?_⟩
  · intro z P hp
    exact triEval_natDegree_le_of_weighted_X_cap (poly v) z P w W hp (poly_solve_degrees v span).2
  · unfold P64Caps.Weighted.weightedSupportDegree
    apply Finset.sup_le
    intro j hj
    have hne : (poly v).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hd := (poly_solve_degrees v span).2 j ((poly v).coeff j).natDegree
      (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hne)
    omega
  · intro i
    apply order_from_rows v _ _ (hy i) seed
    intro j k l
    exact congrFun vord ⟨i,j,k,l⟩
  · intro i hi l ls
    exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩ : L)

theorem capture {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (x : I↪K) (y : I→K[X]) (G : BiPoly (Polynomial K)) (z : K) (P : K[X])
    (m boost W : ℕ) (fit tailSites forcedSites : Finset I) (forced : forcedSites⊆fit)
    (tails : I→Polynomial K[X]) (depth : I→ℕ)
    (agreement : ∀ i∈fit,P.eval (x i)=(y i).eval z)
    (ord : ∀ i, P64LineOrder.OrdGE G (x i) (y i)
      (m+(if i∈tailSites then depth i else 0)+(if i∈forcedSites then boost else 0)))
    (jets : ∀ i∈tailSites,∀ l<depth i,(tails i)^(depth i-l)∣
      (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l)
    (miss : ∀ i∈tailSites,i∉fit →
      ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
    (degree : (triEval G z P).natDegree≤W)
    (load : W<m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card) :
    triEval G z P=0 := by
  classical
  by_contra ne
  let power (i : I) := (if i∈fit then m else 0)+(if i∈tailSites then depth i else 0)+
    (if i∈forcedSites then boost else 0)
  have div (i : I) (_ : i∈(Finset.univ : Finset I)) : (X-C (x i))^(power i)∣triEval G z P := by
    by_cases h : i∈fit
    · have r := P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P _
        (ord i) (agreement i h) ne
      apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
      simpa only [power,ite_eq_left h] using r
    have hf : i∉forcedSites := fun f => h (forced f)
    by_cases t : i∈tailSites
    · rw [show power i=depth i by simp [power,h,hf,t]]
      exact root_of_shifted_tail G (x i) z (y i) P (tails i) (depth i) (miss i t h) (jets i t)
    · simp only [power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
  have cap := (B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ x x.injective
    (triEval G z P) ne power div).trans degree
  have tall : (∑ i : I,power i)=m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card := by
    simp only [power,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  exact (not_le_of_gt load) (tall ▸ cap)


end ProximityPrize.SubmissionBinaryLower.B6407GroupedTail

import ProximityPrize.SubmissionBinaryLower.GradedTailBox6407
import ProximityPrize.SubmissionBinaryLower.GradedTailRoot6407
import ProximityPrize.SubmissionBinaryLower.P64C6Weights
set_option Elab.async false

-- merged module GradedTailSource6407
section Merged_GradedTailSource6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailSource

open Polynomial B6401ContactKerD B6401ResLineOrd BCHKSSubstitutionVanish
open B6407GradedTailBox (Box InBox)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X

abbrev Columns (w q W T d : ℕ) :=
  Σ j : Fin (d+1), Box (W-w*j.val) (T-q*j.val)

theorem column_count (w q W T d : ℕ) :
    Fintype.card (Columns w q W T d)=
      ∑ j∈Finset.range (d+1),(W-w*j+1)*(T-q*j+1) := by
  simp only [Columns,Fintype.card_sigma,Box,Fintype.card_prod,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun j => (W-w*j+1)*(T-q*j+1)) (d+1)

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def poly {w q W T d : ℕ} (v : Columns w q W T d→K) : BiPoly (Polynomial K) :=
  ∑ j : Fin (d+1),monomial j.val (B6407GradedTailBox.decode
    (D:=W-w*j.val) (H:=T-q*j.val) (fun i => v ⟨j,i⟩))

private theorem poly_coeff {w q W T d : ℕ} (v : Columns w q W T d→K) (j : Fin (d+1)) :
    (poly v).coeff j.val=B6407GradedTailBox.decode (fun i => v ⟨j,i⟩) := by
  classical
  unfold poly
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    have n : i.val≠j.val := fun e => ne (Fin.ext e)
    simp [coeff_monomial,Finsupp.single_apply,n]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem poly_injective (w q W T d : ℕ) : Function.Injective (poly (K:=K) (w:=w) (q:=q) (W:=W) (T:=T) (d:=d)) := by
  intro a b eq
  funext ⟨j,i⟩
  have e := congrArg (fun p : BiPoly (Polynomial K) => p.coeff j.val) eq
  rw [poly_coeff,poly_coeff] at e
  exact congrFun (B6407GradedTailBox.decode_injective _ _ e) i

theorem poly_degree {w q W T d : ℕ} (v : Columns w q W T d→K) : (poly v).natDegree≤d := by
  unfold poly
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)

theorem poly_solve_degrees {w q W T d : ℕ} (v : Columns w q W T d→K) (spatial : w*d≤W) :
    (∀ y x,(((poly v).coeff y).coeff x).natDegree≤T) ∧
      (∀ y x,((poly v).coeff y).coeff x≠0 → x+w*y≤W) := by
  have small (y x : ℕ) (h : y≤d) :
      ((poly v).coeff y).natDegree≤W-w*y ∧ (((poly v).coeff y).coeff x).natDegree≤T-q*y := by
    let j : Fin (d+1) := ⟨y,by omega⟩
    have cap := B6407GradedTailBox.decode_box (D:=W-w*j.val) (H:=T-q*j.val) (fun i => v ⟨j,i⟩)
    rw [←poly_coeff v j] at cap
    exact ⟨cap.1,cap.2 x⟩
  have large (y : ℕ) (h : d<y) : (poly v).coeff y=0 :=
    coeff_eq_zero_of_natDegree_lt ((poly_degree v).trans_lt h)
  constructor
  · intro y x
    rcases le_or_gt y d with h | h
    · exact (small y x h).2.trans (Nat.sub_le ..)
    · simp [large y h]
  · intro y x ne
    have h : y≤d := by by_contra r; exact ne (by simp [large y (by omega)])
    have weight : w*y≤W := (Nat.mul_le_mul_left w h).trans spatial
    have hd := (le_natDegree_of_ne_zero ne).trans (small y x h).1
    omega

noncomputable def polyLinear (w q W T d : ℕ) :
    (Columns w q W T d→K)→ₗ[K]BiPoly (Polynomial K) where
  toFun := poly
  map_add' a b := by
    simp only [poly,B6407GradedTailBox.decode,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [poly,B6407GradedTailBox.decode,Pi.smul_apply,Finset.smul_sum,smul_monomial,RingHom.id_apply]

private theorem shift_spatial_seed {D H : ℕ} (p : Polynomial K[X]) (b : InBox p D H) (x : K) (i : ℕ) :
    ((p.comp (X+C (C x))).coeff i).natDegree≤H := by
  change ((taylor (C x) p).coeff i).natDegree≤H
  rw [p.as_sum_range,map_sum,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
  rw [←map_pow]
  have r : (C (x^(j-i)) * (j.choose i : K[X])).natDegree=0 := by
    rw [←map_natCast (Polynomial.C : K→+*K[X]),←C_mul,natDegree_C]
  exact natDegree_mul_le.trans (by rw [r,add_zero]; exact b.2 j)

private theorem shift_term_seed {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T) (j : Fin (d+1)) (l i : ℕ) :
    (((lineShiftHom x y) (monomial j.val (B6407GradedTailBox.decode
      (D:=W-w*j.val) (H:=T-q*j.val) (fun k => v ⟨j,k⟩)))).coeff l |>.coeff i).natDegree≤T-q*l := by
  let g := B6407GradedTailBox.decode (D:=W-w*j.val) (H:=T-q*j.val) (fun k => v ⟨j,k⟩)
  have h : InBox g (W-w*j.val) (T-q*j.val) := B6407GradedTailBox.decode_box _
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,lineShiftHom_C,lineShiftHom_X,coeff_C_mul,coeff_X_add_C_pow]
  have cchoose (a : ℕ) : (a : Polynomial K[X])=C (C (a:K)) := by
    rw [map_natCast,map_natCast]
  rw [cchoose,←map_pow,←C_mul,coeff_mul_C]
  by_cases high : j.val<l
  · rw [Nat.choose_eq_zero_of_lt high]
    simp
  have le := shift_spatial_seed g h x i
  have ye : (y^(j.val-l)*(C (j.val.choose l:K))).natDegree≤(j.val-l)*q := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
  apply natDegree_mul_le.trans
  have jcap : q*j.val≤T := (Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp j.isLt)).trans seed
  have sub := Nat.add_le_add le ye
  have eq : (T-q*j.val)+(j.val-l)*q=T-q*l := by
    rw [mul_comm (j.val-l),Nat.mul_sub_left_distrib]
    have h := Nat.mul_le_mul_left q (Nat.le_of_not_gt high)
    omega
  exact sub.trans eq.le

theorem shifted_seed_cap {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T) (l i : ℕ) :
    ((((P64LineOrder.lineShift (poly v) x y).coeff l).coeff i)).natDegree≤T-q*l := by
  rw [←lineShiftHom_apply,poly,map_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ (fun j _ => shift_term_seed v x y hy seed j l i)

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailSource

end Merged_GradedTailSource6407

-- merged module GradedTailInterpolation6407
section Merged_GradedTailInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailInterpolation

open Polynomial B6401ContactKerD B6407GradedTailSource
open B6407GradedTailBox (InBox box_pow exists_interpolant_with_tail_boxes rectangle_deficit)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X

abbrev OrdRows {I : Type*} (r : I→ℕ) (q T : ℕ) :=
  Σ i : I, Σ j : Fin (r i), Fin (r i-j.val) × Fin (T-q*j.val+1)

theorem ord_row_count {I : Type*} [Fintype I] (r : I→ℕ) (q T : ℕ) :
    Fintype.card (OrdRows r q T)=∑ i,∑ j∈Finset.range (r i),(r i-j)*(T-q*j+1) := by
  simp only [OrdRows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  exact Fin.sum_univ_eq_sum_range (fun j => (r i-j)*(T-q*j+1)) (r i)

private theorem coeff_swap {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

variable {K : Type*} [Field K] [CharP K 2]

private theorem shifted_degree {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) : (P64LineOrder.lineShift (poly v) x y).natDegree≤d := by
  change (((taylor (C y) (poly v)).map (Polynomial.compRingHom (X+C (C x))))).natDegree≤d
  apply natDegree_map_le.trans
  rw [natDegree_taylor]
  exact poly_degree v

theorem jet_box {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (hseed : q*d≤T) (l : ℕ) :
    InBox ((Polynomial.Bivariate.swap (P64LineOrder.lineShift (poly v) x y)).coeff l) d T := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_swap,coeff_eq_zero_of_natDegree_lt ((shifted_degree v x y).trans_lt hj),coeff_zero]
  · intro j
    rw [coeff_swap]
    exact (shifted_seed_cap v x y hy hseed j l).trans (Nat.sub_le _ _)

noncomputable def swappedShift (x : K) (y : K[X]) :
    BiPoly (Polynomial K)→ₗ[K]BiPoly (Polynomial K) :=
  ((Polynomial.Bivariate.swap (R:=Polynomial K)).toLinearMap.restrictScalars K).comp
    (P64C6Flat.lineShiftLM x y)

theorem order_from_rows {w q W T d r : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T)
    (zero : ∀ (j : Fin r) (i : Fin (r-j.val)) (a : Fin (T-q*j.val+1)),
      (((P64LineOrder.lineShift (poly v) x y).coeff j.val).coeff i.val).coeff a.val=0) :
    P64LineOrder.OrdGE (poly v) x y r := by
  intro i j hj
  apply Polynomial.ext
  intro a
  rw [coeff_zero]
  by_cases large : T-q*j<a
  · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap v x y hy seed j i).trans_lt large)
  · have jn : j<r := by omega
    have in' : i<r-j := by omega
    have an : a<T-q*j+1 := by omega
    exact zero ⟨j,jn⟩ ⟨i,in'⟩ ⟨a,an⟩

/-- Existence of the graded ordinary interpolant with selected tail sites.
The multiplicity function already includes the increases at exceptional
fit sites and forced sites. -/
theorem interpolate {I : Type*} [Fintype I] {w q W T d s H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q) (r : I→ℕ)
    (E : Finset I) (tail : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tail i≠0)
    (bounded : ∀ i∈E,InBox (tail i) 2 H)
    (span : w*d≤W) (seed : q*d≤T)
    (width : 2*s≤d) (height : H*s≤T)
    (fee : Fintype.card (OrdRows r q T)+E.card*(∑ l : Fin s, (s - l.val))*(2*(T+1)+H*(d+1)) <
      Fintype.card (Columns w q W T d)) :
    ∃ G : BiPoly (Polynomial K), G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      P64Caps.Weighted.weightedSupportDegree G w≤W ∧
      (∀ i,P64LineOrder.OrdGE G (x i) (y i) (r i)) ∧
      ∀ i∈E,∀ l<s, (tail i)^(s-l)∣(Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l := by
  classical
  let C₀ := Columns w q W T d
  let R₀ := OrdRows r q T
  let L := E × Fin s
  let b (j : L) := s-j.2.val
  let dh (j : L) := 2*b j
  let sh (j : L) := H*b j
  let D (j : L) := d-dh j
  let ZH (j : L) := T-sh j
  have bd (j : L) : dh j≤d := (Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans width
  have bs (j : L) : sh j≤T := (Nat.mul_le_mul_left H (Nat.sub_le ..)).trans height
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
    simpa only [Q,dh,sh,Nat.mul_comm 2,Nat.mul_comm H] using box_pow (bounded j.1 j.1.property) (b j)
  have jq (j : L) (v : C₀→K) : InBox (J j v) (D j+dh j) (ZH j+sh j) := by
    rw [completeD,completeH]
    exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
  have growth (j : L) :
      (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1) + b j*(2*(T+1)+H*(d+1)) := by
    rw [completeD,completeH]
    calc
      _ ≤ (D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1) :=
        rectangle_deficit d T (dh j) (sh j) (bd j) (bs j)
      _ = _ := by dsimp only [dh,sh]; ring
  have all := Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => growth j)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul] at all
  have sites : (∑ j : L,b j)=E.card*(∑ l : Fin s, (s - l.val)) := by
    rw [Fintype.sum_prod_type]
    simp [L,b,nsmul_eq_mul]
  rw [sites] at all
  have sc : Fintype.card R₀+(∑ j : L,(D j+dh j+1)*(ZH j+sh j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    have fee' : Fintype.card R₀+E.card*(∑ l : Fin s, (s - l.val))*(2*(T+1)+H*(d+1))<
        Fintype.card C₀ := fee
    omega
  obtain ⟨v,vne,vord,vjets⟩ := exists_interpolant_with_tail_boxes O J Q D ZH dh sh
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
  have pzero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly v,fun h => vne (poly_injective w q W T d (h.trans pzero.symm)),poly_degree v,
    (poly_solve_degrees v span).1, ?_, ?_, ?_, ?_⟩
  · intro z P hp
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap (poly v) z P w W hp (poly_solve_degrees v span).2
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
    exact vjets (⟨i,hi⟩,⟨l,ls⟩)

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailInterpolation

end Merged_GradedTailInterpolation6407

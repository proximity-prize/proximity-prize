import ProximityPrize.SubmissionBinaryLower.ScalarFibre6407
import ProximityPrize.SubmissionBinaryLower.ScalarAlphabetCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarAlphabetNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407HybridP64 (A)
open B6401FactorBound (cLiftZ)
open B6407HardScalarResidual (fits)
open B6407ScalarFibre
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sum_ind {T : Type*} (S : Finset T) (f : T→Prop) [DecidablePred f] :
    (∑ t∈S,if f t then (1:ℚ) else 0)=((S.filter f).card:ℚ) := by
  rw [←Finset.sum_filter,Finset.sum_const]
  simp [nsmul_eq_mul]

private theorem pair_identity {T VType : Type*} [DecidableEq VType] (S : Finset T)
    (val : T→VType) (V : Finset VType) (cv : ∀ a∈S,val a∈V) :
    (∑ v∈V,(((S.filter fun a => val a=v).card:ℚ))^2)=
      ∑ a∈S,∑ b∈S,if val a=val b then (1:ℚ) else 0 := by
  classical
  have mul (a b : T) (ha : a∈S) (_ : b∈S) :
      (∑ v∈V,(if val b=v then (1:ℚ) else 0)*(if val a=v then (1:ℚ) else 0)) =
        if val a=val b then 1 else 0 := by
    rw [Finset.sum_eq_single (val a)]
    · simp [eq_comm]
    · intro v _ ne
      simp [Ne.symm ne]
    · exact fun h => (h (cv a ha)).elim
  simp only [←sum_ind,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b hb => mul a b ha hb)

private theorem value_count {T VType : Type*} [DecidableEq VType] (S : Finset T)
    (val : T→VType) (V : Finset VType) (cv : ∀ a∈S,val a∈V) :
    (∑ v∈V,((S.filter fun a => val a=v).card:ℚ))=(S.card:ℚ) := by
  classical
  simp only [←sum_ind]
  rw [Finset.sum_comm]
  rw [show (S.card:ℚ)=(∑ _a∈S,(1:ℚ)) by simp [nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (val a)]
  · simp
  · intro b _ ne
    simp [Ne.symm ne]
  · exact fun z => (z (cv a ha)).elim

private theorem equal_nodes (P Q : K[X]) (p : P.natDegree≤wY) (q : Q.natDegree≤wY)
    (ne : P≠Q) :
    (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i)=Q.eval (BinaryIRSProfile.domain i)).card≤1048575 := by
  let u (i : I) := Q.eval (BinaryIRSProfile.domain i)
  have z : fits u Q=Finset.univ := by simp [fits,u]
  have e := B6407ScalarConcentration.overlap_bound u P Q p q ne
  rw [z,Finset.inter_univ] at e
  exact e

/-- The two-small-alphabet bound for a native scalar family. -/
theorem native_exceptional_count {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (S : Finset (K[X])) (size : S.card=91681)
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,A≤(fits u P).card)
    (roots : ∀ P∈S,evalContact F₀ P=0) :
    let E := Finset.univ.filter fun i : I =>
      f.k i=2 ∧ fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0
    let B := Finset.univ.filter fun i : I => f.k i=3
    E.card+3*B.card≤32012 := by
  classical
  let E := Finset.univ.filter fun i : I =>
    f.k i=2 ∧ fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0
  let B := Finset.univ.filter fun i : I => f.k i=3
  let L : ℚ := 91681
  let val (i : I) (P : K[X]) := P.eval (BinaryIRSProfile.domain i)
  let V (i : I) := insert (u i) (S.image (val i))
  let n (i : I) (y : K) : ℚ := ((S.filter fun P => val i P=y).card:ℚ)
  let x (i : I) := n i (u i)/L
  let score (i : I) := (∑ y∈V i,(n i y)^2)/L^2
  have cv (i : I) (P : K[X]) (hP : P∈S) : val i P∈V i :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
  have uy (i : I) : u i∈V i := Finset.mem_insert_self _ _
  have total (i : I) : (∑ y∈V i,n i y)=L := by
    simpa only [n,size,L,Nat.cast_ofNat] using value_count S (val i) (V i) (cv i)
  have index : Fintype.card I=2097152 := BinaryLargeGap.index_card
  have disj : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro i ie ib
    have a := (Finset.mem_filter.mp ie).2.1
    have b := (Finset.mem_filter.mp ib).2
    omega
  have mass : (1482269:ℚ)≤∑ i,x i := by
    have m (P : K[X]) (hP : P∈S) : (1482269:ℚ)≤(fits u P).card := by
      exact_mod_cast many P hP
    have sum := Finset.sum_le_sum m
    simp only [Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat] at sum
    have eq : (∑ i,n i (u i))=∑ P∈S,((fits u P).card:ℚ) := by
      simp only [n,←sum_ind]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun P _ => sum_ind Finset.univ (fun i => val i P=u i))
    change (1482269:ℚ)≤∑ i,n i (u i)/L
    rw [←Finset.sum_div,eq]
    apply (le_div_iff₀ (show 0<L by decide)).mpr
    rw [mul_comm]
    exact sum
  have cap : (∑ i,score i)≤(91680*1048575+2097152)/91681 := by
    have pairs : (∑ i,∑ y∈V i,(n i y)^2)=
        ∑ P∈S,∑ Q∈S,((Finset.univ.filter fun i : I => val i P=val i Q).card:ℚ) := by
      simp only [n,pair_identity S _ _ (cv _)]
      calc
        (∑ i : I,∑ P∈S,∑ Q∈S,if val i P=val i Q then (1:ℚ) else 0) =
          (∑ P∈S,∑ i : I,∑ Q∈S,if val i P=val i Q then (1:ℚ) else 0) := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro P _
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun Q _ => sum_ind Finset.univ _)
    have row (P : K[X]) (hP : P∈S) :
        (∑ Q∈S,((Finset.univ.filter fun i : I => val i P=val i Q).card:ℚ))≤
          2097152+91680*1048575 := by
      rw [←Finset.sum_erase_add _ _ hP]
      have rb : (∑ Q∈S.erase P,((Finset.univ.filter fun i : I => val i P=val i Q).card:ℚ))≤
          (91680:ℚ)*1048575 := by
        calc
          _ ≤ ∑ _Q∈S.erase P,(1048575:ℚ) := by
            apply Finset.sum_le_sum
            intro Q hQ
            exact_mod_cast (equal_nodes P Q (deg P hP) (deg Q (Finset.mem_of_mem_erase hQ))
              (Finset.ne_of_mem_erase hQ).symm)
          _ = _ := by
            rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hP,size]
            norm_num
      have self : ((Finset.univ.filter fun i : I => val i P=val i P).card:ℚ)=2097152 := by
        simp [index]
      rw [self]
      linarith only [rb]
    have upper := Finset.sum_le_sum row
    simp only [Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat] at upper
    change (∑ i,(∑ y∈V i,(n i y)^2)/L^2)≤_
    rw [←Finset.sum_div,pairs]
    apply (div_le_iff₀ (show 0<L^2 by decide)).mpr
    rw [show ((91680*1048575+2097152)/91681:ℚ)*L^2=91681*(2097152+91680*1048575) by norm_num [L]]
    exact upper
  have base (i : I) : (x i)^2≤score i := by
    have h := Finset.single_le_sum (f:=fun y => (n i y)^2) (fun y _ => sq_nonneg _) (uy i)
    change (n i (u i)/L)^2≤_
    rw [div_pow]
    exact div_le_div_of_nonneg_right h (sq_nonneg L)
  have exceptional (i : I) (hi : i∈E) : (x i)^2+(1-x i)^2/2≤score i := by
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨wrong,small,legal⟩ := order_two_alphabet f lift i h.1 h.2
    let D := (V i).erase (u i)
    have dc : D.card≤2 := by
      apply (Finset.card_le_card (t:=wrong) ?_).trans small
      intro y hy
      have ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      have m := (Finset.mem_insert.mp mem).resolve_left ne
      obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp m
      exact (legal P (roots P hP)).resolve_left ne
    have hd : (∑ y∈D,n i y)=L-n i (u i) := by
      have e := Finset.sum_erase_add (s:=V i) (n i) (uy i)
      change (∑ y∈D,n i y)+n i (u i)=_ at e
      rw [total] at e
      linarith only [e]
    have sq := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℚ) D (fun _ => 1) (n i)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hd] at sq
    have nr : (D.card:ℚ)≤2 := by exact_mod_cast dc
    have v := sq.trans (mul_le_mul_of_nonneg_right nr (Finset.sum_nonneg fun y _ => sq_nonneg (n i y)))
    have eq := Finset.sum_erase_add (s:=V i) (fun y => (n i y)^2) (uy i)
    change (∑ y∈D,(n i y)^2)+(n i (u i))^2=_ at eq
    change (n i (u i)/L)^2+(1-n i (u i)/L)^2/2≤(∑ y∈V i,(n i y)^2)/L^2
    rw [←eq]
    have one : (1 : ℚ)-n i (u i)/L=(L-n i (u i))/L := by field_simp [L]
    rw [one,div_pow,div_pow]
    have elim : (L-n i (u i))^2/2≤∑ y∈D,(n i y)^2 := by linarith only [v]
    rw [show (L-n i (u i))^2/L^2/2=(L-n i (u i))^2/2/L^2 by ring,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [elim]) (sq_nonneg L)
  have three (i : I) (hi : i∈B) : x i=1 := by
    have h := (Finset.mem_filter.mp hi).2
    have eq : S.filter (fun P => val i P=u i)=S := by
      ext P
      simp only [Finset.mem_filter,and_iff_left_iff_imp]
      exact fun hP => order_three_fits f lift i h P (roots P hP)
    change ((S.filter fun P => val i P=u i).card:ℚ)/L=1
    rw [eq,size]
    norm_num [L]
  exact B6407ScalarAlphabetCount.exceptional_count index E B disj x score mass cap base exceptional three

end ProximityPrize.SubmissionBinaryLower.B6407ScalarAlphabetNative

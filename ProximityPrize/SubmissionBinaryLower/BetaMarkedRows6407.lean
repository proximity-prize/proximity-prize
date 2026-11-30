import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.GradedShearFastMoments6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
set_option Elab.async false

-- merged module BetaMarkedMargin6407
section Merged_BetaMarkedMargin6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402PrimarySystem B6402MixedDegree
open B6407MixedTotal (regular)
open B6407MixedGradedShear B6407GradedShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The exact source dimension minus the row and cofactor dimensions, with
truncated widths at the actual spatial and seed degrees of the denominator. -/
noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 8500 s 1677 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 92) (fun _ => 4))
  (rhs:ℤ)-lhs

theorem surplus_at_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (d : K[X][X]) (J T : ℕ) :
    SurplusAt f d slopeCap J T (mixed q f.F) marks ↔
      0<marginAtWith f d.natDegree (seedDegree d) J T marks := by
  unfold SurplusAt marginAtWith
  simp only [sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1<wY)]

noncomputable def marginAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h : ℕ) (marks : Bool := true) : ℤ :=
  marginAtWith f tau h ordinateCap (auxSeed q) marks

theorem surplus_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (d : K[X][X]) :
    NativeSurplus f d marks ↔ 0<marginAt f d.natDegree (seedDegree d) marks :=
  surplus_at_iff_positive f d ordinateCap (auxSeed q)

theorem margin_failure {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q} {d : K[X][X]}
    (h : ¬NativeSurplus f d marks) : marginAt f d.natDegree (seedDegree d) marks≤0 :=
  le_of_not_gt (fun pos => h ((surplus_iff_positive f d).mpr pos))

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

end Merged_BetaMarkedMargin6407

-- merged module BetaMarkedRows6407
section Merged_BetaMarkedRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open B6407TotalDegree (seeds_exact feeRows)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 4953 : ℤ)*(T+1)-q*localMoment m 4953-
    ((rankKerD (m-k) 4952:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4952)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 6823 2
  let a := primaryCost q T H 6823 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 6823 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 8500 3-c)+nReg*(primaryCost q T H 8500 2-c)+
    nFin*(primaryCost q T H 6915 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 6823 2
  let a := primaryCost q T H 6823 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 6823 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 8500 3-c else 0)+
        (if i∈regular f then primaryCost q T H 8500 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 6915 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(4953+2*m)≤T+1) (c : q*(4952+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 4953 q T):ℤ)-Fintype.card (Seeds (m-k) 4952 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 4953 q T p
  have b := seeds_exact (m-k) 4952 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 25600*q≤T)
    (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 4953 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 4952 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤10269) :
      H≤T ∧ q*(4953+2*m)≤T+1 ∧ q*(4952+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 4953 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 4952 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤10269 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤106*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 4953 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 4952 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

private def tailCoefficient (J i : ℕ) := (4953+3*i+1)*(J+4954+9*i)

private theorem tail_head : (∑ i∈Finset.range 92,4*(4953+3*i+1))=1873304 := by decide +kernel
private theorem tail_spectral (J : ℕ) :
    (∑ i∈Finset.range 92,tailCoefficient J i)=468326*J+2513618342 := by
  have step (i : ℕ) : tailCoefficient J i = (4953+3*i+1)*J+tailCoefficient 0 i := by
    unfold tailCoefficient
    ring
  have scale : (∑ i∈Finset.range 92,(4953+3*i+1))=468326 := by decide +kernel
  have base : (∑ i∈Finset.range 92,tailCoefficient 0 i)=2513618342 := by decide +kernel
  calc
    _ = ∑ i∈Finset.range 92,((4953+3*i+1)*J+tailCoefficient 0 i) :=
      Finset.sum_congr rfl (fun i _ => step i)
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_mul,scale,base]

/-- The only tail rows in this plan are ninety-two degree-four remainders. -/
theorem tail_debt_at (n J T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 4953 (J+4953) T H (fun _ => 92)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 4953 (J+4953) T H (fun _ => 92) (fun _ => 4))≤
      n*(1873304*((T:ℤ)+1)+(468326*(J:ℤ)+2513618342)*H) := by
  have rr : Fintype.card (ExceptionalRows (Fin n) 4953 (J+4953) T H (fun _ => 92)) =
      n*(∑ i : Fin 92,(testBox 4953 (J+4953) T H i.val).card) := by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have cc : Fintype.card (ExceptionalColumns (Fin n) 4953 (J+4953) T H (fun _ => 92) (fun _ => 4)) =
      n*(∑ i : Fin 92,(auxBox 4953 (J+4953) T H 4 i.val).card) := by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [rr,cc]
  simp only [Nat.cast_mul,Nat.cast_sum,←mul_sub,←Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have eq (i : Fin 92) :
      (↑(testBox 4953 (J+4953) T H i.val).card:ℤ)-↑(auxBox 4953 (J+4953) T H 4 i.val).card≤
      ((4*(4953+3*i.val+1):ℕ):ℤ)*((T:ℤ)+1)+tailCoefficient J i.val*H := by
    unfold testBox auxBox tailCoefficient
    rw [card_box,card_box]
    have h : H≤T+i.val*H := ht.trans (Nat.le_add_right ..)
    have w : 4≤J+4953+5*i.val := by omega
    push_cast [Nat.cast_sub h,Nat.cast_sub w]
    nlinarith only [show (0:ℤ)≤(i:ℕ)*(H:ℤ) by positivity,show (0:ℤ)≤H by positivity]
  refine (Finset.sum_le_sum (fun i _ => eq i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,←Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => 4*(4953+3*i+1)) 92,
      Fin.sum_univ_eq_sum_range (tailCoefficient J) 92,tail_head,tail_spectral]
  push_cast
  exact le_rfl

theorem tail_debt (n T H : ℕ) (ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 4953 24853 T H (fun _ => 92)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 4953 24853 T H (fun _ => 92) (fun _ => 4))≤
      n*(1873304*((T:ℤ)+1)+11833305742*H) := by
  have h := tail_debt_at n 19900 T H ht
  rw [show (19900:ℕ)+4953=24853 by decide,
    show (468326:ℤ)*((19900:ℕ):ℤ)+2513618342=11833305742 by decide] at h
  exact h

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

end Merged_BetaMarkedRows6407

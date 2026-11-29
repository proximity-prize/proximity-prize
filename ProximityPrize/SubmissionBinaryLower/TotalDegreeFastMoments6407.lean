import ProximityPrize.SubmissionBinaryLower.TotalDegreeCount6407
import Mathlib.Algebra.BigOperators.Intervals
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

private theorem six_square_sum (n : ℕ) :
    6*(∑ i∈Finset.range (n+1),i^2)=n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith only [ih]

private theorem square_sum (n : ℕ) :
    (∑ i∈Finset.range n,i^2)=n*(n-1)*(2*n-1)/6 := by
  cases n with
  | zero => simp
  | succ n =>
    have e := six_square_sum n
    rw [Nat.add_sub_cancel]
    have a : (n+1)*n*(2*(n+1)-1)=n*(n+1)*(2*n+1) := by
      rw [show 2*(n+1)-1=2*n+1 by omega]
      ring
    rw [a,←e,Nat.mul_div_cancel_left _ (by decide)]

def rowLength (w W J k r : ℕ) : ℕ :=
  min ((J-(k+r))/2) ((W-(k*(w-1)+r*w))/(2*w))+1

def rowFirst (w W k r : ℕ) : ℕ :=
  (W-(k*(w-1)+r*w))/2+1

def fastVolumeRow (w W s J k r : ℕ) : ℕ :=
  if k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W then
    let n := rowLength w W J k r
    n*rowFirst w W k r-w*(n*(n-1)/2)
  else 0

def fastMomentRow (w W s J k r : ℕ) : ℕ :=
  if k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W then
    let n := rowLength w W J k r
    let a := rowFirst w W k r
    let posSum := n*(n-1)/2
    let sqSum := n*(n-1)*(2*n-1)/6
    (k+r)*fastVolumeRow w W s J k r+2*(a*posSum-w*sqSum)
  else 0

private theorem row_footprint (w W s J k r : ℕ) (pos : 0<w)
    (ok : k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W) (i : ℕ) :
    spatialWidth w W s J k r i=
      if i<rowLength w W J k r then rowFirst w W k r-w*i else 0 := by
  let c := k*(w-1)+r*w
  have thin : i<rowLength w W J k r ↔ k+r+2*i≤J ∧ c+2*i*w≤W := by
    unfold rowLength
    rw [Nat.lt_succ_iff,le_min_iff,
      Nat.le_div_iff_mul_le (by decide : 0<2),
      Nat.le_div_iff_mul_le (by omega : 0<2*w)]
    change i*2≤J-(k+r) ∧ i*(2*w)≤W-c ↔ _
    rw [show i*(2*w)=2*i*w by ring]
    have e := ok.2.1
    have h : c≤W := ok.2.2
    omega
  unfold spatialWidth
  dsimp only
  by_cases hit : i<rowLength w W J k r
  · have eq := thin.mp hit
    have yes : k+r≤s ∧ k+r+2*i≤J ∧ k*(w-1)+r*w+2*i*w≤W :=
      ⟨ok.1,eq.1,eq.2⟩
    rw [if_pos hit,if_pos yes]
    unfold rowFirst
    change (W-(c+2*i*w))/2+1=(W-c)/2+1-w*i
    have fact : 2*i*w=2*(w*i) := by ring
    rw [fact]
    have b := eq.2
    rw [fact] at b
    omega
  · rw [if_neg hit]
    exact if_neg fun h => hit (thin.mpr ⟨h.2.1,h.2.2⟩)

private theorem row_product_sum (w W s J k r : ℕ) (hw : 0<w)
    (ok : k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W) (f : ℕ→ℕ) :
    (∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i*f i)=
      ∑ i∈Finset.range (rowLength w W J k r),(rowFirst w W k r-w*i)*f i := by
  have le : rowLength w W J k r≤J/2+1 := by
    unfold rowLength
    have h := (min_le_left ((J-(k+r))/2) ((W-(k*(w-1)+r*w))/(2*w)))
    omega
  calc
    _ = ∑ i∈Finset.range (rowLength w W J k r),spatialWidth w W s J k r i*f i := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr le)
      intro i _ out
      have v : ¬ i<rowLength w W J k r := fun h => out (Finset.mem_range.mpr h)
      rw [row_footprint w W s J k r hw ok,if_neg v,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [row_footprint w W s J k r hw ok,if_pos (Finset.mem_range.mp hi)]

private theorem row_positive (w W J k r : ℕ) (hw : 0<w) (i : ℕ)
    (hi : i∈Finset.range (rowLength w W J k r)) : w*i≤rowFirst w W k r := by
  have d := Finset.mem_range.mp hi
  unfold rowLength at d
  have b := (Nat.lt_succ_iff.mp d).trans (min_le_right _ _)
  have b' := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp b
  rw [show i*(2*w)=2*(w*i) by ring] at b'
  unfold rowFirst
  omega

theorem fastVolumeRow_eq (w W s J k r : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i)=fastVolumeRow w W s J k r := by
  unfold fastVolumeRow
  by_cases ok : k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W
  · rw [if_pos ok]
    have h := row_product_sum w W s J k r hw ok (fun _ => 1)
    simp only [mul_one] at h
    rw [h,Finset.sum_tsub_distrib _ (fun i hi => row_positive _ _ _ _ _ hw i hi),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,Finset.sum_range_id]
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro i _
    unfold spatialWidth
    dsimp only
    exact if_neg (fun h => ok ⟨h.1,by omega,by omega⟩)

theorem fastMomentRow_eq (w W s J k r : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i*(k+r+2*i))=fastMomentRow w W s J k r := by
  unfold fastMomentRow
  by_cases ok : k+r≤s ∧ k+r≤J ∧ k*(w-1)+r*w≤W
  · rw [if_pos ok,←fastVolumeRow_eq _ _ _ _ _ _ hw]
    have e : (∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i*(k+r+2*i))=
        (k+r)*(∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i)+
        2*(∑ i∈Finset.range (J/2+1),spatialWidth w W s J k r i*i) := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,row_product_sum w W s J k r hw ok (fun i => i)]
    congr 2
    simp only [id_eq,Nat.sub_mul]
    rw [Finset.sum_tsub_distrib _ (fun i hi => Nat.mul_le_mul_right i (row_positive _ _ _ _ _ hw i hi)),
      ←Finset.mul_sum,Finset.sum_range_id]
    have ksq (i : ℕ) : w*i*i=w*(i^2) := by ring
    simp_rw [ksq,←Finset.mul_sum,square_sum]
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro i _
    have z : spatialWidth w W s J k r i=0 := by
      unfold spatialWidth
      dsimp only
      exact if_neg (fun h => ok ⟨h.1,by omega,by omega⟩)
    simp [z]

def fastVolume (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,fastVolumeRow w W s J k r

def fastMoment (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,fastMomentRow w W s J k r

theorem fastVolume_eq (w W s J : ℕ) (hw : 0<w) : volume w W s J=fastVolume w W s J := by
  unfold volume fastVolume
  simp_rw [fastVolumeRow_eq _ _ _ _ _ _ hw]

theorem fastMoment_eq (w W s J : ℕ) (hw : 0<w) : moment w W s J=fastMoment w W s J := by
  unfold moment fastMoment
  simp_rw [fastMomentRow_eq _ _ _ _ _ _ hw]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

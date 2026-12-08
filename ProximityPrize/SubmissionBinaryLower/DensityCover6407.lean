import ProximityPrize.SubmissionBinaryLower.WeightedSlot
import ProximityPrize.SubmissionBinaryLower.Binary6407T4Rows
set_option Elab.async false

-- merged module WeightedRowFive
section Merged_WeightedRowFive
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryRowFive
open BinaryWeightedMultiplicity B6402LinearCertificate B6402PriceRows
open B6407T4Rows B6407IntFarkas
set_option autoImplicit false
set_option maxHeartbeats 2000000
deriving instance DecidableEq for B6402LinearCertificate.Row

def normalize (t : ℚ) (r : SparseRow) : Row :=
  ⟨r.entries.map (fun e => (e.1,t*(e.2:ℚ)/8388608)),t*(r.rhsNum:ℚ)/(r.rhsDen:ℚ)⟩
def nativeRows := buildT4ARows (.p0 true false false false) 5242874 1048575 28 5 1 100 3 100
def base : Array Row := (nativeRows.1.map (normalize 1)) ++
  ((nativeRows.2.toList.flatMap fun r => [normalize 1 r,normalize (-1) r]).toArray)

def slab (lo hi : ℚ) : Array Row := base ++ #[⟨[(4,1)],0⟩,⟨[(22,-1)],-lo⟩,⟨[(22,1)],hi⟩]

theorem slab_valid (x : Fin 23 → ℚ) (lo hi : ℚ)
    (base_rows : ∀ r∈base.toList,lhs r x≤r.bound) (excess : x 4=0)
    (hlo : lo≤x 22) (hhi : x 22≤hi) : ∀ r∈(slab lo hi).toList,lhs r x≤r.bound := by
  intro r hr
  simp only [slab,Array.toList_append,List.mem_append] at hr
  rcases hr with h|h
  · exact base_rows r h
  · change r∈[_,_,_] at h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> rw [row_lhs] <;> norm_num [excess] <;> linarith

def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket,soundTicket t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈base.toList,lhs r x≤r.bound) → x 4=0 → l≤x 22 → x 22≤u → Funded q x

theorem join {q : ℕ} {l pivot u : ℚ} (left : Covers q l pivot) (right : Covers q pivot u) : Covers q l u := by
  intro x nn rows zero low high
  rcases le_total (x 22) pivot with middle|middle
  · exact left x nn rows zero low middle
  · exact right x nn rows zero middle high

theorem funded_leaf (t : Ticket) (q : ℕ) (valid : soundTicket t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers q t.plan.lo t.plan.hi := by
  intro x nn rows zero low high
  have supplied := slab_valid x t.plan.lo t.plan.hi rows zero low high
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

theorem checked_as (src : Array Row) (ws : Weights) {actual literal : Row} (eq : actual=literal)
    (proof : certifies 23 src ws literal true=true) : certifies 23 src ws actual true=true := eq ▸ proof

end ProximityPrize.SubmissionBinaryLower.BinaryRowFive

end Merged_WeightedRowFive

-- merged module LargeGapCover
section Merged_LargeGapCover
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open BinaryWeightedMultiplicity B6402LinearCertificate B6402PriceRows
open B6402EndpointBudget

set_option autoImplicit false

def profileBase : Array Row := #[
  ⟨[(0,-1),(5,1)],0⟩, ⟨[(1,-1),(6,1)],0⟩, ⟨[(2,-1),(7,1)],0⟩, ⟨[(3,-1),(8,1)],0⟩,
  ⟨[(5,-1),(6,-1),(7,-1),(8,-1)],-1482269/2097152⟩,
  ⟨[(5,-1),(6,1),(7,3),(8,5),(22,-1048575/2097152)],-1069546/2097152⟩,
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩, ⟨[(0,-1),(1,-1),(2,-1),(3,-1)],-1⟩]

def profileBase2 : Array Row := #[
  ⟨[(0,-1),(5,1)],0⟩, ⟨[(1,-1),(6,1)],0⟩, ⟨[(2,-1),(7,1)],0⟩, ⟨[(3,-1),(8,1)],0⟩,
  ⟨[(5,-1),(6,-1),(7,-1),(8,-1)],-1482269/2097152⟩,
  ⟨[(5,-1),(6,1),(7,3),(8,5),(22,-1048575/2097152)],-1075574/2097152⟩,
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩, ⟨[(0,-1),(1,-1),(2,-1),(3,-1)],-1⟩]

def slab (lo hi : ℚ) : Array Row :=
  profileBase ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩]

def slab1b (lo hi : ℚ) : Array Row :=
  profileBase ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩, ⟨[(0,-1),(1,-1)],-2/5⟩]

def slab2 (lo hi : ℚ) : Array Row :=
  profileBase2 ++ #[⟨[(22,-1)],-lo⟩, ⟨[(22,1)],hi⟩]

def maxGap (p : Plan) : ℕ := p.WFhi - 1048574 + 2097152

def band1Budget (q : ℕ) : ℕ := q * 1000000000000000000
def band2Budget (q : ℕ) : ℕ := q * 1100000000000000000

def Funded (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketFor (maxGap t.plan) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded q x

theorem join {q : ℕ} {l pivot u : ℚ} (left : Covers q l pivot) (right : Covers q pivot u) :
    Covers q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf (t : Ticket) (q : ℕ) (valid : soundTicketFor (maxGap t.plan) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Funded1 (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketBand 20972 26999 (band1Budget q) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers1a (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded1 q x

theorem join1a {q : ℕ} {l pivot u : ℚ} (left : Covers1a q l pivot) (right : Covers1a q pivot u) :
    Covers1a q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf1a (t : Ticket) (q : ℕ) (valid : soundTicketBand 20972 26999 (band1Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers1a q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Covers1b (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase.toList,lhs r x≤r.bound) → 2/5≤x 0+x 1 → l≤x 22 → x 22≤u → Funded1 q x

theorem join1b {q : ℕ} {l pivot u : ℚ} (left : Covers1b q l pivot) (right : Covers1b q pivot u) :
    Covers1b q l u := by
  intro x nn rows dense low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows dense low middle
  · exact right x nn rows dense middle high

theorem funded_leaf1b (t : Ticket) (q : ℕ) (valid : soundTicketBand 20972 26999 (band1Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab1b t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab1b t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers1b q t.plan.lo t.plan.hi := by
  intro x nn rows dense low high
  have supplied (r : Row) (hr : r ∈ (slab1b t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab1b,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

def Funded2 (q : ℕ) (x : Fin 23 → ℚ) := ∃ t : Ticket, soundTicketBand 27000 (maxGap t.plan) (band2Budget q) t q=true ∧
  t.plan.lo≤x 22 ∧ x 22≤t.plan.hi ∧ holds t.plan t.d (5*q) x ∧ holds t.plan t.d ((1902:ℚ)+q) x

def Covers2 (q : ℕ) (l u : ℚ) : Prop := ∀ (x : Fin 23 → ℚ), (∀ i,0≤x i) →
  (∀ r∈profileBase2.toList,lhs r x≤r.bound) → l≤x 22 → x 22≤u → Funded2 q x

theorem join2 {q : ℕ} {l pivot u : ℚ} (left : Covers2 q l pivot) (right : Covers2 q pivot u) :
    Covers2 q l u := by
  intro x nn rows low high
  rcases le_total (x 22) pivot with middle | middle
  · exact left x nn rows low middle
  · exact right x nn rows middle high

theorem funded_leaf2 (t : Ticket) (q : ℕ) (valid : soundTicketBand 27000 (maxGap t.plan) (band2Budget q) t q=true)
    (lw uw : Weights)
    (lc : certifies 23 (slab2 t.plan.lo t.plan.hi) lw (target t.plan t.d (5*q)) true=true)
    (uc : certifies 23 (slab2 t.plan.lo t.plan.hi) uw (target t.plan t.d ((1902:ℚ)+q)) true=true) :
    Covers2 q t.plan.lo t.plan.hi := by
  intro x nn rows low high
  have supplied (r : Row) (hr : r ∈ (slab2 t.plan.lo t.plan.hi).toList) : lhs r x≤r.bound := by
    simp only [slab2,Array.toList_append,List.mem_append] at hr
    rcases hr with h | h
    · exact rows r h
    · change r∈[_,_] at h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> rw [row_lhs] <;> norm_num <;> linarith
  exact ⟨t,valid,low,high,sound _ _ _ true lc x nn supplied,sound _ _ _ true uc x nn supplied⟩

end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

end Merged_LargeGapCover

-- merged module LargeGapLabels
section Merged_LargeGapLabels
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open BinaryWeightedMultiplicity B6402OrderProfile B6402ResidualGap B6402MixedDegree
open B6402LinearCertificate B6402PriceRows
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def fittedCount (k : I → ℕ) (S : Finset I) (j : ℕ) : ℕ :=
  (S.filter fun i => min (k i) 3=j).card

theorem weighted_partition (k : I → ℕ) (S : Finset I) (v : ℕ → ℤ) :
    (∑ i∈S, v (min (k i) 3)) =
      (fittedCount k S 0:ℤ)*v 0+(fittedCount k S 1:ℤ)*v 1+
      (fittedCount k S 2:ℤ)*v 2+(fittedCount k S 3:ℤ)*v 3 := by
  have atom (j : ℕ) : (∑ i∈S, if min (k i) 3=j then v j else 0) =
      (fittedCount k S j:ℤ)*v j := by
    rw [←Finset.sum_filter]
    simp [fittedCount]
  rw [←atom 0,←atom 1,←atom 2,←atom 3,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : min (k i) 3=0 ∨ min (k i) 3=1 ∨ min (k i) 3=2 ∨ min (k i) 3=3 := by
    have := min_le_right (k i) 3
    omega
  rcases h with h | h | h | h <;> simp [h]

theorem index_card : Fintype.card I=N := by
  rw [BinaryIRSProfile.card_index]
  rfl

def profileOf (sites fitted : ℕ → ℕ) (W : ℕ) (j : Fin 23) : ℚ :=
  if j.val < 4 then (sites j.val:ℚ)/N
  else if 5 ≤ j.val ∧ j.val ≤ 8 then (fitted (j.val-5):ℚ)/N
  else if j.val = 22 then (W:ℚ)/wY else 0

noncomputable def profile (k : I → ℕ) (S : Finset I) (W : ℕ) : Fin 23 → ℚ :=
  profileOf (count k) (fittedCount k S) W

private theorem valid_rows (sites fitted : ℕ → ℕ) (W : ℕ) (size : ℕ)
    (sub : ∀ j : ℕ, (fitted j:ℚ) ≤ sites j) (a : (1482269:ℚ)≤size)
    (b : (size:ℚ)=(fitted 0:ℚ)+fitted 1+fitted 2+fitted 3)
    (c : (2097152:ℚ)=(sites 0:ℚ)+sites 1+sites 2+sites 3)
    (h : (20972:ℚ)≤(W:ℚ)-1048574-(-(fitted 0:ℚ)+fitted 1+3*fitted 2+5*fitted 3)) :
    ∀ r∈profileBase.toList, lhs r (profileOf sites fitted W)≤r.bound := by
  intro r hr
  change r∈[_,_,_,_,_,_,_,_] at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [row_lhs] <;> norm_num [profileOf,N,wY] <;>
    linarith only [sub 0,sub 1,sub 2,sub 3,a,b,c,h]

private theorem valid_rows2 (sites fitted : ℕ → ℕ) (W : ℕ) (size : ℕ)
    (sub : ∀ j : ℕ, (fitted j:ℚ) ≤ sites j) (a : (1482269:ℚ)≤size)
    (b : (size:ℚ)=(fitted 0:ℚ)+fitted 1+fitted 2+fitted 3)
    (c : (2097152:ℚ)=(sites 0:ℚ)+sites 1+sites 2+sites 3)
    (h : (27000:ℚ)≤(W:ℚ)-1048574-(-(fitted 0:ℚ)+fitted 1+3*fitted 2+5*fitted 3)) :
    ∀ r∈profileBase2.toList, lhs r (profileOf sites fitted W)≤r.bound := by
  intro r hr
  change r∈[_,_,_,_,_,_,_,_] at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [row_lhs] <;> norm_num [profileOf,N,wY] <;>
    linarith only [sub 0,sub 1,sub 2,sub 3,a,b,c,h]

theorem valid_profile (k : I → ℕ) (S : Finset I) (W : ℕ) (many : A≤S.card)
    (gap : 20972≤(W:ℤ)-(wY-1:ℕ)-∑ i∈S,charge (k i)) :
    ∀ r∈profileBase.toList, lhs r (profile k S W)≤r.bound := by
  have sub (j : ℕ) : (fittedCount k S j:ℚ)≤count k j := by
    apply Nat.cast_le.mpr
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have localMass : (S.card:ℤ)=(fittedCount k S 0:ℤ)+fittedCount k S 1+
      fittedCount k S 2+fittedCount k S 3 := by
    simpa using weighted_partition k S (fun _ => 1)
  have globalMass : (N:ℤ)=(count k 0:ℤ)+count k 1+count k 2+count k 3 := by
    have h := weighted_partition k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,index_card,nsmul_eq_mul,mul_one] at h
    exact h
  have chargeSum :
      (∑ i∈S,charge (k i)) = -(fittedCount k S 0:ℤ)+fittedCount k S 1+
      3*fittedCount k S 2+5*fittedCount k S 3 := by
    simpa [charge,mul_comm] using weighted_partition k S (fun j => 2*(j:ℤ)-1)
  have a : (A:ℚ)≤S.card := by exact_mod_cast many
  have b : (S.card:ℚ)=(fittedCount k S 0:ℚ)+fittedCount k S 1+
      fittedCount k S 2+fittedCount k S 3 := by exact_mod_cast localMass
  have c : (N:ℚ)=(count k 0:ℚ)+count k 1+count k 2+count k 3 := by exact_mod_cast globalMass
  rw [chargeSum] at gap
  have h : (20972:ℚ)≤(W:ℚ)-(wY-1:ℕ)-
      (-(fittedCount k S 0:ℚ)+fittedCount k S 1+3*fittedCount k S 2+5*fittedCount k S 3) := by
    exact_mod_cast gap
  change (1482269:ℚ)≤_ at a
  change (2097152:ℚ)=_ at c
  change (20972:ℚ)≤(W:ℚ)-1048574-_ at h
  exact valid_rows (count k) (fittedCount k S) W S.card sub a b c h

theorem valid_profile2 (k : I → ℕ) (S : Finset I) (W : ℕ) (many : A≤S.card)
    (gap : 27000≤(W:ℤ)-(wY-1:ℕ)-∑ i∈S,charge (k i)) :
    ∀ r∈profileBase2.toList, lhs r (profile k S W)≤r.bound := by
  have sub (j : ℕ) : (fittedCount k S j:ℚ)≤count k j := by
    apply Nat.cast_le.mpr
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have localMass : (S.card:ℤ)=(fittedCount k S 0:ℤ)+fittedCount k S 1+
      fittedCount k S 2+fittedCount k S 3 := by
    simpa using weighted_partition k S (fun _ => 1)
  have globalMass : (N:ℤ)=(count k 0:ℤ)+count k 1+count k 2+count k 3 := by
    have h := weighted_partition k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,index_card,nsmul_eq_mul,mul_one] at h
    exact h
  have chargeSum :
      (∑ i∈S,charge (k i)) = -(fittedCount k S 0:ℤ)+fittedCount k S 1+
      3*fittedCount k S 2+5*fittedCount k S 3 := by
    simpa [charge,mul_comm] using weighted_partition k S (fun j => 2*(j:ℤ)-1)
  have a : (A:ℚ)≤S.card := by exact_mod_cast many
  have b : (S.card:ℚ)=(fittedCount k S 0:ℚ)+fittedCount k S 1+
      fittedCount k S 2+fittedCount k S 3 := by exact_mod_cast localMass
  have c : (N:ℚ)=(count k 0:ℚ)+count k 1+count k 2+count k 3 := by exact_mod_cast globalMass
  rw [chargeSum] at gap
  have h : (27000:ℚ)≤(W:ℚ)-(wY-1:ℕ)-
      (-(fittedCount k S 0:ℚ)+fittedCount k S 1+3*fittedCount k S 2+5*fittedCount k S 3) := by
    exact_mod_cast gap
  change (1482269:ℚ)≤_ at a
  change (2097152:ℚ)=_ at c
  change (27000:ℚ)≤(W:ℚ)-1048574-_ at h
  exact valid_rows2 (count k) (fittedCount k S) W S.card sub a b c h

theorem worst_gap (k : I → ℕ) (S : Finset I) (W : ℕ) (lo : wY-1≤W) :
    (W:ℤ)-(wY-1:ℕ)-∑ i∈S,charge (k i) ≤ (W-(wY-1)+N:ℕ) := by
  have each (i : I) (_ : i∈S) : (-1:ℤ)≤charge (k i) := by unfold charge; omega
  have sum := Finset.sum_le_sum each
  have card : S.card≤N := index_card ▸ Finset.card_le_univ S
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] at sum
  push_cast [Nat.cast_sub lo]
  omega

/-- A factor's entire family of bad labels with gap at least one percent fits
within one original slot allowance. -/
def Claim : Prop := ∀ {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z)),
    S.card≤slotBudget q

theorem labels_of_large_gap_cover
    (c1 : Covers 1 (5242874/1048575) (28/5)) (c2 : Covers 2 (5242874/1048575) (28/5)) :
    Claim := by
  intro u₀ u₁ q hq f seed lo hi S P Az deg many agree onF bad gap
  classical
  have lower z (hz : z∈S) : 20972≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i) := by
    rw [B6402ProfileMatch.charge_gap]
    exact gap z hz
  by_cases empty : S.Nonempty
  · obtain ⟨z,hz⟩ := empty
    let x := profile f.k (Az z) f.WF
    have nn j : 0≤x j := by
      unfold x profile profileOf
      split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := by rfl
    have native := valid_profile f.k (Az z) f.WF (many z hz) (lower z hz)
    have cv : Covers q (5242874/1048575) (28/5) := by rcases hq with rfl | rfl; exact c1; exact c2
    obtain ⟨t,fin,l,r,low,high⟩ := cv x nn native (by rwa [cval]) (by rwa [cval])
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _
      simp only [j.isLt, ite_true]
    have cweight : x 22*wY=f.WF := by
      rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    have Hlo := B6402MixedDegree.quartic_lower q f.F f.quartic
    have Hhi : mixed q f.F≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
    have tc : t.plan.hi * wY ≤ t.plan.WFhi := by
      simp only [soundTicketFor,soundTicketBand,Bool.and_eq_true,decide_eq_true_eq] at fin
      exact fin.1.2.2.2.2.2.1
    have wf : f.WF≤t.plan.WFhi := by
      have e := (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg wY)).trans tc
      rw [cweight] at e
      exact_mod_cast e
    apply labels_of_ticket_for (maxGap t.plan) hq f x counts cweight _ rfl Hlo Hhi t fin l r low high
      S P Az deg many agree onF bad lower
    intro a ha
    refine (worst_gap f.k (Az a) f.WF f.lower).trans ?_
    apply Int.ofNat_le.mpr
    change f.WF-(wY-1)+N≤t.plan.WFhi-(wY-1)+N
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]
    exact Nat.zero_le _

theorem labels_of_band1a_cover
    (c1 : Covers1a 1 (5242874/1048575) (5512000/1048575))
    (c2 : Covers1a 2 (5242874/1048575) (5512000/1048575))
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤5512000/1048575)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,20972≤G_val f.WF f.k (Az z))
    (gapHi : ∀ z∈S,G_val f.WF f.k (Az z)≤26999) :
    S.card≤band1Budget q := by
  classical
  have lower z (hz : z∈S) : (20972:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i) := by
    rw [B6402ProfileMatch.charge_gap]; exact gapLo z hz
  have upper z (hz : z∈S) : (f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i)≤(26999:ℕ) := by
    rw [B6402ProfileMatch.charge_gap]; exact gapHi z hz
  by_cases empty : S.Nonempty
  · obtain ⟨z,hz⟩ := empty
    let x := profile f.k (Az z) f.WF
    have nn j : 0≤x j := by unfold x profile profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have native := valid_profile f.k (Az z) f.WF (many z hz) (lower z hz)
    have cv : Covers1a q (5242874/1048575) (5512000/1048575) := by rcases hq with rfl | rfl; exact c1; exact c2
    obtain ⟨t,fin,l,r,low,high⟩ := cv x nn native (by rwa [cval]) (by rwa [cval])
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt, ite_true]
    have cweight : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    have Hlo := B6402MixedDegree.quartic_lower q f.F f.quartic
    have Hhi : mixed q f.F≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
    exact labels_of_ticket_band 20972 26999 (band1Budget q) hq f x counts cweight _ rfl Hlo Hhi t fin l r low high
      S P Az deg many agree onF bad lower upper
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; exact Nat.zero_le _

theorem labels_of_band1b_cover
    (c1 : Covers1b 1 (5512000/1048575) (28/5))
    (c2 : Covers1b 2 (5512000/1048575) (28/5))
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5512000:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (dense : 2*N≤5*(count f.k 0+count f.k 1))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,20972≤G_val f.WF f.k (Az z))
    (gapHi : ∀ z∈S,G_val f.WF f.k (Az z)≤26999) :
    S.card≤band1Budget q := by
  classical
  have lower z (hz : z∈S) : (20972:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i) := by
    rw [B6402ProfileMatch.charge_gap]; exact gapLo z hz
  have upper z (hz : z∈S) : (f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i)≤(26999:ℕ) := by
    rw [B6402ProfileMatch.charge_gap]; exact gapHi z hz
  by_cases empty : S.Nonempty
  · obtain ⟨z,hz⟩ := empty
    let x := profile f.k (Az z) f.WF
    have nn j : 0≤x j := by unfold x profile profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have native := valid_profile f.k (Az z) f.WF (many z hz) (lower z hz)
    have denseQ : (2/5:ℚ)≤x 0+x 1 := by
      have dq : (2*(N:ℚ))≤5*((count f.k 0:ℚ)+(count f.k 1:ℚ)) := by exact_mod_cast dense
      change (2/5:ℚ)≤(count f.k 0:ℚ)/N+(count f.k 1:ℚ)/N
      have hN : (0:ℚ)<N := by norm_num [N]
      rw [←add_div,le_div_iff₀ hN]; linarith
    have cv : Covers1b q (5512000/1048575) (28/5) := by rcases hq with rfl | rfl; exact c1; exact c2
    obtain ⟨t,fin,l,r,low,high⟩ := cv x nn native denseQ (by rwa [cval]) (by rwa [cval])
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt, ite_true]
    have cweight : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    have Hlo := B6402MixedDegree.quartic_lower q f.F f.quartic
    have Hhi : mixed q f.F≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
    exact labels_of_ticket_band 20972 26999 (band1Budget q) hq f x counts cweight _ rfl Hlo Hhi t fin l r low high
      S P Az deg many agree onF bad lower upper
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; exact Nat.zero_le _

theorem labels_of_band2_cover
    (c1 : Covers2 1 (5242874/1048575) (28/5))
    (c2 : Covers2 2 (5242874/1048575) (28/5))
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,27000≤G_val f.WF f.k (Az z)) :
    S.card≤band2Budget q := by
  classical
  have lower z (hz : z∈S) : (27000:ℤ)≤(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az z,charge (f.k i) := by
    rw [B6402ProfileMatch.charge_gap]; exact gapLo z hz
  by_cases empty : S.Nonempty
  · obtain ⟨z,hz⟩ := empty
    let x := profile f.k (Az z) f.WF
    have nn j : 0≤x j := by unfold x profile profileOf; split_ifs <;> positivity
    have cval : x 22=(f.WF:ℚ)/wY := rfl
    have native := valid_profile2 f.k (Az z) f.WF (many z hz) (lower z hz)
    have cv : Covers2 q (5242874/1048575) (28/5) := by rcases hq with rfl | rfl; exact c1; exact c2
    obtain ⟨t,fin,l,r,low,high⟩ := cv x nn native (by rwa [cval]) (by rwa [cval])
    have counts (j : Fin 4) : x ⟨j.val,by omega⟩=(count f.k j:ℚ)/N := by
      change (if j.val<4 then _ else _) = _; simp only [j.isLt, ite_true]
    have cweight : x 22*wY=f.WF := by rw [cval,div_mul_cancel₀ _ (by decide : (wY:ℚ)≠0)]
    have Hlo := B6402MixedDegree.quartic_lower q f.F f.quartic
    have Hhi : mixed q f.F≤1902+q := (at_most_input q f.F).trans (by rw [f.slope,mul_one]; omega)
    have tc : t.plan.hi * wY ≤ t.plan.WFhi := by
      simp only [soundTicketBand,Bool.and_eq_true,decide_eq_true_eq] at fin
      exact fin.1.2.2.2.2.2.1
    have wf : f.WF≤t.plan.WFhi := by
      have e := (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg wY)).trans tc
      rw [cweight] at e
      exact_mod_cast e
    apply labels_of_ticket_band 27000 (maxGap t.plan) (band2Budget q) hq f x counts cweight _ rfl Hlo Hhi t fin l r low high
      S P Az deg many agree onF bad lower
    intro a ha
    refine (worst_gap f.k (Az a) f.WF f.lower).trans ?_
    apply Int.ofNat_le.mpr
    change f.WF-(wY-1)+N≤t.plan.WFhi-(wY-1)+N
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty]; exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

end Merged_LargeGapLabels

-- merged module DensityCover6407
section Merged_DensityCover6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Density
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6402OrderProfile B6402ResidualGap B6402LinearCertificate B6402PriceRows
open BinaryWeightedMultiplicity
open BinaryLargeGap (fittedCount profile profileOf weighted_partition index_card)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 800000

local notation "I" => BinaryIRSProfile.Index

noncomputable def density (k : I → ℕ) (U : Finset I) : ℤ :=
  (fittedCount k U 1:ℤ)+2*fittedCount k U 2+4*fittedCount k U 3+count k 2+2*count k 3

def Mild (k : I → ℕ) (U : Finset I) (WF : ℕ) : Prop :=
  density k U ≤ 2*(WF:ℤ)-6*wY+2

/-- The four rows actually used by the four endpoint duals. -/
def source : Array Row := #[
  ⟨[(0,1),(1,1),(2,1),(3,1)],1⟩,
  ⟨[(22,1)],28/5⟩,
  ⟨[(5,1),(6,-1),(7,-3),(8,-5),(22,1048575/2097152)],1069545/2097152⟩,
  ⟨[(6,1),(7,2),(8,4),(2,1),(3,2),(22,-2097150/2097152)],-6291448/2097152⟩]

private theorem row_sound (s a : ℕ → ℕ) (W : ℕ)
    (mass : (2097152:ℚ)=(s 0:ℚ)+s 1+s 2+s 3)
    (bound : (W:ℚ)/1048575≤28/5)
    (gap : (W:ℚ)-1048574-(-(a 0:ℚ)+a 1+3*a 2+5*a 3)≤20971)
    (small : (a 1:ℚ)+2*a 2+4*a 3+s 2+2*s 3≤2*(W:ℚ)-6291448) :
    ∀ r∈source.toList,lhs r (profileOf s a W)≤r.bound := by
  intro r hr
  change r∈[_,_,_,_] at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    rw [row_lhs] <;> norm_num [profileOf,N,wY] <;> linarith only [mass,bound,gap,small]

theorem valid_rows (k : I → ℕ) (U : Finset I) (W : ℕ)
    (bound : (W:ℚ)/wY≤28/5) (mild : Mild k U W)
    (gap : (W:ℤ)-(wY-1:ℕ)-∑ i∈U,charge (k i)≤20971) :
    ∀ r∈source.toList,lhs r (profile k U W)≤r.bound := by
  have mass : (N:ℤ)=(count k 0:ℤ)+count k 1+count k 2+count k 3 := by
    have e := weighted_partition k Finset.univ (fun _ => 1)
    simp only [Finset.sum_const,Finset.card_univ,index_card,nsmul_eq_mul,mul_one] at e
    exact e
  have sum : (∑ i∈U,charge (k i))=-(fittedCount k U 0:ℤ)+fittedCount k U 1+
      3*fittedCount k U 2+5*fittedCount k U 3 := by
    simpa [charge,mul_comm] using weighted_partition k U (fun j => 2*(j:ℤ)-1)
  rw [sum] at gap
  apply row_sound (count k) (fittedCount k U) W
  · change (2097152:ℤ)=_ at mass
    exact_mod_cast mass
  · exact bound
  · change _-1048574-_≤_ at gap
    exact_mod_cast gap
  · unfold Mild density at mild
    rw [show 2*(W:ℤ)-6*wY+2=2*(W:ℤ)-6291448 by norm_num [wY] <;> ring] at mild
    exact_mod_cast mild

structure Suitable (q : ℕ) (t : Ticket) : Prop where
  sound : soundTicketFor 20971 t q=true
  uniform : t.d=0
  degree : t.B≤1314
  fieldRoom : t.plan.cap<2^192
  lo : t.plan.lo=5242874/1048575
  hi : t.plan.hi=28/5

def Funded (q : ℕ) : Prop :=
  ∃ (t : Ticket) (lw uw : Weights), Suitable q t ∧
    certifies 23 source lw (target t.plan t.d (5*q)) true=true ∧
    certifies 23 source uw (target t.plan t.d ((1902:ℚ)+q)) true=true

end ProximityPrize.SubmissionBinaryLower.B6407Density

end Merged_DensityCover6407

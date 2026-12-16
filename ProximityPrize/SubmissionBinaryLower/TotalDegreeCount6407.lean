import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open B6401QuotInterp B6402SeedCoordinates
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def spatialWidth (w W s J k r i : ℕ) : ℕ :=
  let charge := k*(w-1)+r*w+2*i*w
  if k+r≤ s ∧ k+r+2*i≤ J ∧ charge≤ W then (W-charge)/2+1 else 0

theorem spatialWidth_iff (w W s J k r i x : ℕ) :
    x< spatialWidth w W s J k r i ↔
      k+r≤ s ∧ k+r+2*i≤ J ∧ k*(w-1)+r*w+2*i*w+2*x≤ W := by
  unfold spatialWidth
  dsimp only
  split_ifs with h
  · obtain ⟨hs,hj,hw⟩ := h
    simp only [hs,hj,true_and]
    omega
  · constructor
    · intro
      omega
    · rintro ⟨hs,hj,hw⟩
      exact (h ⟨hs,hj,by omega⟩).elim

abbrev Book (w W s q T J : ℕ) :=
  Σ k : Fin (s+1),Σ r : Fin 2,Σ i : Fin (J/2+1),
    Fin (spatialWidth w W s J k.val r.val i.val) × Fin (T+1-q*(k.val+r.val+2*i.val))

noncomputable def bookEquiv (w W s q T J : ℕ) (hw : 0< w) :
    TotalSlots w W s q T J ≃ Book w W s q T J where
  toFun a := by
    obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩ := a
    obtain ⟨hr,hs,hw'⟩ := (mem_kerDIdxFinset_iff w W s hw k r i x).mp mem
    have hj : k+r+2*i≤ J := by change 2*i+r+k≤ J at cap; omega
    have castZ : z.val< T+1-q*(k+r+2*i) := by
      have zr := z.isLt
      change z.val< T+1-q*(2*i+r+k) at zr
      rwa [show k+r+2*i=2*i+r+k by omega]
    exact ⟨⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩,
      ⟨⟨x,(spatialWidth_iff w W s J k r i x).mpr ⟨hs,hj,hw'⟩⟩,⟨z.val,castZ⟩⟩⟩
  invFun a := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩ := a
    have hh : x< spatialWidth w W s J k r i := hx
    obtain ⟨hs,hj,hw'⟩ := (spatialWidth_iff w W s J k r i x).mp hh
    let e : KerDIdx w W s := ⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s hw _ _ _ _).mpr ⟨hr,hs,hw'⟩⟩
    have hz' : z< width q T e := by
      change z< T+1-q*(k+r+2*i) at hz
      change z< T+1-q*(2*i+r+k)
      rwa [show 2*i+r+k=k+r+2*i by omega]
    have grade' : grade e.val≤ J := by change 2*i+r+k≤ J; omega
    exact ⟨⟨e,⟨z,hz'⟩⟩,grade'⟩
  left_inv a := by
    obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩ := a
    rfl
  right_inv a := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩ := a
    rfl

def volume (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    spatialWidth w W s J k r i

def moment (w W s J : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    spatialWidth w W s J k r i*(k+r+2*i)

private theorem convert_ranges (s J : ℕ) (f : ℕ→ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

theorem totalSlots_card (w W s q T J : ℕ) (hw : 0< w) (room : q*J≤ T+1) :
    Fintype.card (TotalSlots w W s q T J)+q*moment w W s J=(T+1)*volume w W s J := by
  rw [Fintype.card_congr (bookEquiv w W s q T J hw)]
  simp only [Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  rw [convert_ranges s J (fun k r i => spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))]
  unfold moment volume
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i _
  let v := spatialWidth w W s J k r i
  by_cases vn : v=0
  · simp [v] at vn
    simp [vn]
  have g : k+r+2*i≤ J :=
    ((spatialWidth_iff w W s J k r i 0).mp (Nat.pos_of_ne_zero vn)).2.1
  have t : q*(k+r+2*i)≤ T+1 := (Nat.mul_le_mul_left _ g).trans room
  change v*(T+1-q*(k+r+2*i))+q*(v*(k+r+2*i))=(T+1)*v
  rw [show q*(v*(k+r+2*i))=v*(q*(k+r+2*i)) by ring,←mul_add,Nat.sub_add_cancel t,mul_comm]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

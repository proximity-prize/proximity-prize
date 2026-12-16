import ProximityPrize.SubmissionBinaryLower.TotalDegreeCount6407

-- Source unit MixedTotalSlotBounds6407.lean
section UnitOfMixedTotalSlotBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

theorem mixed_convert_ranges (s J : ℕ) (f : ℕ→ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

/-- A rectangular total-degree block, with the full unrounded spatial
width at each grading index. The correction is 1 for a lower bound
on twice the actual width and 2 for an upper bound. -/
def linearDimension (w W s q T J correction : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
    if k+r≤ s ∧ k+r+2*i≤ J then
      (W-(k*(w-1)+r*w+2*i*w)+correction)*(T+1-q*(k+r+2*i))
    else 0

theorem linearDimension_bounds (w W s q T J : ℕ) (hw : 0< w) (room : w*J≤ W) :
    linearDimension w W s q T J 1 ≤ 2*Fintype.card (TotalSlots w W s q T J) ∧
    2*Fintype.card (TotalSlots w W s q T J) ≤ linearDimension w W s q T J 2 := by
  classical
  have eq : Fintype.card (TotalSlots w W s q T J) =
      ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2, ∑ i ∈ Finset.range (J/2+1),
        spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)) := by
    rw [Fintype.card_congr (bookEquiv w W s q T J hw)]
    simp only [Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    exact mixed_convert_ranges s J (fun k r i => spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))
  rw [eq]
  simp only [linearDimension,Finset.mul_sum]
  have bounds (k r i : ℕ) :
      (if k+r≤ s ∧ k+r+2*i≤ J then
        (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0) ≤
          2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ∧
      2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ≤
      (if k+r≤ s ∧ k+r+2*i≤ J then
        (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0) := by
    by_cases valid : k+r≤ s ∧ k+r+2*i≤ J
    · have ht := Nat.mul_le_mul_right w valid.2
      have hk := Nat.mul_le_mul_left k (Nat.sub_le w 1)
      have hc : k*(w-1)+r*w+2*i*w≤(k+r+2*i)*w := by
        rw [add_mul,add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
      have weight : k*(w-1)+r*w+2*i*w≤ W :=
        hc.trans (ht.trans (by simpa only [Nat.mul_comm] using room))
      have on : k+r≤ s ∧ k+r+2*i≤ J ∧ k*(w-1)+r*w+2*i*w≤ W :=
        ⟨valid.1,valid.2,weight⟩
      simp only [ite_eq_left valid,spatialWidth,ite_eq_left on,←mul_assoc]
      constructor <;> apply Nat.mul_le_mul_right <;> omega
    · have neg : ¬(k+r≤ s ∧ k+r+2*i≤ J ∧ k*(w-1)+r*w+2*i*w≤ W) :=
        fun hh => valid ⟨hh.1,hh.2.1⟩
      simp [valid,spatialWidth,neg]
  constructor <;>
    apply Finset.sum_le_sum <;> intro k _ <;>
    apply Finset.sum_le_sum <;> intro r _ <;>
    apply Finset.sum_le_sum <;> intro i _
  · exact (bounds k r i).1
  · exact (bounds k r i).2

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end UnitOfMixedTotalSlotBounds6407

-- Source unit H16TotalMomentReceipts6407.lean
section UnitOfH16TotalMomentReceipts6407
set_option Elab.async false

-- merged module TotalDegreeDiagonals6407
section Merged_TotalDegreeDiagonals6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def diagonalTop (s d : ℕ) : ℕ := min s d - (if s< d ∧ (d-s)%2=1 then 1 else 0)

theorem diagonalTop_iff {s d k : ℕ} (hs : 0< s) :
    k≤ diagonalTop s d ↔ k≤ d ∧ k+(d-k)%2≤ s := by
  unfold diagonalTop
  by_cases h : s< d ∧ (d-s)%2=1
  · rw [if_pos h,min_eq_left (by omega : s≤ d)]
    constructor
    · intro hk
      omega
    · rintro ⟨hk,hr⟩
      by_contra hn
      have e : k=s := by omega
      rw [e,h.2] at hr
      omega
  · rw [if_neg h,Nat.sub_zero]
    constructor
    · intro hk
      have hk' := le_min_iff.mp hk
      by_cases e : k=s
      · subst k
        have hz : (d-s)%2=0 := by omega
        omega
      · omega
    · rintro ⟨hk,hr⟩
      exact le_min (by omega) hk

private abbrev OldBlock (s J : ℕ) :=
  { a : Fin (s+1) × Fin 2 × Fin (J/2+1) //
    a.1.val+a.2.1.val≤ s ∧ a.1.val+a.2.1.val+2*a.2.2.val≤ J }

private abbrev DiagonalBlock (s J : ℕ) := Σ d : Fin (J+1), Fin (diagonalTop s d.val+1)

def diagonalEquiv (s J : ℕ) (hs : 0< s) : OldBlock s J ≃ DiagonalBlock s J where
  toFun a := by
    let k := a.val.1.val
    let r := a.val.2.1.val
    let i := a.val.2.2.val
    let d := k+r+2*i
    obtain ⟨h₁,h₂⟩ := a.property
    change k+r≤ s at h₁
    change d≤ J at h₂
    have hr : r<2 := a.val.2.1.isLt
    have e : (d-k)%2=r := by dsimp [d]; omega
    exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((diagonalTop_iff hs).mpr ⟨by dsimp [d]; omega,e.symm ▸ h₁⟩)⟩⟩
  invFun a := by
    let d := a.1.val
    let k := a.2.val
    let r := (d-k)%2
    let i := (d-k)/2
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ a.2.isLt)
    change k≤ d ∧ k+r≤ s at hh
    have hd : d≤ J := a.1.isLt |> Nat.le_of_lt_succ
    have hr : r<2 := Nat.mod_lt _ (by decide)
    have e : k+r+2*i=d := by dsimp [r,i]; omega
    exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
  left_inv a := by
    obtain ⟨⟨k,r,i⟩,p⟩ := a
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Prod.ext
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)%2=r.val
        have := r.isLt
        omega
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)/2=i.val
        have := r.isLt
        omega
  right_inv a := by
    obtain ⟨d,k⟩ := a
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ k.isLt)
    have e : k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact (Fin.heq_ext_iff (congrArg (fun a => diagonalTop s a+1) e)).mpr rfl

theorem diagonal_sum (s J : ℕ) (hs : 0< s) (f : ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
      if k.val+r.val≤ s ∧ k.val+r.val+2*i.val≤ J then f (k.val+r.val+2*i.val) k.val else 0)=
      ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val := by
  classical
  have e := Fintype.sum_equiv (diagonalEquiv s J hs)
    (fun t : OldBlock s J => f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
    (fun t : DiagonalBlock s J => f t.1.val t.2.val)
    (fun _ => rfl)
  rw [Fintype.sum_sigma] at e
  have eq : (∑ t : OldBlock s J, f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
      ∑ t : Fin (s+1) × Fin 2 × Fin (J/2+1),
        if t.1.val+t.2.1.val≤ s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤ J
        then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun t : Fin (s+1) × Fin 2 × Fin (J/2+1) =>
        t.1.val+t.2.1.val≤ s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤ J)
      (fun t => f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
  rw [eq,Fintype.sum_prod_type] at e
  simpa only [Fintype.sum_prod_type] using e

theorem linearDimension_diagonal (w W s q T J c : ℕ) (hs : 0< s) (w' : 1≤ w) (room : w*J≤ W) :
    linearDimension w W s q T J c =
      ∑ d ∈ Finset.range (J+1),
        let a := diagonalTop s d
        ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d) := by
  classical
  let f (d k : ℕ) := (W-w*d+c+k)*(T+1-q*d)
  unfold linearDimension
  rw [← mixed_convert_ranges]
  calc
    _ = ∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
        if k.val+r.val≤ s ∧ k.val+r.val+2*i.val≤ J
        then f (k.val+r.val+2*i.val) k.val else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : k.val+r.val≤ s ∧ k.val+r.val+2*i.val≤ J
      · simp only [ite_eq_left h,f]
        -- The formula counts one spatial column for each two units of weight.
        have t : w*(k.val+r.val+2*i.val)≤ W := (Nat.mul_le_mul_left _ h.2).trans room
        have c' : w*(k.val+r.val+2*i.val) =
            k.val*(w-1)+r.val*w+2*i.val*w+k.val := by
          have h' := Nat.mul_sub_left_distrib k.val w 1
          rw [Nat.mul_one] at h'
          have hk := Nat.mul_le_mul_left k.val w'
          rw [mul_one] at hk
          rw [mul_add,mul_add,show w*k.val=k.val*w by ring,
            show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
          omega
        exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
      · simp [h]
    _ = ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val :=
      diagonal_sum s J hs f
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun d => ∑ k : Fin (diagonalTop s d+1), f d k) (J+1)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Fin.sum_univ_eq_sum_range]
      change (∑ k ∈ Finset.range (diagonalTop s d+1),(W-w*d+c+k)*(T+1-q*d))=_
      rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,Finset.sum_range_id]
      rw [Nat.add_sub_cancel,Nat.mul_comm (diagonalTop s d+1)]
      simp only [Nat.cast_id]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_TotalDegreeDiagonals6407

-- merged module MixedTotalMoments6407
section Merged_MixedTotalMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def gradeCount (s d : ℕ) : ℕ := diagonalTop s d+1

def gradeCharge (w s d : ℕ) : ℕ :=
  w*d*gradeCount s d-(diagonalTop s d)*gradeCount s d/2

def momentsAt (w s d : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  (gradeCount s d, d*gradeCount s d,gradeCharge w s d,d*gradeCharge w s d)

def moments (w s n : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  ∑ d ∈ Finset.range n,momentsAt w s d

theorem dimension_eq_moments (w W s q T J c : ℕ) (hs : 0< s) (hw : 1≤ w)
    (room : w*J≤ W) (gradeRoom : q*J≤ T+1) :
    let m := moments w s (J+1)
    linearDimension w W s q T J c + (W+c)*q*m.2.1+(T+1)*m.2.2.1 =
    (W+c)*(T+1)*m.1+q*m.2.2.2 := by
  rw [linearDimension_diagonal w W s q T J c hs hw room]
  have p1 : ((moments w s (J+1)).1) = ∑ d ∈ Finset.range (J+1), gradeCount s d := by
    exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : ((moments w s (J+1)).2.1) = ∑ d ∈ Finset.range (J+1), d*gradeCount s d := by
    exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : ((moments w s (J+1)).2.2.1) = ∑ d ∈ Finset.range (J+1), gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : ((moments w s (J+1)).2.2.2) = ∑ d ∈ Finset.range (J+1), d*gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  dsimp only
  rw [p1,p2,p3,p4]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have dj : d≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let n := gradeCount s d
  let a := diagonalTop s d
  let C := gradeCharge w s d
  have a0 : a≤ d := (diagonalTop_iff hs).mp (le_refl a) |>.1
  have n0 : a*(a+1)/2≤ w*d*n := by
    apply (Nat.div_le_self _ _).trans
    change a*n≤ w*d*n
    exact Nat.mul_le_mul_right _ (a0.trans (Nat.le_mul_of_pos_left _ hw))
  have ch : C+a*(a+1)/2=w*d*n := Nat.sub_add_cancel n0
  have cw : W-w*d+w*d=W := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans room)
  have cg : T+1-q*d+q*d=T+1 := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans gradeRoom)
  have l : (a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n := by
    change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
    rw [add_assoc,add_comm _ C,ch,mul_comm n,←add_mul,
      add_right_comm (W-w*d) c (w*d),cw]
  change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
    (W+c)*(T+1)*n+q*(d*C)
  have fact := congrArg (fun x : ℕ => x*(T+1-q*d)) l
  rw [Nat.add_mul] at fact
  have ga := congrArg (fun x : ℕ => (W+c)*n*x) cg
  have gb := congrArg (C*·) cg
  rw [Nat.mul_add] at ga gb
  ring_nf at fact ga gb ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_MixedTotalMoments6407

-- merged module H16TotalMomentReceipts6407
section Merged_H16TotalMomentReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]

private theorem chunk_520_0 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_520_256 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel

private theorem chunk_520_512 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (512+d)) = (133216, 85195580, 89333920703856, 57894210821533086) := by decide +kernel

private theorem chunk_520_768 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (768+d)) = (133248, 119323520, 125119625372800, 112807613124033280) := by decide +kernel

private theorem chunk_520_1024 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1024+d)) = (133248, 153435008, 160888078902400, 186025594278951680) := by decide +kernel

private theorem chunk_520_1280 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1280+d)) = (133248, 187546496, 196656532432000, 277557023641025280) := by decide +kernel

private theorem chunk_520_1536 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1536+d)) = (133248, 221657984, 232424985961600, 387401901210254080) := by decide +kernel

private theorem chunk_520_1792 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1792+d)) = (133248, 255769472, 268193439491200, 515560226986638080) := by decide +kernel

private theorem chunk_520_2048 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2048+d)) = (133248, 289880960, 303961893020800, 662032000970177280) := by decide +kernel

private theorem chunk_520_2304 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2304+d)) = (133248, 323992448, 339730346550400, 826817223160871680) := by decide +kernel

private theorem chunk_520_2560 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2560+d)) = (133248, 358103936, 375498800080000, 1009915893558721280) := by decide +kernel

private theorem chunk_520_2816 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2816+d)) = (133248, 392215424, 411267253609600, 1211328012163726080) := by decide +kernel

private theorem chunk_520_3072 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3072+d)) = (133248, 426326912, 447035707139200, 1431053578975886080) := by decide +kernel

private theorem chunk_520_3328 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3328+d)) = (133248, 460438400, 482804160668800, 1669092593995201280) := by decide +kernel

private theorem chunk_520_3584 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3584+d)) = (133248, 494549888, 518572614198400, 1925445057221671680) := by decide +kernel

private theorem chunk_520_3840 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3840+d)) = (133248, 528661376, 554341067728000, 2200110968655297280) := by decide +kernel

private theorem chunk_520_4096 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4096+d)) = (133248, 562772864, 590109521257600, 2493090328296078080) := by decide +kernel

private theorem chunk_520_4352 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4352+d)) = (133248, 596884352, 625877974787200, 2804383136144014080) := by decide +kernel

private theorem chunk_520_4608 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4608+d)) = (133248, 630995840, 661646428316800, 3133989392199105280) := by decide +kernel

private theorem chunk_520_4864 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4864+d)) = (133248, 665107328, 697414881846400, 3481909096461351680) := by decide +kernel

private theorem chunk_520_5120 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5120+d)) = (133248, 699218816, 733183335376000, 3848142248930753280) := by decide +kernel

private theorem chunk_520_5376 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5376+d)) = (133248, 733330304, 768951788905600, 4232688849607310080) := by decide +kernel

private theorem chunk_520_5632 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5632+d)) = (133248, 767441792, 804720242435200, 4635548898491022080) := by decide +kernel

private theorem chunk_520_5888 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5888+d)) = (133248, 801553280, 840488695964800, 5056722395581889280) := by decide +kernel

private theorem chunk_520_6144 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6144+d)) = (133248, 835664768, 876257149494400, 5496209340879911680) := by decide +kernel

private theorem chunk_520_6400 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6400+d)) = (133248, 869776256, 912025603024000, 5954009734385089280) := by decide +kernel

private theorem chunk_520_6656 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6656+d)) = (133248, 903887744, 947794056553600, 6430123576097422080) := by decide +kernel

private theorem chunk_520_6912 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6912+d)) = (133248, 937999232, 983562510083200, 6924550866016910080) := by decide +kernel

private theorem chunk_520_7168 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7168+d)) = (133248, 972110720, 1019330963612800, 7437291604143553280) := by decide +kernel

private theorem chunk_520_7424 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7424+d)) = (133248, 1006222208, 1055099417142400, 7968345790477351680) := by decide +kernel

private theorem chunk_520_7680 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7680+d)) = (133248, 1040333696, 1090867870672000, 8517713425018305280) := by decide +kernel

private theorem chunk_520_7936 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7936+d)) = (133248, 1074445184, 1126636324201600, 9085394507766414080) := by decide +kernel

private theorem chunk_520_8192 : (∑ d ∈ Finset.range 256,momentsAt 1048575 520 (8192+d)) = (133248, 1108556672, 1162404777731200, 9671389038721678080) := by decide +kernel

private theorem chunk_520_8448 : (∑ d ∈ Finset.range 153,momentsAt 1048575 520 (8448+d)) = (79637, 678825788, 711799729966240, 6067543791414081160) := by decide +kernel

private theorem prefix_520_256 : moments 1048575 520 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [moments,zero_add] using chunk_520_0

private theorem prefix_520_512 : moments 1048575 520 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 520 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_520_256,chunk_520_256]; rfl

private theorem prefix_520_768 : moments 1048575 520 768 = (264544, 129934652, 136246170756720, 75885058716806430) := by
  calc
    _ = moments 1048575 520 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_520_512,chunk_520_512]; rfl

private theorem prefix_520_1024 : moments 1048575 520 1024 = (397792, 249258172, 261365796129520, 188692671840839710) := by
  calc
    _ = moments 1048575 520 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_520_768,chunk_520_768]; rfl

private theorem prefix_520_1280 : moments 1048575 520 1280 = (531040, 402693180, 422253875031920, 374718266119791390) := by
  calc
    _ = moments 1048575 520 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_520_1024,chunk_520_1024]; rfl

private theorem prefix_520_1536 : moments 1048575 520 1536 = (664288, 590239676, 618910407463920, 652275289760816670) := by
  calc
    _ = moments 1048575 520 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_520_1280,chunk_520_1280]; rfl

private theorem prefix_520_1792 : moments 1048575 520 1792 = (797536, 811897660, 851335393425520, 1039677190971070750) := by
  calc
    _ = moments 1048575 520 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_520_1536,chunk_520_1536]; rfl

private theorem prefix_520_2048 : moments 1048575 520 2048 = (930784, 1067667132, 1119528832916720, 1555237417957708830) := by
  calc
    _ = moments 1048575 520 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_520_1792,chunk_520_1792]; rfl

private theorem prefix_520_2304 : moments 1048575 520 2304 = (1064032, 1357548092, 1423490725937520, 2217269418927886110) := by
  calc
    _ = moments 1048575 520 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_520_2048,chunk_520_2048]; rfl

private theorem prefix_520_2560 : moments 1048575 520 2560 = (1197280, 1681540540, 1763221072487920, 3044086642088757790) := by
  calc
    _ = moments 1048575 520 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_520_2304,chunk_520_2304]; rfl

private theorem prefix_520_2816 : moments 1048575 520 2816 = (1330528, 2039644476, 2138719872567920, 4054002535647479070) := by
  calc
    _ = moments 1048575 520 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_520_2560,chunk_520_2560]; rfl

private theorem prefix_520_3072 : moments 1048575 520 3072 = (1463776, 2431859900, 2549987126177520, 5265330547811205150) := by
  calc
    _ = moments 1048575 520 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_520_2816,chunk_520_2816]; rfl

private theorem prefix_520_3328 : moments 1048575 520 3328 = (1597024, 2858186812, 2997022833316720, 6696384126787091230) := by
  calc
    _ = moments 1048575 520 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_520_3072,chunk_520_3072]; rfl

private theorem prefix_520_3584 : moments 1048575 520 3584 = (1730272, 3318625212, 3479826993985520, 8365476720782292510) := by
  calc
    _ = moments 1048575 520 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_520_3328,chunk_520_3328]; rfl

private theorem prefix_520_3840 : moments 1048575 520 3840 = (1863520, 3813175100, 3998399608183920, 10290921778003964190) := by
  calc
    _ = moments 1048575 520 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_520_3584,chunk_520_3584]; rfl

private theorem prefix_520_4096 : moments 1048575 520 4096 = (1996768, 4341836476, 4552740675911920, 12491032746659261470) := by
  calc
    _ = moments 1048575 520 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_520_3840,chunk_520_3840]; rfl

private theorem prefix_520_4352 : moments 1048575 520 4352 = (2130016, 4904609340, 5142850197169520, 14984123074955339550) := by
  calc
    _ = moments 1048575 520 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_520_4096,chunk_520_4096]; rfl

private theorem prefix_520_4608 : moments 1048575 520 4608 = (2263264, 5501493692, 5768728171956720, 17788506211099353630) := by
  calc
    _ = moments 1048575 520 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_520_4352,chunk_520_4352]; rfl

private theorem prefix_520_4864 : moments 1048575 520 4864 = (2396512, 6132489532, 6430374600273520, 20922495603298458910) := by
  calc
    _ = moments 1048575 520 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_520_4608,chunk_520_4608]; rfl

private theorem prefix_520_5120 : moments 1048575 520 5120 = (2529760, 6797596860, 7127789482119920, 24404404699759810590) := by
  calc
    _ = moments 1048575 520 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_520_4864,chunk_520_4864]; rfl

private theorem prefix_520_5376 : moments 1048575 520 5376 = (2663008, 7496815676, 7860972817495920, 28252546948690563870) := by
  calc
    _ = moments 1048575 520 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_520_5120,chunk_520_5120]; rfl

private theorem prefix_520_5632 : moments 1048575 520 5632 = (2796256, 8230145980, 8629924606401520, 32485235798297873950) := by
  calc
    _ = moments 1048575 520 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_520_5376,chunk_520_5376]; rfl

private theorem prefix_520_5888 : moments 1048575 520 5888 = (2929504, 8997587772, 9434644848836720, 37120784696788896030) := by
  calc
    _ = moments 1048575 520 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_520_5632,chunk_520_5632]; rfl

private theorem prefix_520_6144 : moments 1048575 520 6144 = (3062752, 9799141052, 10275133544801520, 42177507092370785310) := by
  calc
    _ = moments 1048575 520 5888 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_520_5888,chunk_520_5888]; rfl

private theorem prefix_520_6400 : moments 1048575 520 6400 = (3196000, 10634805820, 11151390694295920, 47673716433250696990) := by
  calc
    _ = moments 1048575 520 6144 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_520_6144,chunk_520_6144]; rfl

private theorem prefix_520_6656 : moments 1048575 520 6656 = (3329248, 11504582076, 12063416297319920, 53627726167635786270) := by
  calc
    _ = moments 1048575 520 6400 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_520_6400,chunk_520_6400]; rfl

private theorem prefix_520_6912 : moments 1048575 520 6912 = (3462496, 12408469820, 13011210353873520, 60057849743733208350) := by
  calc
    _ = moments 1048575 520 6656 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_520_6656,chunk_520_6656]; rfl

private theorem prefix_520_7168 : moments 1048575 520 7168 = (3595744, 13346469052, 13994772863956720, 66982400609750118430) := by
  calc
    _ = moments 1048575 520 6912 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_520_6912,chunk_520_6912]; rfl

private theorem prefix_520_7424 : moments 1048575 520 7424 = (3728992, 14318579772, 15014103827569520, 74419692213893671710) := by
  calc
    _ = moments 1048575 520 7168 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_520_7168,chunk_520_7168]; rfl

private theorem prefix_520_7680 : moments 1048575 520 7680 = (3862240, 15324801980, 16069203244711920, 82388038004371023390) := by
  calc
    _ = moments 1048575 520 7424 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_520_7424,chunk_520_7424]; rfl

private theorem prefix_520_7936 : moments 1048575 520 7936 = (3995488, 16365135676, 17160071115383920, 90905751429389328670) := by
  calc
    _ = moments 1048575 520 7680 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_520_7680,chunk_520_7680]; rfl

private theorem prefix_520_8192 : moments 1048575 520 8192 = (4128736, 17439580860, 18286707439585520, 99991145937155742750) := by
  calc
    _ = moments 1048575 520 7936 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_520_7936,chunk_520_7936]; rfl

private theorem prefix_520_8448 : moments 1048575 520 8448 = (4261984, 18548137532, 19449112217316720, 109662534975877420830) := by
  calc
    _ = moments 1048575 520 8192 + ∑ d ∈ Finset.range 256,momentsAt 1048575 520 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_520_8192,chunk_520_8192]; rfl

theorem source_moments : moments 1048575 520 8601 = (4341621, 19226963320, 20160911947282960, 115730078767291501990) := by
  calc
    _ = moments 1048575 520 8448 + ∑ d ∈ Finset.range 153,momentsAt 1048575 520 (8448+d) := moments_add _ _ 8448 153
    _ = _ := by rw [prefix_520_8448,chunk_520_8448]; rfl

private theorem chunk_519_0 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_519_256 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (256+d)) = (98432, 39146752, 41048285905024, 16867898760961984) := by decide +kernel

private theorem chunk_519_512 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (512+d)) = (132968, 85036116, 89166710868892, 57785362158826234) := by decide +kernel

private theorem chunk_519_768 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (768+d)) = (132992, 119094400, 124879376001792, 112591124012353920) := by decide +kernel

private theorem chunk_519_1024 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1024+d)) = (132992, 153140352, 160579110120192, 185668505286003072) := by decide +kernel

private theorem chunk_519_1280 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1280+d)) = (132992, 187186304, 196278844238592, 277024150428273024) := by decide +kernel

private theorem chunk_519_1536 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1536+d)) = (132992, 221232256, 231978578356992, 386658059439163776) := by decide +kernel

private theorem chunk_519_1792 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1792+d)) = (132992, 255278208, 267678312475392, 514570232318675328) := by decide +kernel

private theorem chunk_519_2048 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2048+d)) = (132992, 289324160, 303378046593792, 660760669066807680) := by decide +kernel

private theorem chunk_519_2304 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2304+d)) = (132992, 323370112, 339077780712192, 825229369683560832) := by decide +kernel

private theorem chunk_519_2560 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2560+d)) = (132992, 357416064, 374777514830592, 1007976334168934784) := by decide +kernel

private theorem chunk_519_2816 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2816+d)) = (132992, 391462016, 410477248948992, 1209001562522929536) := by decide +kernel

private theorem chunk_519_3072 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3072+d)) = (132992, 425507968, 446176983067392, 1428305054745545088) := by decide +kernel

private theorem chunk_519_3328 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3328+d)) = (132992, 459553920, 481876717185792, 1665886810836781440) := by decide +kernel

private theorem chunk_519_3584 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3584+d)) = (132992, 493599872, 517576451304192, 1921746830796638592) := by decide +kernel

private theorem chunk_519_3840 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3840+d)) = (132992, 527645824, 553276185422592, 2195885114625116544) := by decide +kernel

private theorem chunk_519_4096 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4096+d)) = (132992, 561691776, 588975919540992, 2488301662322215296) := by decide +kernel

private theorem chunk_519_4352 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4352+d)) = (132992, 595737728, 624675653659392, 2798996473887934848) := by decide +kernel

private theorem chunk_519_4608 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4608+d)) = (132992, 629783680, 660375387777792, 3127969549322275200) := by decide +kernel

private theorem chunk_519_4864 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4864+d)) = (132992, 663829632, 696075121896192, 3475220888625236352) := by decide +kernel

private theorem chunk_519_5120 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5120+d)) = (132992, 697875584, 731774856014592, 3840750491796818304) := by decide +kernel

private theorem chunk_519_5376 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5376+d)) = (132992, 731921536, 767474590132992, 4224558358837021056) := by decide +kernel

private theorem chunk_519_5632 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5632+d)) = (132992, 765967488, 803174324251392, 4626644489745844608) := by decide +kernel

private theorem chunk_519_5888 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5888+d)) = (132992, 800013440, 838874058369792, 5047008884523288960) := by decide +kernel

private theorem chunk_519_6144 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6144+d)) = (132992, 834059392, 874573792488192, 5485651543169354112) := by decide +kernel

private theorem chunk_519_6400 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6400+d)) = (132992, 868105344, 910273526606592, 5942572465684040064) := by decide +kernel

private theorem chunk_519_6656 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6656+d)) = (132992, 902151296, 945973260724992, 6417771652067346816) := by decide +kernel

private theorem chunk_519_6912 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6912+d)) = (132992, 936197248, 981672994843392, 6911249102319274368) := by decide +kernel

private theorem chunk_519_7168 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7168+d)) = (132992, 970243200, 1017372728961792, 7423004816439822720) := by decide +kernel

private theorem chunk_519_7424 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7424+d)) = (132992, 1004289152, 1053072463080192, 7953038794428991872) := by decide +kernel

private theorem chunk_519_7680 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7680+d)) = (132992, 1038335104, 1088772197198592, 8501351036286781824) := by decide +kernel

private theorem chunk_519_7936 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7936+d)) = (132992, 1072381056, 1124471931316992, 9067941542013192576) := by decide +kernel

private theorem chunk_519_8192 : (∑ d ∈ Finset.range 256,momentsAt 1048575 519 (8192+d)) = (132992, 1106427008, 1160171665435392, 9652810311608224128) := by decide +kernel

private theorem chunk_519_8448 : (∑ d ∈ Finset.range 148,momentsAt 1048575 519 (8448+d)) = (76886, 655184086, 687009633044736, 5854500071602708146) := by decide +kernel

private theorem prefix_519_256 : moments 1048575 519 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by
  simpa only [moments,zero_add] using chunk_519_0

private theorem prefix_519_512 : moments 1048575 519 512 = (131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 519 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (256+d) := moments_add _ _ 256 256
    _ = _ := by rw [prefix_519_256,chunk_519_256]; rfl

private theorem prefix_519_768 : moments 1048575 519 768 = (264296, 129775188, 136078960921756, 75776210054099578) := by
  calc
    _ = moments 1048575 519 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (512+d) := moments_add _ _ 512 256
    _ = _ := by rw [prefix_519_512,chunk_519_512]; rfl

private theorem prefix_519_1024 : moments 1048575 519 1024 = (397288, 248869588, 260958336923548, 188367334066453498) := by
  calc
    _ = moments 1048575 519 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (768+d) := moments_add _ _ 768 256
    _ = _ := by rw [prefix_519_768,chunk_519_768]; rfl

private theorem prefix_519_1280 : moments 1048575 519 1280 = (530280, 402009940, 421537447043740, 374035839352456570) := by
  calc
    _ = moments 1048575 519 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1024+d) := moments_add _ _ 1024 256
    _ = _ := by rw [prefix_519_1024,chunk_519_1024]; rfl

private theorem prefix_519_1536 : moments 1048575 519 1536 = (663272, 589196244, 617816291282332, 651059989780729594) := by
  calc
    _ = moments 1048575 519 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1280+d) := moments_add _ _ 1280 256
    _ = _ := by rw [prefix_519_1280,chunk_519_1280]; rfl

private theorem prefix_519_1792 : moments 1048575 519 1792 = (796264, 810428500, 849794869639324, 1037718049219893370) := by
  calc
    _ = moments 1048575 519 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1536+d) := moments_add _ _ 1536 256
    _ = _ := by rw [prefix_519_1536,chunk_519_1536]; rfl

private theorem prefix_519_2048 : moments 1048575 519 2048 = (929256, 1065706708, 1117473182114716, 1552288281538568698) := by
  calc
    _ = moments 1048575 519 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (1792+d) := moments_add _ _ 1792 256
    _ = _ := by rw [prefix_519_1792,chunk_519_1792]; rfl

private theorem prefix_519_2304 : moments 1048575 519 2304 = (1062248, 1355030868, 1420851228708508, 2213048950605376378) := by
  calc
    _ = moments 1048575 519 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2048+d) := moments_add _ _ 2048 256
    _ = _ := by rw [prefix_519_2048,chunk_519_2048]; rfl

private theorem prefix_519_2560 : moments 1048575 519 2560 = (1195240, 1678400980, 1759929009420700, 3038278320288937210) := by
  calc
    _ = moments 1048575 519 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2304+d) := moments_add _ _ 2304 256
    _ = _ := by rw [prefix_519_2304,chunk_519_2304]; rfl

private theorem prefix_519_2816 : moments 1048575 519 2816 = (1328232, 2035817044, 2134706524251292, 4046254654457871994) := by
  calc
    _ = moments 1048575 519 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2560+d) := moments_add _ _ 2560 256
    _ = _ := by rw [prefix_519_2560,chunk_519_2560]; rfl

private theorem prefix_519_3072 : moments 1048575 519 3072 = (1461224, 2427279060, 2545183773200284, 5255256216980801530) := by
  calc
    _ = moments 1048575 519 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (2816+d) := moments_add _ _ 2816 256
    _ = _ := by rw [prefix_519_2816,chunk_519_2816]; rfl

private theorem prefix_519_3328 : moments 1048575 519 3328 = (1594216, 2852787028, 2991360756267676, 6683561271726346618) := by
  calc
    _ = moments 1048575 519 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3072+d) := moments_add _ _ 3072 256
    _ = _ := by rw [prefix_519_3072,chunk_519_3072]; rfl

private theorem prefix_519_3584 : moments 1048575 519 3584 = (1727208, 3312340948, 3473237473453468, 8349448082563128058) := by
  calc
    _ = moments 1048575 519 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3328+d) := moments_add _ _ 3328 256
    _ = _ := by rw [prefix_519_3328,chunk_519_3328]; rfl

private theorem prefix_519_3840 : moments 1048575 519 3840 = (1860200, 3805940820, 3990813924757660, 10271194913359766650) := by
  calc
    _ = moments 1048575 519 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3584+d) := moments_add _ _ 3584 256
    _ = _ := by rw [prefix_519_3584,chunk_519_3584]; rfl

private theorem prefix_519_4096 : moments 1048575 519 4096 = (1993192, 4333586644, 4544090110180252, 12467080027984883194) := by
  calc
    _ = moments 1048575 519 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (3840+d) := moments_add _ _ 3840 256
    _ = _ := by rw [prefix_519_3840,chunk_519_3840]; rfl

private theorem prefix_519_4352 : moments 1048575 519 4352 = (2126184, 4895278420, 5133066029721244, 14955381690307098490) := by
  calc
    _ = moments 1048575 519 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4096+d) := moments_add _ _ 4096 256
    _ = _ := by rw [prefix_519_4096,chunk_519_4096]; rfl

private theorem prefix_519_4608 : moments 1048575 519 4608 = (2259176, 5491016148, 5757741683380636, 17754378164195033338) := by
  calc
    _ = moments 1048575 519 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4352+d) := moments_add _ _ 4352 256
    _ = _ := by rw [prefix_519_4352,chunk_519_4352]; rfl

private theorem prefix_519_4864 : moments 1048575 519 4864 = (2392168, 6120799828, 6418117071158428, 20882347713517308538) := by
  calc
    _ = moments 1048575 519 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4608+d) := moments_add _ _ 4608 256
    _ = _ := by rw [prefix_519_4608,chunk_519_4608]; rfl

private theorem prefix_519_5120 : moments 1048575 519 5120 = (2525160, 6784629460, 7114192193054620, 24357568602142544890) := by
  calc
    _ = moments 1048575 519 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (4864+d) := moments_add _ _ 4864 256
    _ = _ := by rw [prefix_519_4864,chunk_519_4864]; rfl

private theorem prefix_519_5376 : moments 1048575 519 5376 = (2658152, 7482505044, 7845967049069212, 28198319093939363194) := by
  calc
    _ = moments 1048575 519 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5120+d) := moments_add _ _ 5120 256
    _ = _ := by rw [prefix_519_5120,chunk_519_5120]; rfl

private theorem prefix_519_5632 : moments 1048575 519 5632 = (2791144, 8214426580, 8613441639202204, 32422877452776384250) := by
  calc
    _ = moments 1048575 519 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5376+d) := moments_add _ _ 5376 256
    _ = _ := by rw [prefix_519_5376,chunk_519_5376]; rfl

private theorem prefix_519_5888 : moments 1048575 519 5888 = (2924136, 8980394068, 9416615963453596, 37049521942522228858) := by
  calc
    _ = moments 1048575 519 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5632+d) := moments_add _ _ 5632 256
    _ = _ := by rw [prefix_519_5632,chunk_519_5632]; rfl

private theorem prefix_519_6144 : moments 1048575 519 6144 = (3057128, 9780407508, 10255490021823388, 42096530827045517818) := by
  calc
    _ = moments 1048575 519 5888 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (5888+d) := moments_add _ _ 5888 256
    _ = _ := by rw [prefix_519_5888,chunk_519_5888]; rfl

private theorem prefix_519_6400 : moments 1048575 519 6400 = (3190120, 10614466900, 11130063814311580, 47582182370214871930) := by
  calc
    _ = moments 1048575 519 6144 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6144+d) := moments_add _ _ 6144 256
    _ = _ := by rw [prefix_519_6144,chunk_519_6144]; rfl

private theorem prefix_519_6656 : moments 1048575 519 6656 = (3323112, 11482572244, 12040337340918172, 53524754835898911994) := by
  calc
    _ = moments 1048575 519 6400 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6400+d) := moments_add _ _ 6400 256
    _ = _ := by rw [prefix_519_6400,chunk_519_6400]; rfl

private theorem prefix_519_6912 : moments 1048575 519 6912 = (3456104, 12384723540, 12986310601643164, 59942526487966258810) := by
  calc
    _ = moments 1048575 519 6656 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6656+d) := moments_add _ _ 6656 256
    _ = _ := by rw [prefix_519_6656,chunk_519_6656]; rfl

private theorem prefix_519_7168 : moments 1048575 519 7168 = (3589096, 13320920788, 13967983596486556, 66853775590285533178) := by
  calc
    _ = moments 1048575 519 6912 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (6912+d) := moments_add _ _ 6912 256
    _ = _ := by rw [prefix_519_6912,chunk_519_6912]; rfl

private theorem prefix_519_7424 : moments 1048575 519 7424 = (3722088, 14291163988, 14985356325448348, 74276780406725355898) := by
  calc
    _ = moments 1048575 519 7168 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7168+d) := moments_add _ _ 7168 256
    _ = _ := by rw [prefix_519_7168,chunk_519_7168]; rfl

private theorem prefix_519_7680 : moments 1048575 519 7680 = (3855080, 15295453140, 16038428788528540, 82229819201154347770) := by
  calc
    _ = moments 1048575 519 7424 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7424+d) := moments_add _ _ 7424 256
    _ = _ := by rw [prefix_519_7424,chunk_519_7424]; rfl

private theorem prefix_519_7936 : moments 1048575 519 7936 = (3988072, 16333788244, 17127200985727132, 90731170237441129594) := by
  calc
    _ = moments 1048575 519 7680 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7680+d) := moments_add _ _ 7680 256
    _ = _ := by rw [prefix_519_7680,chunk_519_7680]; rfl

private theorem prefix_519_8192 : moments 1048575 519 8192 = (4121064, 17406169300, 18251672917044124, 99799111779454322170) := by
  calc
    _ = moments 1048575 519 7936 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (7936+d) := moments_add _ _ 7936 256
    _ = _ := by rw [prefix_519_7936,chunk_519_7936]; rfl

private theorem prefix_519_8448 : moments 1048575 519 8448 = (4254056, 18512596308, 19411844582479516, 109451922091062546298) := by
  calc
    _ = moments 1048575 519 8192 + ∑ d ∈ Finset.range 256,momentsAt 1048575 519 (8192+d) := moments_add _ _ 8192 256
    _ = _ := by rw [prefix_519_8192,chunk_519_8192]; rfl

theorem cofactor_moments : moments 1048575 519 8596 = (4330942, 19167780394, 20098854215524252, 115306422162665254444) := by
  calc
    _ = moments 1048575 519 8448 + ∑ d ∈ Finset.range 148,momentsAt 1048575 519 (8448+d) := moments_add _ _ 8448 148
    _ = _ := by rw [prefix_519_8448,chunk_519_8448]; rfl

end ProximityPrize.SubmissionBinaryLower.B6407H16Moments

end Merged_H16TotalMomentReceipts6407
end UnitOfH16TotalMomentReceipts6407

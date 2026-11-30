import ProximityPrize.SubmissionBinaryLower.MixedTotalSlotBounds6407
set_option Elab.async false

-- merged module TotalDegreeDiagonals6407
section Merged_TotalDegreeDiagonals6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def diagonalTop (s d : ℕ) : ℕ := min s d - (if s<d ∧ (d-s)%2=1 then 1 else 0)

theorem diagonalTop_iff {s d k : ℕ} (hs : 0<s) :
    k≤diagonalTop s d ↔ k≤d ∧ k+(d-k)%2≤s := by
  unfold diagonalTop
  by_cases h : s<d ∧ (d-s)%2=1
  · rw [if_pos h,min_eq_left (by omega : s≤d)]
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
    a.1.val+a.2.1.val≤s ∧ a.1.val+a.2.1.val+2*a.2.2.val≤J }

private abbrev DiagonalBlock (s J : ℕ) := Σ d : Fin (J+1), Fin (diagonalTop s d.val+1)

def diagonalEquiv (s J : ℕ) (hs : 0<s) : OldBlock s J ≃ DiagonalBlock s J where
  toFun a := by
    let k := a.val.1.val
    let r := a.val.2.1.val
    let i := a.val.2.2.val
    let d := k+r+2*i
    obtain ⟨h₁,h₂⟩ := a.property
    change k+r≤s at h₁
    change d≤J at h₂
    have hr : r<2 := a.val.2.1.isLt
    have e : (d-k)%2=r := by dsimp [d]; omega
    exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((diagonalTop_iff hs).mpr ⟨by dsimp [d]; omega,e.symm ▸ h₁⟩)⟩⟩
  invFun a := by
    let d := a.1.val
    let k := a.2.val
    let r := (d-k)%2
    let i := (d-k)/2
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ a.2.isLt)
    change k≤d ∧ k+r≤s at hh
    have hd : d≤J := a.1.isLt |> Nat.le_of_lt_succ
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

theorem diagonal_sum (s J : ℕ) (hs : 0<s) (f : ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
      if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J then f (k.val+r.val+2*i.val) k.val else 0)=
      ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val := by
  classical
  have e := Fintype.sum_equiv (diagonalEquiv s J hs)
    (fun t : OldBlock s J => f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
    (fun t : DiagonalBlock s J => f t.1.val t.2.val)
    (fun _ => rfl)
  rw [Fintype.sum_sigma] at e
  have eq : (∑ t : OldBlock s J, f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
      ∑ t : Fin (s+1) × Fin 2 × Fin (J/2+1),
        if t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J
        then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun t : Fin (s+1) × Fin 2 × Fin (J/2+1) =>
        t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J)
      (fun t => f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
  rw [eq,Fintype.sum_prod_type] at e
  simpa only [Fintype.sum_prod_type] using e

theorem linearDimension_diagonal (w W s q T J c : ℕ) (hs : 0<s) (w' : 1≤w) (room : w*J≤W) :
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
        if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
        then f (k.val+r.val+2*i.val) k.val else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
      · simp only [ite_eq_left h,f]
        -- The formula counts one spatial column for each two units of weight.
        have t : w*(k.val+r.val+2*i.val)≤W := (Nat.mul_le_mul_left _ h.2).trans room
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

theorem dimension_eq_moments (w W s q T J c : ℕ) (hs : 0<s) (hw : 1≤w)
    (room : w*J≤W) (gradeRoom : q*J≤T+1) :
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
  have dj : d≤J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let n := gradeCount s d
  let a := diagonalTop s d
  let C := gradeCharge w s d
  have a0 : a≤d := (diagonalTop_iff hs).mp (le_refl a) |>.1
  have n0 : a*(a+1)/2≤w*d*n := by
    apply (Nat.div_le_self _ _).trans
    change a*n≤w*d*n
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
set_option maxRecDepth 6000

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b) = moments w s a + ∑ d ∈ Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]

private theorem chunk_392_0 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_392_256 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (256+d)) = (91232, 35751932, 37488565633904, 15183442443959294) := by decide +kernel

private theorem chunk_392_512 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (512+d)) = (100480, 64256896, 67378155054208, 43663688997493504) := by decide +kernel

private theorem chunk_392_768 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (768+d)) = (100480, 89979776, 94350523950208, 85066235857885952) := by decide +kernel

private theorem chunk_392_1024 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1024+d)) = (100480, 115702656, 121322892846208, 140278635593030400) := by decide +kernel

private theorem chunk_392_1280 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1280+d)) = (100480, 141425536, 148295261742208, 209300888202926848) := by decide +kernel

private theorem chunk_392_1536 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1536+d)) = (100480, 167148416, 175267630638208, 292132993687575296) := by decide +kernel

private theorem chunk_392_1792 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1792+d)) = (100480, 192871296, 202239999534208, 388774952046975744) := by decide +kernel

private theorem chunk_392_2048 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2048+d)) = (100480, 218594176, 229212368430208, 499226763281128192) := by decide +kernel

private theorem chunk_392_2304 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2304+d)) = (100480, 244317056, 256184737326208, 623488427390032640) := by decide +kernel

private theorem chunk_392_2560 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2560+d)) = (100480, 270039936, 283157106222208, 761559944373689088) := by decide +kernel

private theorem chunk_392_2816 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2816+d)) = (100480, 295762816, 310129475118208, 913441314232097536) := by decide +kernel

private theorem chunk_392_3072 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3072+d)) = (100480, 321485696, 337101844014208, 1079132536965257984) := by decide +kernel

private theorem chunk_392_3328 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3328+d)) = (100480, 347208576, 364074212910208, 1258633612573170432) := by decide +kernel

private theorem chunk_392_3584 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3584+d)) = (100480, 372931456, 391046581806208, 1451944541055834880) := by decide +kernel

private theorem chunk_392_3840 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3840+d)) = (100480, 398654336, 418018950702208, 1659065322413251328) := by decide +kernel

private theorem chunk_392_4096 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4096+d)) = (100480, 424377216, 444991319598208, 1879995956645419776) := by decide +kernel

private theorem chunk_392_4352 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4352+d)) = (100480, 450100096, 471963688494208, 2114736443752340224) := by decide +kernel

private theorem chunk_392_4608 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4608+d)) = (100480, 475822976, 498936057390208, 2363286783734012672) := by decide +kernel

private theorem chunk_392_4864 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4864+d)) = (100480, 501545856, 525908426286208, 2625646976590437120) := by decide +kernel

private theorem chunk_392_5120 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5120+d)) = (100480, 527268736, 552880795182208, 2901817022321613568) := by decide +kernel

private theorem chunk_392_5376 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5376+d)) = (100480, 552991616, 579853164078208, 3191796920927542016) := by decide +kernel

private theorem chunk_392_5632 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5632+d)) = (100480, 578714496, 606825532974208, 3495586672408222464) := by decide +kernel

private theorem chunk_392_5888 :
    (∑ d ∈ Finset.range 119,momentsAt 1048575 392 (5888+d)) = (46708, 277772476, 291265264878496, 1732212324142232212) := by decide +kernel

private theorem prefix_392_256 : moments 1048575 392 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by

  simpa only [zero_add,moments] using chunk_392_0

private theorem prefix_392_512 : moments 1048575 392 512 = (124128, 41344252, 43352529781744, 16306391578270654) := by

  calc
    _ = moments 1048575 392 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (256+d) :=
      moments_add _ _ 256 256
    _ = _ := by rw [prefix_392_256,chunk_392_256]; rfl

private theorem prefix_392_768 : moments 1048575 392 768 = (224608, 105601148, 110730684835952, 59970080575764158) := by

  calc
    _ = moments 1048575 392 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (512+d) :=
      moments_add _ _ 512 256
    _ = _ := by rw [prefix_392_512,chunk_392_512]; rfl

private theorem prefix_392_1024 : moments 1048575 392 1024 = (325088, 195580924, 205081208786160, 145036316433650110) := by

  calc
    _ = moments 1048575 392 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (768+d) :=
      moments_add _ _ 768 256
    _ = _ := by rw [prefix_392_768,chunk_392_768]; rfl

private theorem prefix_392_1280 : moments 1048575 392 1280 = (425568, 311283580, 326404101632368, 285314952026680510) := by

  calc
    _ = moments 1048575 392 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1024+d) :=
      moments_add _ _ 1024 256
    _ = _ := by rw [prefix_392_1024,chunk_392_1024]; rfl

private theorem prefix_392_1536 : moments 1048575 392 1536 = (526048, 452709116, 474699363374576, 494615840229607358) := by

  calc
    _ = moments 1048575 392 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1280+d) :=
      moments_add _ _ 1280 256
    _ = _ := by rw [prefix_392_1280,chunk_392_1280]; rfl

private theorem prefix_392_1792 : moments 1048575 392 1792 = (626528, 619857532, 649966994012784, 786748833917182654) := by

  calc
    _ = moments 1048575 392 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1536+d) :=
      moments_add _ _ 1536 256
    _ = _ := by rw [prefix_392_1536,chunk_392_1536]; rfl

private theorem prefix_392_2048 : moments 1048575 392 2048 = (727008, 812728828, 852206993546992, 1175523785964158398) := by

  calc
    _ = moments 1048575 392 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (1792+d) :=
      moments_add _ _ 1792 256
    _ = _ := by rw [prefix_392_1792,chunk_392_1792]; rfl

private theorem prefix_392_2304 : moments 1048575 392 2304 = (827488, 1031323004, 1081419361977200, 1674750549245286590) := by

  calc
    _ = moments 1048575 392 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2048+d) :=
      moments_add _ _ 2048 256
    _ = _ := by rw [prefix_392_2048,chunk_392_2048]; rfl

private theorem prefix_392_2560 : moments 1048575 392 2560 = (927968, 1275640060, 1337604099303408, 2298238976635319230) := by

  calc
    _ = moments 1048575 392 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2304+d) :=
      moments_add _ _ 2304 256
    _ = _ := by rw [prefix_392_2304,chunk_392_2304]; rfl

private theorem prefix_392_2816 : moments 1048575 392 2816 = (1028448, 1545679996, 1620761205525616, 3059798921009008318) := by

  calc
    _ = moments 1048575 392 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2560+d) :=
      moments_add _ _ 2560 256
    _ = _ := by rw [prefix_392_2560,chunk_392_2560]; rfl

private theorem prefix_392_3072 : moments 1048575 392 3072 = (1128928, 1841442812, 1930890680643824, 3973240235241105854) := by

  calc
    _ = moments 1048575 392 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (2816+d) :=
      moments_add _ _ 2816 256
    _ = _ := by rw [prefix_392_2816,chunk_392_2816]; rfl

private theorem prefix_392_3328 : moments 1048575 392 3328 = (1229408, 2162928508, 2267992524658032, 5052372772206363838) := by

  calc
    _ = moments 1048575 392 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3072+d) :=
      moments_add _ _ 3072 256
    _ = _ := by rw [prefix_392_3072,chunk_392_3072]; rfl

private theorem prefix_392_3584 : moments 1048575 392 3584 = (1329888, 2510137084, 2632066737568240, 6311006384779534270) := by

  calc
    _ = moments 1048575 392 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3328+d) :=
      moments_add _ _ 3328 256
    _ = _ := by rw [prefix_392_3328,chunk_392_3328]; rfl

private theorem prefix_392_3840 : moments 1048575 392 3840 = (1430368, 2883068540, 3023113319374448, 7762950925835369150) := by

  calc
    _ = moments 1048575 392 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3584+d) :=
      moments_add _ _ 3584 256
    _ = _ := by rw [prefix_392_3584,chunk_392_3584]; rfl

private theorem prefix_392_4096 : moments 1048575 392 4096 = (1530848, 3281722876, 3441132270076656, 9422016248248620478) := by

  calc
    _ = moments 1048575 392 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (3840+d) :=
      moments_add _ _ 3840 256
    _ = _ := by rw [prefix_392_3840,chunk_392_3840]; rfl

private theorem prefix_392_4352 : moments 1048575 392 4352 = (1631328, 3706100092, 3886123589674864, 11302012204894040254) := by

  calc
    _ = moments 1048575 392 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4096+d) :=
      moments_add _ _ 4096 256
    _ = _ := by rw [prefix_392_4096,chunk_392_4096]; rfl

private theorem prefix_392_4608 : moments 1048575 392 4608 = (1731808, 4156200188, 4358087278169072, 13416748648646380478) := by

  calc
    _ = moments 1048575 392 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4352+d) :=
      moments_add _ _ 4352 256
    _ = _ := by rw [prefix_392_4352,chunk_392_4352]; rfl

private theorem prefix_392_4864 : moments 1048575 392 4864 = (1832288, 4632023164, 4857023335559280, 15780035432380393150) := by

  calc
    _ = moments 1048575 392 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4608+d) :=
      moments_add _ _ 4608 256
    _ = _ := by rw [prefix_392_4608,chunk_392_4608]; rfl

private theorem prefix_392_5120 : moments 1048575 392 5120 = (1932768, 5133569020, 5382931761845488, 18405682408970830270) := by

  calc
    _ = moments 1048575 392 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (4864+d) :=
      moments_add _ _ 4864 256
    _ = _ := by rw [prefix_392_4864,chunk_392_4864]; rfl

private theorem prefix_392_5376 : moments 1048575 392 5376 = (2033248, 5660837756, 5935812557027696, 21307499431292443838) := by

  calc
    _ = moments 1048575 392 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5120+d) :=
      moments_add _ _ 5120 256
    _ = _ := by rw [prefix_392_5120,chunk_392_5120]; rfl

private theorem prefix_392_5632 : moments 1048575 392 5632 = (2133728, 6213829372, 6515665721105904, 24499296352219985854) := by

  calc
    _ = moments 1048575 392 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5376+d) :=
      moments_add _ _ 5376 256
    _ = _ := by rw [prefix_392_5376,chunk_392_5376]; rfl

private theorem prefix_392_5888 : moments 1048575 392 5888 = (2234208, 6792543868, 7122491254080112, 27994883024628208318) := by

  calc
    _ = moments 1048575 392 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 392 (5632+d) :=
      moments_add _ _ 5632 256
    _ = _ := by rw [prefix_392_5632,chunk_392_5632]; rfl

theorem source_moments : moments 1048575 392 6007 = (2280916, 7070316344, 7413756518958608, 29727095348770440530) := by

  calc
    _ = moments 1048575 392 5888 + ∑ d ∈ Finset.range 119,momentsAt 1048575 392 (5888+d) :=
      moments_add _ _ 5888 119
    _ = _ := by rw [prefix_392_5888,chunk_392_5888]; rfl

private theorem chunk_391_0 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (0+d)) = (32896, 5592320, 5863964147840, 1122949134311360) := by decide +kernel

private theorem chunk_391_256 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (256+d)) = (91112, 35697812, 37431816801884, 15157697767861274) := by decide +kernel

private theorem chunk_391_512 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (512+d)) = (100224, 64093312, 67206625061632, 43552615407610240) := by decide +kernel

private theorem chunk_391_768 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (768+d)) = (100224, 89750656, 94110274546432, 84849746716879232) := by decide +kernel

private theorem chunk_391_1024 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1024+d)) = (100224, 115408000, 121013924031232, 139921546562365824) := by decide +kernel

private theorem chunk_391_1280 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1280+d)) = (100224, 141065344, 147917573516032, 208768014944070016) := by decide +kernel

private theorem chunk_391_1536 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1536+d)) = (100224, 166722688, 174821223000832, 291389151861991808) := by decide +kernel

private theorem chunk_391_1792 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1792+d)) = (100224, 192380032, 201724872485632, 387784957316131200) := by decide +kernel

private theorem chunk_391_2048 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2048+d)) = (100224, 218037376, 228628521970432, 497955431306488192) := by decide +kernel

private theorem chunk_391_2304 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2304+d)) = (100224, 243694720, 255532171455232, 621900573833062784) := by decide +kernel

private theorem chunk_391_2560 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2560+d)) = (100224, 269352064, 282435820940032, 759620384895854976) := by decide +kernel

private theorem chunk_391_2816 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2816+d)) = (100224, 295009408, 309339470424832, 911114864494864768) := by decide +kernel

private theorem chunk_391_3072 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3072+d)) = (100224, 320666752, 336243119909632, 1076384012630092160) := by decide +kernel

private theorem chunk_391_3328 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3328+d)) = (100224, 346324096, 363146769394432, 1255427829301537152) := by decide +kernel

private theorem chunk_391_3584 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3584+d)) = (100224, 371981440, 390050418879232, 1448246314509199744) := by decide +kernel

private theorem chunk_391_3840 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3840+d)) = (100224, 397638784, 416954068364032, 1654839468253079936) := by decide +kernel

private theorem chunk_391_4096 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4096+d)) = (100224, 423296128, 443857717848832, 1875207290533177728) := by decide +kernel

private theorem chunk_391_4352 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4352+d)) = (100224, 448953472, 470761367333632, 2109349781349493120) := by decide +kernel

private theorem chunk_391_4608 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4608+d)) = (100224, 474610816, 497665016818432, 2357266940702026112) := by decide +kernel

private theorem chunk_391_4864 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4864+d)) = (100224, 500268160, 524568666303232, 2618958768590776704) := by decide +kernel

private theorem chunk_391_5120 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5120+d)) = (100224, 525925504, 551472315788032, 2894425265015744896) := by decide +kernel

private theorem chunk_391_5376 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5376+d)) = (100224, 551582848, 578375965272832, 3183666429976930688) := by decide +kernel

private theorem chunk_391_5632 :
    (∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5632+d)) = (100224, 577240192, 605279614757632, 3486682263474334080) := by decide +kernel

private theorem chunk_391_5888 :
    (∑ d ∈ Finset.range 114,momentsAt 1048575 391 (5888+d)) = (44631, 265309008, 278196384349383, 1653789263776468500) := by decide +kernel

private theorem prefix_391_256 : moments 1048575 391 256 = (32896, 5592320, 5863964147840, 1122949134311360) := by

  simpa only [zero_add,moments] using chunk_391_0

private theorem prefix_391_512 : moments 1048575 391 512 = (124008, 41290132, 43295780949724, 16280646902172634) := by

  calc
    _ = moments 1048575 391 256 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (256+d) :=
      moments_add _ _ 256 256
    _ = _ := by rw [prefix_391_256,chunk_391_256]; rfl

private theorem prefix_391_768 : moments 1048575 391 768 = (224232, 105383444, 110502406011356, 59833262309782874) := by

  calc
    _ = moments 1048575 391 512 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (512+d) :=
      moments_add _ _ 512 256
    _ = _ := by rw [prefix_391_512,chunk_391_512]; rfl

private theorem prefix_391_1024 : moments 1048575 391 1024 = (324456, 195134100, 204612680557788, 144683009026662106) := by

  calc
    _ = moments 1048575 391 768 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (768+d) :=
      moments_add _ _ 768 256
    _ = _ := by rw [prefix_391_768,chunk_391_768]; rfl

private theorem prefix_391_1280 : moments 1048575 391 1280 = (424680, 310542100, 325626604589020, 284604555589027930) := by

  calc
    _ = moments 1048575 391 1024 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1024+d) :=
      moments_add _ _ 1024 256
    _ = _ := by rw [prefix_391_1024,chunk_391_1024]; rfl

private theorem prefix_391_1536 : moments 1048575 391 1536 = (524904, 451607444, 473544178105052, 493372570533097946) := by

  calc
    _ = moments 1048575 391 1280 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1280+d) :=
      moments_add _ _ 1280 256
    _ = _ := by rw [prefix_391_1280,chunk_391_1280]; rfl

private theorem prefix_391_1792 : moments 1048575 391 1792 = (625128, 618330132, 648365401105884, 784761722395089754) := by

  calc
    _ = moments 1048575 391 1536 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1536+d) :=
      moments_add _ _ 1536 256
    _ = _ := by rw [prefix_391_1536,chunk_391_1536]; rfl

private theorem prefix_391_2048 : moments 1048575 391 2048 = (725352, 810710164, 850090273591516, 1172546679711220954) := by

  calc
    _ = moments 1048575 391 1792 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (1792+d) :=
      moments_add _ _ 1792 256
    _ = _ := by rw [prefix_391_1792,chunk_391_1792]; rfl

private theorem prefix_391_2304 : moments 1048575 391 2304 = (825576, 1028747540, 1078718795561948, 1670502111017709146) := by

  calc
    _ = moments 1048575 391 2048 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2048+d) :=
      moments_add _ _ 2048 256
    _ = _ := by rw [prefix_391_2048,chunk_391_2048]; rfl

private theorem prefix_391_2560 : moments 1048575 391 2560 = (925800, 1272442260, 1334250967017180, 2292402684850771930) := by

  calc
    _ = moments 1048575 391 2304 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2304+d) :=
      moments_add _ _ 2304 256
    _ = _ := by rw [prefix_391_2304,chunk_391_2304]; rfl

private theorem prefix_391_2816 : moments 1048575 391 2816 = (1026024, 1541794324, 1616686787957212, 3052023069746626906) := by

  calc
    _ = moments 1048575 391 2560 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2560+d) :=
      moments_add _ _ 2560 256
    _ = _ := by rw [prefix_391_2560,chunk_391_2560]; rfl

private theorem prefix_391_3072 : moments 1048575 391 3072 = (1126248, 1836803732, 1926026258382044, 3963137934241491674) := by

  calc
    _ = moments 1048575 391 2816 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (2816+d) :=
      moments_add _ _ 2816 256
    _ = _ := by rw [prefix_391_2816,chunk_391_2816]; rfl

private theorem prefix_391_3328 : moments 1048575 391 3328 = (1226472, 2157470484, 2262269378291676, 5039521946871583834) := by

  calc
    _ = moments 1048575 391 3072 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3072+d) :=
      moments_add _ _ 3072 256
    _ = _ := by rw [prefix_391_3072,chunk_391_3072]; rfl

private theorem prefix_391_3584 : moments 1048575 391 3584 = (1326696, 2503794580, 2625416147686108, 6294949776173120986) := by

  calc
    _ = moments 1048575 391 3328 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3328+d) :=
      moments_add _ _ 3328 256
    _ = _ := by rw [prefix_391_3328,chunk_391_3328]; rfl

private theorem prefix_391_3840 : moments 1048575 391 3840 = (1426920, 2875776020, 3015466566565340, 7743196090682320730) := by

  calc
    _ = moments 1048575 391 3584 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3584+d) :=
      moments_add _ _ 3584 256
    _ = _ := by rw [prefix_391_3584,chunk_391_3584]; rfl

private theorem prefix_391_4096 : moments 1048575 391 4096 = (1527144, 3273414804, 3432420634929372, 9398035558935400666) := by

  calc
    _ = moments 1048575 391 3840 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (3840+d) :=
      moments_add _ _ 3840 256
    _ = _ := by rw [prefix_391_3840,chunk_391_3840]; rfl

private theorem prefix_391_4352 : moments 1048575 391 4352 = (1627368, 3696710932, 3876278352778204, 11273242849468578394) := by

  calc
    _ = moments 1048575 391 4096 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4096+d) :=
      moments_add _ _ 4096 256
    _ = _ := by rw [prefix_391_4096,chunk_391_4096]; rfl

private theorem prefix_391_4608 : moments 1048575 391 4608 = (1727592, 4145664404, 4347039720111836, 13382592630818071514) := by

  calc
    _ = moments 1048575 391 4352 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4352+d) :=
      moments_add _ _ 4352 256
    _ = _ := by rw [prefix_391_4352,chunk_391_4352]; rfl

private theorem prefix_391_4864 : moments 1048575 391 4864 = (1827816, 4620275220, 4844704736930268, 15739859571520097626) := by

  calc
    _ = moments 1048575 391 4608 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4608+d) :=
      moments_add _ _ 4608 256
    _ = _ := by rw [prefix_391_4608,chunk_391_4608]; rfl

private theorem prefix_391_5120 : moments 1048575 391 5120 = (1928040, 5120543380, 5369273403233500, 18358818340110874330) := by

  calc
    _ = moments 1048575 391 4864 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (4864+d) :=
      moments_add _ _ 4864 256
    _ = _ := by rw [prefix_391_4864,chunk_391_4864]; rfl

private theorem prefix_391_5376 : moments 1048575 391 5376 = (2028264, 5646468884, 5920745719021532, 21253243605126619226) := by

  calc
    _ = moments 1048575 391 5120 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5120+d) :=
      moments_add _ _ 5120 256
    _ = _ := by rw [prefix_391_5120,chunk_391_5120]; rfl

private theorem prefix_391_5632 : moments 1048575 391 5632 = (2128488, 6198051732, 6499121684294364, 24436910035103549914) := by

  calc
    _ = moments 1048575 391 5376 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5376+d) :=
      moments_add _ _ 5376 256
    _ = _ := by rw [prefix_391_5376,chunk_391_5376]; rfl

private theorem prefix_391_5888 : moments 1048575 391 5888 = (2228712, 6775291924, 7104401299051996, 27923592298577883994) := by

  calc
    _ = moments 1048575 391 5632 + ∑ d ∈ Finset.range 256,momentsAt 1048575 391 (5632+d) :=
      moments_add _ _ 5632 256
    _ = _ := by rw [prefix_391_5632,chunk_391_5632]; rfl

theorem cofactor_moments : moments 1048575 391 6002 = (2273343, 7040600932, 7382597683401379, 29577381562354352494) := by

  calc
    _ = moments 1048575 391 5888 + ∑ d ∈ Finset.range 114,momentsAt 1048575 391 (5888+d) :=
      moments_add _ _ 5888 114
    _ = _ := by rw [prefix_391_5888,chunk_391_5888]; rfl

end ProximityPrize.SubmissionBinaryLower.B6407H16Moments

end Merged_H16TotalMomentReceipts6407

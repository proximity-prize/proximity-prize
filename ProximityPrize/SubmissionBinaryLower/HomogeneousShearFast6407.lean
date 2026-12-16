import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
set_option Elab.async false

-- merged module HomogeneousShearSlots6407
section Merged_HomogeneousShearSlots6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open B6401QuotInterp
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def flatCharge (w t J : ℕ) (e : ℕ×ℕ×ℕ×ℕ) : ℕ :=
  e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*cut J (grade e)

abbrev FlatSlots (w W s J t : ℕ) :=
  {e : KerDIdx w W s // 2*e.val.2.2.1+e.val.2.1≤ J ∧ flatCharge w t J e.val≤ W}

private theorem flatten_charge (w t J d k r i x : ℕ)
    (gd : k+(2*i+r)=d-cut J d) :
    flatCharge w t J (k+cut J d,r,i,x) =
      k*(w-1)+r*w+2*i*w+2*x+tax w t J d := by
  have dt : k+cut J d+(2*i+r)=d := by unfold cut at *; omega
  simp only [flatCharge,grade,dt,tax]
  ring

private theorem sigma_raw_ext {w W s J t : ℕ} {x y : ShearSlots w W s J t}
    (d : x.1.val=y.1.val) (e : x.2.val.val=y.2.val.val) : x=y := by
  obtain ⟨u,x⟩ := x
  obtain ⟨v,y⟩ := y
  have eq : u=v := Fin.ext d
  subst v
  exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))

noncomputable def flatSlotsEquiv (w W s J t : ℕ) (hw : 1< w) :
    ShearSlots w W s J t ≃ FlatSlots w W s J t where
  toFun z := by
    obtain ⟨d,e⟩ := z
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩ := e
    obtain ⟨gd,tw,ss⟩ := h
    change k+(2*i+r)=d.val-cut J d.val at gd
    have ord : 2*i+r≤ J := by unfold cut at *; omega
    obtain ⟨rr,ks,kw⟩ := (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
    have affine := flatten_charge w t J d.val k r i x gd
    have weight : flatCharge w t J (k+cut J d.val,r,i,x)≤ W := by omega
    refine ⟨⟨(k+cut J d.val,r,i,x),?_⟩,ord,weight⟩
    apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
    refine ⟨rr,by omega,?_⟩
    simpa only [flatCharge] using (show (k+cut J d.val)*(w-1)+r*w+2*i*w+2*x≤ W by
      have expanded := weight
      unfold flatCharge at expanded
      dsimp only at expanded
      omega)
  invFun z := by
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩ := z
    change flatCharge w t J (k,r,i,x)≤ W at weight
    let d := k+(2*i+r)
    let ell := cut J d
    change 2*i+r≤ J at ord
    have ek : ell≤ k := by unfold ell cut d; omega
    have dd : k-ell+(2*i+r)=d-cut J d := by
      change _=d-ell
      omega
    obtain ⟨rr,ks,kw⟩ := (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
    have dw : d≤ W := by
      have hk := Nat.mul_le_mul_left k (show 1≤ w-1 by omega)
      have hr := Nat.mul_le_mul_left r (show 1≤ w by omega)
      have hi := Nat.mul_le_mul_left (2*i) (show 1≤ w by omega)
      simp only [Nat.mul_one] at *
      change k+(2*i+r)≤ W
      omega
    have affine := flatten_charge w t J d (k-ell) r i x dd
    have ex : k-ell+cut J d=k := Nat.sub_add_cancel ek
    rw [ex] at affine
    have tw : tax w t J d≤ W := by omega
    have ss : cut J d≤ s := ek.trans (by omega)
    have mm : (k-ell,r,i,x)∈kerDIdxFinset w (W-tax w t J d) (s-cut J d) := by
      apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
      refine ⟨rr,?_,?_⟩
      · change k-ell+r≤ s-ell
        omega
      · omega
    exact ⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
  left_inv z := by
    obtain ⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩ := z
    have e : k+cut J d+(2*i+r)=d := by
      change k+(2*i+r)=d-cut J d at gd
      unfold cut at *
      omega
    apply sigma_raw_ext
    · exact e
    · change (k+cut J d-cut J (k+cut J d+(2*i+r)),r,i,x)=(k,r,i,x)
      rw [e,Nat.add_sub_cancel]
  right_inv z := by
    obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩ := z
    apply Subtype.ext
    apply Subtype.ext
    change (k-cut J (k+(2*i+r))+cut J (k+(2*i+r)),r,i,x)=(k,r,i,x)
    have ek : cut J (k+(2*i+r))≤ k := by
      change 2*i+r≤ J at ord
      unfold cut
      omega
    rw [Nat.sub_add_cancel ek]

theorem flatSlots_card (w W s J t : ℕ) (hw : 1< w) :
    Fintype.card (ShearSlots w W s J t)=Fintype.card (FlatSlots w W s J t) :=
  Fintype.card_congr (flatSlotsEquiv w W s J t hw)

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearSlots6407

-- merged module HomogeneousShearCount6407
section Merged_HomogeneousShearCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def flatWidth (w W s J t k r i : ℕ) : ℕ :=
  if k+r≤ s ∧ 2*i+r≤ J ∧ flatCharge w t J (k,r,i,0)≤ W then
    (W-flatCharge w t J (k,r,i,0))/2+1
  else 0

theorem flatWidth_iff (w W s J t k r i x : ℕ) :
    x< flatWidth w W s J t k r i ↔
      k+r≤ s ∧ 2*i+r≤ J ∧ flatCharge w t J (k,r,i,x)≤ W := by
  have e : flatCharge w t J (k,r,i,x)=flatCharge w t J (k,r,i,0)+2*x := by
    simp [flatCharge,grade]
    omega
  rw [e]
  unfold flatWidth
  split_ifs with h
  · obtain ⟨hs,hj,hw⟩ := h
    simp only [hs,hj,true_and]
    omega
  · constructor
    · intro hx
      omega
    · rintro ⟨hs,hj,hw⟩
      exact (h ⟨hs,hj,by omega⟩).elim

abbrev NestedSlots (w W s J t : ℕ) :=
  Σ k : Fin (s+1),Σ r : Fin 2,Σ i : Fin (J/2+1),
    Fin (flatWidth w W s J t k.val r.val i.val)

noncomputable def flatToNested (w W s J t : ℕ) (hw : 1< w) :
    FlatSlots w W s J t ≃ NestedSlots w W s J t where
  toFun e := by
    obtain ⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩ := e
    change 2*i+r≤ J at hj
    obtain ⟨rr,kr,_⟩ := (mem_kerDIdxFinset_iff w W s (by omega) k r i x).mp p
    exact ⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
      ⟨x,(flatWidth_iff w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
  invFun e := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩ := e
    have h : x< flatWidth w W s J t k r i := hx
    obtain ⟨kr,hj,hw'⟩ := (flatWidth_iff w W s J t k r i x).mp h
    have base : k*(w-1)+r*w+2*i*w+2*x≤ W := by
      unfold flatCharge at hw'
      dsimp only at hw'
      omega
    exact ⟨⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s (by omega) k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
  left_inv := by
    rintro ⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
    rfl

def shearCount (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    flatWidth w W s J t k r i

theorem shearCount_card (w W s J t : ℕ) (hw : 1< w) :
    Fintype.card (ShearSlots w W s J t)=shearCount w W s J t := by
  rw [flatSlots_card w W s J t hw,Fintype.card_congr (flatToNested w W s J t hw)]
  simp only [NestedSlots,Fintype.card_sigma,Fintype.card_fin,shearCount]
  have inner (k r : ℕ) : (∑ i : Fin (J/2+1),flatWidth w W s J t k r i.val)=
      ∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => flatWidth w W s J t k r i) (J/2+1)
  have mid (k : ℕ) : (∑ r : Fin 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r.val i)=
      ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i :=
    Fin.sum_univ_eq_sum_range (fun r : ℕ =>
      ∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i) (s+1)

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCount6407

-- merged module HomogeneousShearMonotone6407
section Merged_HomogeneousShearMonotone6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

def evenCount (z : ℤ) : ℤ := max 0 (z/2+1)

private theorem evenCount_pair_step (u v L : ℤ) (h : v< u) (L0 : 0≤ L) :
    evenCount (u-L-1)+evenCount v≤ evenCount u+evenCount (v-L) := by
  unfold evenCount
  simp only [max_def]
  split <;> split <;> split <;> split <;> omega


theorem flatWidth_anti (w W s J k r i : ℕ) {t t' : ℕ} (le : t≤ t') :
    flatWidth w W s J t' k r i≤ flatWidth w W s J t k r i := by
  have m := Nat.mul_le_mul_right (cut J (grade (k,r,i,0))) le
  have hh : flatCharge w t J (k,r,i,0)≤ flatCharge w t' J (k,r,i,0) := by
    unfold flatCharge
    exact Nat.add_le_add_left m _
  unfold flatWidth
  split_ifs <;> omega

private theorem width_evenCount (w W s J t k r i : ℕ)
    (ks : k+r≤ s) (js : 2*i+r≤ J) :
    ((flatWidth w W s J t k r i : ℕ):ℤ)=
      evenCount ((W:ℤ)-flatCharge w t J (k,r,i,0)) := by
  simp only [flatWidth,ks,js,true_and,evenCount]
  by_cases h : flatCharge w t J (k,r,i,0)≤ W
  · rw [if_pos h]
    simp only [Nat.cast_add,Nat.cast_one,Int.natCast_ediv,Nat.cast_ofNat,Int.ofNat_sub h]
    omega
  · rw [if_neg h,Nat.cast_zero]
    omega

theorem flatWidth_pair_step (w W WF s J t k r i : ℕ)
    (hw : 1≤ w) (hW : WF≤ W) (hs : 1≤ s) (hJ : 4≤ J) (bound : t+5*w≤ WF) :
    flatWidth w W s J (t+1) (k+1) r (i+2)+flatWidth w (W-WF) (s-1) (J-4) t k r i≤
      flatWidth w W s J t (k+1) r (i+2)+flatWidth w (W-WF) (s-1) (J-4) (t+1) k r i := by
  by_cases valid : k+r≤ s-1 ∧ 2*i+r≤ J-4
  · have ks : k+1+r≤ s := by omega
    have js : 2*(i+2)+r≤ J := by omega
    rw [←Int.ofNat_le]
    simp only [Nat.cast_add,width_evenCount _ _ _ _ _ _ _ _ ks js,
      width_evenCount _ _ _ _ _ _ _ _ valid.1 valid.2]
    let C := k*(w-1)+r*w+2*i*w
    let d := grade (k,r,i,0)
    let ell := cut (J-4) d
    let ell' := cut J (grade (k+1,r,i+2,0))
    have dadd : grade (k+1,r,i+2,0)=d+5 := by unfold d grade; dsimp only; omega
    have affC (q : ℕ) : flatCharge w q (J-4) (k,r,i,0)=C+q*ell := by
      simp [C,ell,d,flatCharge]
    have affS (q : ℕ) : flatCharge w q J (k+1,r,i+2,0)=C+(5*w-1)+q*ell' := by
      have e : 5*w-1=(w-1)+4*w := by omega
      simp [C,ell',flatCharge,e]
      ring
    rw [affC,affC,affS,affS]
    have eq : (ell=0 ∧ ell'=0) ∨ ell'=ell+1 := by
      unfold ell ell'
      rw [dadd]
      unfold cut
      omega
    rcases eq with ⟨a,b⟩|b
    · simp [a,b]
    · let U := (W:ℤ)-(C+(5*w-1)+t*ell':ℕ)
      let V := ((W-WF:ℕ):ℤ)-(C+t*ell:ℕ)
      have uv : V< U := by
        dsimp only [U,V]
        rw [Int.ofNat_sub hW,b]
        push_cast
        have hprod : (t:ℤ)*(ell+1)=(t:ℤ)*ell+t := by ring
        rw [hprod]
        have sub : ((5*w-1:ℕ):ℤ)=5*(w:ℤ)-1 := by omega
        omega
      have e₁ : (W:ℤ)-(C+(5*w-1)+(t+1)*ell':ℕ)=U-ell-1 := by
        simp only [U,Nat.cast_add,Nat.cast_mul,Nat.cast_one,b]
        push_cast
        ring
      have e₂ : ((W-WF:ℕ):ℤ)-(C+(t+1)*ell:ℕ)=V-ell := by
        simp only [V,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
        ring
      rw [e₁,e₂]
      exact evenCount_pair_step U V ell uv (by omega)
  · have invalid : ¬(k+1+r≤ s ∧ 2*(i+2)+r≤ J) := by
      intro h
      exact valid ⟨by omega,by omega⟩
    have z (q : ℕ) : flatWidth w (W-WF) (s-1) (J-4) q k r i=0 := by
      unfold flatWidth
      exact if_neg (fun h => valid ⟨h.1,h.2.1⟩)
    have z' (q : ℕ) : flatWidth w W s J q (k+1) r (i+2)=0 := by
      unfold flatWidth
      exact if_neg (fun h => invalid ⟨h.1,h.2.1⟩)
    simp [z,z']


private def earlySlope (w W s J t : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),flatWidth w W s J t 0 r i

private def earlyOrdinate (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range 2,
    flatWidth w W s J t (k+1) r i

private def pairedSource (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),
    flatWidth w W s J t (k+1) r (i+2)

private theorem source_partition (w W s J t : ℕ) (hJ : 4≤ J) :
    shearCount w W s J t=earlySlope w W s J t+earlyOrdinate w W s J t+pairedSource w W s J t := by
  let f (k r i : ℕ) := flatWidth w W s J t k r i
  have first :
      (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=
      earlySlope w W s J t+∑ k∈Finset.range s,∑ r∈Finset.range 2,
        ∑ i∈Finset.range (J/2+1),f (k+1) r i := by
    rw [show s+1=1+s by omega,Finset.sum_range_add]
    simp [earlySlope,f,Nat.add_comm]
  have third (k r : ℕ) :
      (∑ i∈Finset.range (J/2+1),f (k+1) r i)=
        (∑ i∈Finset.range 2,f (k+1) r i)+
          ∑ i∈Finset.range ((J-4)/2+1),f (k+1) r (i+2) := by
    rw [show J/2+1=2+((J-4)/2+1) by omega,Finset.sum_range_add]
    simp only [Nat.add_comm 2]
  change (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=_
  rw [first]
  simp_rw [third,Finset.sum_add_distrib]
  simp only [earlyOrdinate,pairedSource,f,add_assoc]

/-- A source/cofactor pair loses its volume margin monotonically while the
unrounded paired source-width excess is positive. -/
theorem shearCount_pair_step (w W WF s J t : ℕ)
    (hw : 1≤ w) (hW : WF≤ W) (hs : 1≤ s) (hJ : 4≤ J) (bound : t+5*w≤ WF) :
    shearCount w W s J (t+1)+shearCount w (W-WF) (s-1) (J-4) t≤
      shearCount w W s J t+shearCount w (W-WF) (s-1) (J-4) (t+1) := by
  have a : earlySlope w W s J (t+1)≤ earlySlope w W s J t := by
    exact Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_anti _ _ _ _ _ _ _ (by omega)))
  have b : earlyOrdinate w W s J (t+1)≤ earlyOrdinate w W s J t := by
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_anti _ _ _ _ _ _ _ (by omega))))
  have pair :
      pairedSource w W s J (t+1)+shearCount w (W-WF) (s-1) (J-4) t≤
        pairedSource w W s J t+shearCount w (W-WF) (s-1) (J-4) (t+1) := by
    unfold pairedSource shearCount
    rw [show s-1+1=s by omega]
    simp_rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
      flatWidth_pair_step w W WF s J t k r i hw hW hs hJ bound)))
  rw [source_partition _ _ _ _ _ hJ,source_partition _ _ _ _ _ hJ]
  omega

theorem shearCount_pair_anti (w W WF s J lo hi : ℕ) (hl : lo≤ hi)
    (hw : 1≤ w) (hW : WF≤ W) (hs : 1≤ s) (hJ : 4≤ J) (bound : hi+5*w≤ WF+1) :
    shearCount w W s J hi+shearCount w (W-WF) (s-1) (J-4) lo≤
      shearCount w W s J lo+shearCount w (W-WF) (s-1) (J-4) hi := by
  induction hi, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ hi hle ih =>
    have step := shearCount_pair_step w W WF s J hi hw hW hs hJ (by omega)
    have prev := ih (by omega)
    omega

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearMonotone6407

-- merged module HomogeneousShearFast6407
section Merged_HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem block_sum (w r t : ℕ) (h : t≤ r/(2*w)) :
    (∑ b∈Finset.range (t+1),((r-2*b*w)/2+1))=(t+1)*(r/2+1)-w*t*(t+1)/2 := by
  let c := r/2+1
  have lo (b : ℕ) (hb : b∈Finset.range (t+1)) : 2*(b*w)≤ r := by
    have le := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans h
    have h₁ := Nat.mul_le_mul_right (2*w) le
    have h₂ := Nat.div_mul_le_self r (2*w)
    have e : b*(2*w)=2*(b*w) := by ring
    rw [e] at h₁
    exact h₁.trans h₂
  have term (b : ℕ) (hb : b∈Finset.range (t+1)) : (r-2*b*w)/2+1=c-b*w := by
    have le := lo b hb
    rw [show 2*b*w=2*(b*w) by ring]
    unfold c
    omega
  rw [Finset.sum_congr rfl term]
  have mass : (∑ b∈Finset.range (t+1),(c-b*w))+(∑ b∈Finset.range (t+1),b*w)=(t+1)*c := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _b∈Finset.range (t+1),c := by
        apply Finset.sum_congr rfl
        intro b hb
        have le := lo b hb
        unfold c
        omega
      _ = _ := by simp [nsmul_eq_mul]
  rw [←Finset.sum_mul,Finset.sum_range_id,Nat.add_sub_cancel] at mass
  have eq : ((t+1)*t/2)*w=w*t*(t+1)/2 := by
    have ev : 2∣(t+1)*t := by
      rw [mul_comm]
      exact even_iff_two_dvd.mp (Nat.even_mul_succ_self t)
    rw [show w*t*(t+1)=w*((t+1)*t) by ring,Nat.mul_div_assoc w ev,mul_comm w]
  rw [eq] at mass
  exact Nat.eq_sub_of_add_eq mass


def linearWidth (w rem i : ℕ) : ℕ :=
  if 2*i*w≤ rem then (rem-2*i*w)/2+1 else 0

def linearCount (w rem n : ℕ) : ℕ :=
  let m := min n (rem/(2*w)+1)
  m*(rem/2+1)-w*(m-1)*m/2

theorem linearCount_eq (w rem n : ℕ) (hw : 0< w) :
    (∑ i∈Finset.range n,linearWidth w rem i)=linearCount w rem n := by
  let m := min n (rem/(2*w)+1)
  have mn : m≤ n := min_le_left _ _
  have mm : m≤ rem/(2*w)+1 := min_le_right _ _
  have eq :
      (∑ i∈Finset.range n,linearWidth w rem i)=∑ i∈Finset.range m,linearWidth w rem i := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr mn)
    intro i hi ni
    have nn := Finset.mem_range.mp hi
    have not := not_lt.mp (fun h => ni (Finset.mem_range.mpr h))
    have nd : rem/(2*w) < i := by
      have h : m=rem/(2*w)+1 := by
        unfold m at not ⊢
        omega
      omega
    apply if_neg
    intro ph
    have prod : i*(2*w)≤ rem := by
      calc
        _ = 2*i*w := by ring
        _ ≤ _ := ph
    have z : i≤ rem/(2*w) := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mpr prod
    omega
  rw [eq]
  have rwSum :
      (∑ i∈Finset.range m,linearWidth w rem i)=∑ i∈Finset.range m,((rem-2*i*w)/2+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have le : i≤ rem/(2*w) := by have := Finset.mem_range.mp hi; omega
    have pot := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp le
    unfold linearWidth
    rw [if_pos (by rwa [show 2*i*w=i*(2*w) by ring])]
  rw [rwSum]
  change (∑ i∈Finset.range m,((rem-2*i*w)/2+1))=m*(rem/2+1)-w*(m-1)*m/2
  cases hm : m with
  | zero => simp
  | succ p =>
    have le : p≤ rem/(2*w) := by omega
    simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using block_sum w rem p le

def fastParityShear (w W s J t k r : ℕ) : ℕ :=
  let cost := k*(w-1)+r*w
  if k+r≤ s ∧ r≤ J ∧ cost≤ W then
    let N := (J-r)/2+1
    let m := min N (if k+r≤ J then (J-(k+r))/2+1 else 0)
    let q := cost+2*m*w+t*cut J (k+(2*m+r))
    linearCount w (W-cost) m+
      (if m< N ∧ q≤ W then linearCount (w+t) (W-q) (N-m) else 0)
  else 0

private theorem truncate_ordinate (w W s J t k r : ℕ) (rj : r≤ J) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i)=
      ∑ i∈Finset.range ((J-r)/2+1),flatWidth w W s J t k r i := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i _ bad
  have h : (J-r)/2+1 ≤ i := not_lt.mp (fun h => bad (Finset.mem_range.mpr h))
  unfold flatWidth
  apply if_neg
  intro h'
  omega

theorem fastParityShear_eq (w W s J t k r : ℕ) (hw : 0< w) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i)=fastParityShear w W s J t k r := by
  let cost := k*(w-1)+r*w
  have base (i : ℕ) : flatCharge w t J (k,r,i,0)=cost+2*i*w+t*cut J (k+(2*i+r)) := by
    simp [flatCharge,grade,cost]
  have base_le (i : ℕ) : cost≤ flatCharge w t J (k,r,i,0) := by rw [base]; omega
  unfold fastParityShear
  change _=if k+r≤ s ∧ r≤ J ∧ cost≤ W then _ else 0
  by_cases ok : k+r≤ s ∧ r≤ J ∧ cost≤ W
  · rw [if_pos ok]
    obtain ⟨ks,rj,cw⟩ := ok
    rw [truncate_ordinate w W s J t k r rj]
    let N := (J-r)/2+1
    let m := min N (if k+r≤ J then (J-(k+r))/2+1 else 0)
    let q := cost+2*m*w+t*cut J (k+(2*m+r))
    have mn : m≤ N := min_le_left _ _
    change (∑ i∈Finset.range N,flatWidth w W s J t k r i)=
      linearCount w (W-cost) m+
        (if m< N ∧ q≤ W then linearCount (w+t) (W-q) (N-m) else 0)
    conv_lhs => rw [show N=m+(N-m) by omega,Finset.sum_range_add]
    congr 1
    · rw [←linearCount_eq _ _ _ hw]
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      have iN := il.trans_le mn
      have j0 : 2*i+r≤ J := by dsimp only [N] at iN; omega
      have gf : k+(2*i+r)≤ J := by
        have h : i<(if k+r≤ J then (J-(k+r))/2+1 else 0) :=
          il.trans_le (min_le_right _ _)
        split_ifs at h <;> omega
      have e : flatCharge w t J (k,r,i,0)=cost+2*i*w := by
        rw [base,cut,Nat.sub_eq_zero_of_le gf,mul_zero,add_zero]
      unfold flatWidth linearWidth
      rw [e]
      split_ifs <;> omega
    · by_cases mn' : m< N
      · have taxable : J< k+(2*m+r) := by
          have en : m=(if k+r≤ J then (J-(k+r))/2+1 else 0) := by
            unfold m at mn' ⊢
            split_ifs at mn' ⊢ <;> omega
          split_ifs at en <;> omega
        have e (i : ℕ) : flatCharge w t J (k,r,m+i,0)=q+2*i*(w+t) := by
          rw [base]
          have v : cut J (k+(2*(m+i)+r))=cut J (k+(2*m+r))+2*i := by
            unfold cut
            omega
          rw [v]
          unfold q
          ring
        by_cases qw : q≤ W
        · rw [if_pos ⟨mn',qw⟩,←linearCount_eq _ _ _ (by omega)]
          apply Finset.sum_congr rfl
          intro i hi
          have il := Finset.mem_range.mp hi
          have iN : m+i< N := by omega
          have j0 : 2*(m+i)+r≤ J := by dsimp only [N] at iN; omega
          unfold flatWidth linearWidth
          rw [e]
          split_ifs <;> omega
        · rw [if_neg (fun h => qw h.2)]
          apply Finset.sum_eq_zero
          intro i hi
          unfold flatWidth
          rw [e]
          apply if_neg
          intro h
          omega
      · have em : N-m=0 := by omega
        rw [if_neg (fun h => mn' h.1),em]
        simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro i _
    unfold flatWidth
    apply if_neg
    intro h
    exact ok ⟨h.1,by omega,(base_le i).trans h.2.2⟩

def fastShearCount (w W s J t : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,fastParityShear w W s J t k r

theorem fastShearCount_eq (w W s J t : ℕ) (hw : 0< w) :
    shearCount w W s J t=fastShearCount w W s J t := by
  unfold shearCount fastShearCount
  simp_rw [fastParityShear_eq _ _ _ _ _ _ _ hw]

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearFast6407

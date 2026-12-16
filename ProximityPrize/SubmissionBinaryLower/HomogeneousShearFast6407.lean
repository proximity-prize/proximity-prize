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



end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCount6407

-- merged module HomogeneousShearMonotone6407
section Merged_HomogeneousShearMonotone6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000














end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearMonotone6407

-- merged module HomogeneousShearFast6407
section Merged_HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000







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




end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearFast6407

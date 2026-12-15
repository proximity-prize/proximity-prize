import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearCapture6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearFast6407
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407

-- Source unit GradedShearFastMoments6407.lean
section UnitOfGradedShearFastMoments6407
set_option Elab.async false

-- merged module GradedShearCountBounds6407
section Merged_GradedShearCountBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6401QuotInterp B6402SeedCoordinates
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false

theorem count_upper (w W s q T J t h : ℕ) :
    Fintype.card (GradedSlots w W s q T J t h)≤
      Fintype.card (ShearSlots w W s J t)*(T+1) := by
  let forget (u : GradedSlots w W s q T J t h) : ShearSlots w W s J t × Fin (T+1) := by
    rcases u with ⟨d,⟨⟨e,k⟩,graded⟩⟩
    let g : ShearSlots w W s J t := ⟨d.val,⟨e,by
      change B6402SeedCoordinates.grade e.val=_ at graded
      unfold legal B6407HomogeneousShear.grade B6402SeedCoordinates.grade at *
      have hd := d.property
      exact ⟨by omega,hd.1,hd.2.1⟩⟩⟩
    have k' := k.isLt
    unfold width at k'
    exact ⟨g,⟨k.val,by omega⟩⟩
  have inj : Function.Injective forget := by
    rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩ ⟨d',⟨⟨e',k'⟩,ge'⟩⟩ eq
    have ed0 := congrArg (fun u : ShearSlots w W s J t × Fin (T+1) => u.1.1.val) eq
    have ed : d=d' := Subtype.ext (Fin.ext ed0)
    subst d'
    have ee0 := congrArg (fun u : ShearSlots w W s J t × Fin (T+1) => u.1.2.val.val) eq
    have ee : e=e' := Subtype.ext ee0
    subst e'
    have ek := congrArg (fun u : ShearSlots w W s J t × Fin (T+1) => u.2.val) eq
    have e : k=k' := Fin.ext ek
    subst k'
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective forget inj

theorem count_lower (w W s q T J t h delta : ℕ)
    (head : q*(J+s)+h*s≤delta) (room : delta≤T) :
    Fintype.card (ShearSlots w W s J t)*(T+1-delta)≤
      Fintype.card (GradedSlots w W s q T J t h) := by
  let take (u : ShearSlots w W s J t × Fin (T+1-delta)) : GradedSlots w W s q T J t h := by
    rcases u with ⟨⟨d,⟨e,raw⟩⟩,z⟩
    obtain ⟨gradeEq,space,slope⟩ := raw
    have bd : d.val≤J+s := by unfold cut at slope; omega
    have ub1 := Nat.mul_le_mul_left q bd
    have ub2 := Nat.mul_le_mul_left h slope
    have eq : cut J d.val*(q+h)+q*B6402SeedCoordinates.grade e.val =
        q*d.val+h*cut J d.val := by
      have gg : B6402SeedCoordinates.grade e.val=d.val-cut J d.val := by
        unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
        omega
      rw [gg]
      calc
        _ = q*(cut J d.val+(d.val-cut J d.val))+h*cut J d.val := by ring
        _ = _ := by rw [show cut J d.val+(d.val-cut J d.val)=d.val from by unfold cut; omega]
    have cost : cut J d.val*(q+h)+q*B6402SeedCoordinates.grade e.val≤delta := by
      rw [eq]
      omega
    have time : cut J d.val*(q+h)≤T := by omega
    let dd : Grades w W s q T J t h := ⟨d,space,slope,time⟩
    have z' := z.isLt
    refine ⟨dd,⟨⟨e,⟨z.val,?_⟩⟩,?_⟩⟩
    · change z.val < T-cut J d.val*(q+h)+1-q*B6402SeedCoordinates.grade e.val
      omega
    · change B6402SeedCoordinates.grade e.val = d.val - cut J d.val
      change B6407HomogeneousShear.grade e.val = d.val - cut J d.val at gradeEq
      unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
      omega
  have inj : Function.Injective take := by
    rintro ⟨⟨d,⟨e,he⟩⟩,k⟩ ⟨⟨d',⟨e',he'⟩⟩,k'⟩ eq
    have hd := congrArg (fun u : GradedSlots w W s q T J t h => u.1.val.val) eq
    have dEq : d=d' := Fin.ext hd
    subst d'
    have ee := congrArg (fun u : GradedSlots w W s q T J t h => u.2.val.1.val) eq
    have eeq : e=e' := Subtype.ext ee
    subst e'
    have kk := congrArg (fun u : GradedSlots w W s q T J t h => u.2.val.2.val) eq
    have kEq : k=k' := Fin.ext kk
    subst k'
    rfl
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective take inj

theorem spatial_card_compare (w W W' s J t t' : ℕ) (hw : 1<w)
    (width : W≤W') (tax : t'≤t) :
    Fintype.card (ShearSlots w W s J t)≤Fintype.card (ShearSlots w W' s J t') := by
  rw [flatSlots_card _ _ _ _ _ hw,flatSlots_card _ _ _ _ _ hw]
  let f (z : FlatSlots w W s J t) : FlatSlots w W' s J t' := by
    rcases z with ⟨⟨⟨k,r,i,x⟩,m⟩,yo,xx⟩
    obtain ⟨rr,ss,ww⟩ := (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp m
    refine ⟨⟨(k,r,i,x),(mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
      ⟨rr,ss,ww.trans width⟩⟩,yo,?_⟩
    unfold flatCharge at xx ⊢
    dsimp only at *
    have e := Nat.mul_le_mul_right (cut J (B6407HomogeneousShear.grade (k,r,i,x))) tax
    omega
  apply Fintype.card_le_of_injective f
  intro a b eq
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : FlatSlots w W' s J t' => z.val.val) eq

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearCountBounds6407

-- merged module GradedShearExactCount6407
section Merged_GradedShearExactCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6401QuotInterp B6402SeedCoordinates
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false

/-- The spectral width of each spatial column, including powers of the
primitive shear. Width zero covers all omitted grades. -/
def seedWidth (q T J h d : ℕ) : ℕ := T+1-q*d-h*cut J d

private theorem width_tax (q T J h d v : ℕ) (grade : v=d-cut J d)
    (room : cut J d*(q+h)≤T) :
    T-cut J d*(q+h)+1-q*v=seedWidth q T J h d := by
  have eq : cut J d*(q+h)+q*v=q*d+h*cut J d := by
    have e : cut J d+v=d := by unfold cut at *; omega
    calc
      _ = q*(cut J d+v)+h*cut J d := by ring
      _ = _ := by rw [e]
  unfold seedWidth
  omega

noncomputable def gradedWidthEquiv (w W s q T J t h : ℕ) :
    GradedSlots w W s q T J t h ≃
      (e : ShearSlots w W s J t) × Fin (seedWidth q T J h e.1.val) where
  toFun := by
    rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩
    change B6402SeedCoordinates.grade e.val=d.val.val-cut J d.val.val at ge
    let z : ShearSlots w W s J t := ⟨d.val,⟨e,⟨by
      unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
      omega,
      d.property.1,d.property.2.1⟩⟩⟩
    refine ⟨z,⟨k.val,?_⟩⟩
    have hk := k.isLt
    change k.val<T-cut J d.val.val*(q+h)+1-q*B6402SeedCoordinates.grade e.val at hk
    rwa [width_tax q T J h _ _ ge d.property.2.2] at hk
  invFun := by
    rintro ⟨⟨d,⟨e,he⟩⟩,k⟩
    obtain ⟨ge,ws,sl⟩ := he
    have ek : B6402SeedCoordinates.grade e.val=d.val-cut J d.val := by
      unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
      omega
    have time : cut J d.val*(q+h)≤T := by
      have eq : cut J d.val*(q+h)+q*B6402SeedCoordinates.grade e.val=q*d.val+h*cut J d.val := by
        have de : cut J d.val+B6402SeedCoordinates.grade e.val=d.val := by
          unfold cut at *
          omega
        calc
          _ = q*(cut J d.val+B6402SeedCoordinates.grade e.val)+h*cut J d.val := by ring
          _ = _ := by rw [de]
      have hk := k.isLt
      change k.val<seedWidth q T J h d.val at hk
      unfold seedWidth at hk
      omega
    let dd : Grades w W s q T J t h := ⟨d,ws,sl,time⟩
    refine ⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
    change k.val<T-cut J d.val*(q+h)+1-q*B6402SeedCoordinates.grade e.val
    rw [width_tax q T J h _ _ ek time]
    exact k.isLt
  left_inv := by rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩; rfl
  right_inv := by rintro ⟨⟨d,⟨e,he⟩⟩,k⟩; rfl

theorem gradedSlots_card (w W s q T J t h : ℕ) :
    Fintype.card (GradedSlots w W s q T J t h)=
      ∑ e : ShearSlots w W s J t,seedWidth q T J h e.1.val := by
  rw [Fintype.card_congr (gradedWidthEquiv w W s q T J t h),Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- Exact seed-graded count written as three short sums over the ordinary
spatial-width blocks. -/
def gradedCount (w W s q T J t h : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b * seedWidth q T J h (k+(2*b+r))

theorem gradedCount_card (w W s q T J t h : ℕ) (hw : 1<w) :
    Fintype.card (GradedSlots w W s q T J t h)=gradedCount w W s q T J t h := by
  rw [gradedSlots_card]
  let E := (flatSlotsEquiv w W s J t hw).trans (flatToNested w W s J t hw)
  have e (u : NestedSlots w W s J t) :
      ((E.symm u : ShearSlots w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val) := by
    obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩ := u
    rfl
  have eq := Fintype.sum_equiv E.symm
    (fun u : NestedSlots w W s J t => seedWidth q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
    (fun z : ShearSlots w W s J t => seedWidth q T J h z.1.val) (fun u => by rw [e])
  rw [←eq]
  simp only [NestedSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id]
  unfold gradedCount
  have inner (k r : ℕ) :
      (∑ b : Fin (J/2+1),flatWidth w W s J t k r b.val*seedWidth q T J h (k+(2*b.val+r)))=
      ∑ b∈Finset.range (J/2+1),flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)) :=
    Fin.sum_univ_eq_sum_range
      (fun b : ℕ => flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
  have middle (k : ℕ) :
      (∑ r : Fin 2,∑ b∈Finset.range (J/2+1),
        flatWidth w W s J t k r.val b*seedWidth q T J h (k+(2*b+r.val)))=
      ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
        flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)) :=
    Fin.sum_univ_eq_sum_range
      (fun r : ℕ => ∑ b∈Finset.range (J/2+1),
        flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
  simp_rw [inner,middle]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
      flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) (s+1)

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearExactCount6407

-- merged module GradedShearMonotone6407
section Merged_GradedShearMonotone6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option Elab.async false

private theorem split_source (f : ℕ→ℕ→ℕ→ℕ) (s J : ℕ) (hJ : 4≤J) :
    (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=
      (∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f 0 r i)+
      (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range 2,f (k+1) r i)+
      (∑ k∈Finset.range s,∑ r∈Finset.range 2,
        ∑ i∈Finset.range ((J-4)/2+1),f (k+1) r (i+2)) := by
  have first :
      (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i)=
      (∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f 0 r i)+
      ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f (k+1) r i := by
    rw [show s+1=1+s by omega,Finset.sum_range_add]
    simp [Nat.add_comm]
  have third (k r : ℕ) :
      (∑ i∈Finset.range (J/2+1),f (k+1) r i)=
        (∑ i∈Finset.range 2,f (k+1) r i)+
          ∑ i∈Finset.range ((J-4)/2+1),f (k+1) r (i+2) := by
    rw [show J/2+1=2+((J-4)/2+1) by omega,Finset.sum_range_add]
    simp only [Nat.add_comm 2]
  rw [first]
  simp_rw [third,Finset.sum_add_distrib]
  exact (Nat.add_assoc _ _ _).symm

private theorem seed_pair (q T J h H d : ℕ) (hj : 4≤J) (ht : H≤T) (hh : 5*q+h≤H) :
    seedWidth q (T-H) (J-4) h d≤seedWidth q T J h (d+5) := by
  have cutLe : cut J (d+5)≤cut (J-4) d+1 := by unfold cut; omega
  have e := Nat.mul_le_mul_left h cutLe
  rw [Nat.mul_add,Nat.mul_one] at e
  unfold seedWidth
  rw [Nat.mul_add, Nat.mul_comm q 5]
  omega

private theorem weighted_step (a a' b b' u v : ℕ)
    (ha : a'≤a) (hb : b'≤b) (h : a'+b≤a+b') (w : v≤u) :
    a'*u+b*v≤a*u+b'*v := by
  have del : b-b'≤a-a' := by omega
  have mul := Nat.mul_le_mul del w
  have ex : a=(a-a')+a' := (Nat.sub_add_cancel ha).symm
  have ey : b=(b-b')+b' := (Nat.sub_add_cancel hb).symm
  conv_lhs => rw [ey,Nat.add_mul]
  conv_rhs => rw [ex,Nat.add_mul]
  omega

theorem gradedCount_pair_step (w W WF s q T J t h H : ℕ)
    (hw : 1≤w) (hW : WF≤W) (hs : 1≤s) (hJ : 4≤J) (bound : t+5*w≤WF)
    (ht : H≤T) (hh : 5*q+h≤H) :
    gradedCount w W s q T J (t+1) h+gradedCount w (W-WF) (s-1) q (T-H) (J-4) t h≤
      gradedCount w W s q T J t h+gradedCount w (W-WF) (s-1) q (T-H) (J-4) (t+1) h := by
  let f (x k r i : ℕ) := flatWidth w W s J x k r i*seedWidth q T J h (k+(2*i+r))
  let g (x k r i : ℕ) :=
    flatWidth w (W-WF) (s-1) (J-4) x k r i*seedWidth q (T-H) (J-4) h (k+(2*i+r))
  have ant (k r i : ℕ) : f (t+1) k r i≤f t k r i :=
    Nat.mul_le_mul_right _ (flatWidth_anti _ _ _ _ _ _ _ (by omega))
  have first :
      (∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f (t+1) 0 r i)≤
      ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f t 0 r i :=
    Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => ant 0 r i))
  have second :
      (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range 2,f (t+1) (k+1) r i)≤
      ∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range 2,f t (k+1) r i :=
    Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => ant (k+1) r i)))
  have third :
      (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),f (t+1) (k+1) r (i+2))+
        (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),g t k r i)≤
      (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),f t (k+1) r (i+2))+
        (∑ k∈Finset.range s,∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1),g (t+1) k r i) := by
    simp_rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ => ?_)))
    unfold f g
    have d : k+1+(2*(i+2)+r)=k+(2*i+r)+5 := by omega
    rw [d]
    exact weighted_step _ _ _ _ _ _
      (flatWidth_anti _ _ _ _ _ _ _ (by omega))
      (flatWidth_anti _ _ _ _ _ _ _ (by omega))
      (flatWidth_pair_step w W WF s J t k r i hw hW hs hJ bound)
      (seed_pair q T J h H _ hJ ht hh)
  change (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1), f (t+1) k r i)+
      (∑ k∈Finset.range (s-1+1),∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1), g t k r i) ≤
    (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1), f t k r i)+
      (∑ k∈Finset.range (s-1+1),∑ r∈Finset.range 2,∑ i∈Finset.range ((J-4)/2+1), g (t+1) k r i)
  rw [split_source _ _ _ hJ,split_source _ _ _ hJ,show s-1+1=s by omega]
  omega

theorem gradedCount_pair_anti (w W WF s q T J lo hi h H : ℕ) (hl : lo≤hi)
    (hw : 1≤w) (hW : WF≤W) (hs : 1≤s) (hJ : 4≤J) (bound : hi+5*w≤WF+1)
    (ht : H≤T) (hh : 5*q+h≤H) :
    gradedCount w W s q T J hi h+gradedCount w (W-WF) (s-1) q (T-H) (J-4) lo h≤
      gradedCount w W s q T J lo h+gradedCount w (W-WF) (s-1) q (T-H) (J-4) hi h := by
  induction hi, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ hi hle ih =>
    have step := gradedCount_pair_step w W WF s q T J hi h H hw hW hs hJ (by omega) ht hh
    have prev := ih (by omega)
    omega

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearMonotone6407

-- merged module GradedShearFastMoments6407
section Merged_GradedShearFastMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false

private theorem square_sum (n : ℕ) : (∑ i∈Finset.range n,i^2)=n*(n-1)*(2*n-1)/6 := by
  have six (m : ℕ) : 6*(∑ i∈Finset.range (m+1),i^2)=m*(m+1)*(2*m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      nlinarith only [ih]
  cases n with
  | zero => simp
  | succ n =>
    have e := six n
    rw [Nat.add_sub_cancel]
    have a : (n+1)*n*(2*(n+1)-1)=n*(n+1)*(2*n+1) := by
      rw [show 2*(n+1)-1=2*n+1 by omega]
      ring
    rw [a,←e,Nat.mul_div_cancel_left _ (by decide)]

def linearFirstMoment (w rem n : ℕ) : ℕ :=
  let m := min n (rem/(2*w)+1)
  (rem/2+1)*(m*(m-1)/2)-w*(m*(m-1)*(2*m-1)/6)

theorem linearFirstMoment_eq (w rem n : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range n,linearWidth w rem i*i)=linearFirstMoment w rem n := by
  let m := min n (rem/(2*w)+1)
  have truncate :
      (∑ i∈Finset.range n,linearWidth w rem i*i)=∑ i∈Finset.range m,linearWidth w rem i*i := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _))
    intro i hi ni
    have nn := Finset.mem_range.mp hi
    have not := not_lt.mp (fun h => ni (Finset.mem_range.mpr h))
    have nd : rem/(2*w) < i := by unfold m at not; omega
    have nop : ¬2*i*w≤rem := by
      intro hp
      rw [show 2*i*w=i*(2*w) by ring] at hp
      have lt := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mpr hp
      omega
    simp only [linearWidth,if_neg nop,zero_mul]
  rw [truncate]
  have vals (i : ℕ) (hi : i∈Finset.range m) :
      linearWidth w rem i*i=((rem/2+1)*i)-(w*i^2) := by
    have le : i≤rem/(2*w) := by have := Finset.mem_range.mp hi; unfold m at this; omega
    have pot := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp le
    have cap : 2*(w*i)≤rem := by simpa only [show i*(2*w)=2*(w*i) by ring] using pot
    have width : linearWidth w rem i=rem/2+1-w*i := by
      unfold linearWidth
      rw [show 2*i*w=2*(w*i) by ring,if_pos cap]
      omega
    rw [width,Nat.sub_mul,show w*i*i=w*i^2 by ring]
  rw [Finset.sum_congr rfl vals,
    Finset.sum_tsub_distrib _ (fun i hi => by
      have le : i≤rem/(2*w) := by have := Finset.mem_range.mp hi; unfold m at this; omega
      have pot := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp le
      have cap : 2*(w*i)≤rem := by simpa only [show i*(2*w)=2*(w*i) by ring] using pot
      rw [show w*i^2=(w*i)*i by ring]
      apply Nat.mul_le_mul_right
      omega),
    ←Finset.mul_sum,←Finset.mul_sum,Finset.sum_range_id,square_sum]
  rfl

def linearAffineMoment (w rem n a b : ℕ) : ℕ :=
  a*linearCount w rem n+b*linearFirstMoment w rem n

theorem linearAffineMoment_eq (w rem n a b : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range n, linearWidth w rem i*(a+b*i))=linearAffineMoment w rem n a b := by
  unfold linearAffineMoment
  simp only [mul_add,Finset.sum_add_distrib]
  have e₁ :
      (∑ i∈Finset.range n,linearWidth w rem i*a)=a*(∑ i∈Finset.range n,linearWidth w rem i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e₂ :
      (∑ i∈Finset.range n,linearWidth w rem i*(b*i))=b*(∑ i∈Finset.range n,linearWidth w rem i*i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e₁,e₂,linearCount_eq w rem n hw,linearFirstMoment_eq w rem n hw]

/-- Count either grade moment, or an arbitrary nonnegative combination of
both, by two affine-block formulas. -/
def fastParityMoment (w W s J t k r a b : ℕ) : ℕ :=
  let cost := k*(w-1)+r*w
  if k+r≤s ∧ r≤J ∧ cost≤W then
    let N := (J-r)/2+1
    let m := min N (if k+r≤J then (J-(k+r))/2+1 else 0)
    let D := k+(2*m+r)
    let c := cost+2*m*w+t*cut J D
    linearAffineMoment w (W-cost) m (a*(k+r)) (2*a)+
      (if m<N ∧ c≤W then
        linearAffineMoment (w+t) (W-c) (N-m) (a*D+b*cut J D) (2*(a+b))
        else 0)
  else 0

private theorem truncate_ordinate (w W s J t k r : ℕ) (f : ℕ→ℕ) (rj : r≤J) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i*f i)=
      ∑ i∈Finset.range ((J-r)/2+1),flatWidth w W s J t k r i*f i := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i _ bad
  have h : (J-r)/2+1 ≤ i := not_lt.mp (fun h => bad (Finset.mem_range.mpr h))
  have hz : flatWidth w W s J t k r i=0 := by
    unfold flatWidth
    apply if_neg
    intro h'
    omega
  simp only [hz,zero_mul]

theorem fastParityMoment_eq (w W s J t k r a b : ℕ) (hw : 0<w) :
    (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i*
      (a*(k+(2*i+r))+b*cut J (k+(2*i+r))))=fastParityMoment w W s J t k r a b := by
  let f (i : ℕ) := a*(k+(2*i+r))+b*cut J (k+(2*i+r))
  change (∑ i∈Finset.range (J/2+1),flatWidth w W s J t k r i*f i)=_
  let cost := k*(w-1)+r*w
  have base (i : ℕ) : flatCharge w t J (k,r,i,0)=cost+2*i*w+t*cut J (k+(2*i+r)) := by
    simp [flatCharge,grade,cost]
  have base_le (i : ℕ) : cost≤flatCharge w t J (k,r,i,0) := by rw [base]; omega
  unfold fastParityMoment
  change _=if k+r≤s ∧ r≤J ∧ cost≤W then _ else 0
  by_cases ok : k+r≤s ∧ r≤J ∧ cost≤W
  · rw [if_pos ok]
    obtain ⟨ks,rj,cw⟩ := ok
    rw [truncate_ordinate w W s J t k r f rj]
    let N := (J-r)/2+1
    let m := min N (if k+r≤J then (J-(k+r))/2+1 else 0)
    let q := cost+2*m*w+t*cut J (k+(2*m+r))
    have mn : m≤N := min_le_left _ _
    change (∑ i∈Finset.range N,flatWidth w W s J t k r i*f i)=
      linearAffineMoment w (W-cost) m (a*(k+r)) (2*a)+
        (if m<N ∧ q≤W then
          linearAffineMoment (w+t) (W-q) (N-m) (a*(k+(2*m+r))+b*cut J (k+(2*m+r))) (2*(a+b))
          else 0)
    conv_lhs => rw [show N=m+(N-m) by omega,Finset.sum_range_add]
    congr 1
    · rw [←linearAffineMoment_eq _ _ _ _ _ hw]
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      have iN := il.trans_le mn
      have j0 : 2*i+r≤J := by dsimp only [N] at iN; omega
      have gf : k+(2*i+r)≤J := by
        have h : i<(if k+r≤J then (J-(k+r))/2+1 else 0) :=
          il.trans_le (min_le_right _ _)
        split_ifs at h <;> omega
      have e : flatCharge w t J (k,r,i,0)=cost+2*i*w := by
        rw [base,cut,Nat.sub_eq_zero_of_le gf,mul_zero,add_zero]
      have size : flatWidth w W s J t k r i=linearWidth w (W-cost) i := by
        unfold flatWidth linearWidth
        rw [e]
        split_ifs <;> omega
      rw [size]
      have free : f i = a*(k+r)+2*a*i := by
        unfold f
        rw [show cut J (k+(2*i+r))=0 by unfold cut; omega]
        ring
      rw [free]
    · by_cases mn' : m<N
      · have taxable : J<k+(2*m+r) := by
          have en : m=(if k+r≤J then (J-(k+r))/2+1 else 0) := by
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
        by_cases qw : q≤W
        · rw [if_pos ⟨mn',qw⟩,←linearAffineMoment_eq _ _ _ _ _ (by omega)]
          apply Finset.sum_congr rfl
          intro i hi
          have il := Finset.mem_range.mp hi
          have iN : m+i<N := by omega
          have j0 : 2*(m+i)+r≤J := by dsimp only [N] at iN; omega
          have size : flatWidth w W s J t k r (m+i)=linearWidth (w+t) (W-q) i := by
            unfold flatWidth linearWidth
            rw [e]
            split_ifs <;> omega
          rw [size]
          have paid : f (m+i)=a*(k+(2*m+r))+b*cut J (k+(2*m+r))+2*(a+b)*i := by
            unfold f
            have v : cut J (k+(2*(m+i)+r))=cut J (k+(2*m+r))+2*i := by
              unfold cut
              omega
            rw [v]
            ring
          rw [paid]
        · rw [if_neg (fun h => qw h.2)]
          apply Finset.sum_eq_zero
          intro i hi
          have hz : flatWidth w W s J t k r (m+i)=0 := by
            unfold flatWidth
            rw [e]
            apply if_neg
            intro h
            omega
          rw [hz,zero_mul]
      · have em : N-m=0 := by omega
        rw [if_neg (fun h => mn' h.1),em]
        simp
  · rw [if_neg ok]
    apply Finset.sum_eq_zero
    intro i _
    have hz : flatWidth w W s J t k r i=0 := by
      unfold flatWidth
      apply if_neg
      intro h
      exact ok ⟨h.1,by omega,(base_le i).trans h.2.2⟩
    rw [hz,zero_mul]


def gradedMoment (w W s J t a b : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    flatWidth w W s J t k r i*(a*(k+(2*i+r))+b*cut J (k+(2*i+r)))

def fastGradedMoment (w W s J t a b : ℕ) : ℕ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,fastParityMoment w W s J t k r a b

theorem fastGradedMoment_eq (w W s J t a b : ℕ) (hw : 0<w) :
    gradedMoment w W s J t a b=fastGradedMoment w W s J t a b := by
  unfold gradedMoment fastGradedMoment
  simp_rw [fastParityMoment_eq _ _ _ _ _ _ _ _ _ hw]

theorem gradedMoment_linear (w W s J t q h : ℕ) :
    gradedMoment w W s J t q h =
      q*gradedMoment w W s J t 1 0+h*gradedMoment w W s J t 0 1 := by
  unfold gradedMoment
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun r _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  ring

theorem gradedCount_moment (w W s q T J t h : ℕ)
    (room : q*(J+s)+h*s≤T+1) :
    gradedCount w W s q T J t h+
        q*gradedMoment w W s J t 1 0+h*gradedMoment w W s J t 0 1 =
      shearCount w W s J t*(T+1) := by
  rw [add_assoc,←gradedMoment_linear]
  unfold gradedCount gradedMoment shearCount
  simp_rw [Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun r _ =>
    Finset.sum_congr rfl (fun i _ => ?_)))
  set v := flatWidth w W s J t k r i
  by_cases z : v=0
  · simp [z]
  have lim := (flatWidth_iff w W s J t k r i 0).mp (Nat.pos_of_ne_zero (show v≠0 from z))
  let d := k+(2*i+r)
  have dmax : d≤J+s := by unfold d; omega
  have emax : cut J d≤s := by unfold cut; omega
  have fee := Nat.add_le_add (Nat.mul_le_mul_left q dmax) (Nat.mul_le_mul_left h emax)
  change v*seedWidth q T J h d+v*(q*d+h*cut J d)=v*(T+1)
  rw [←Nat.mul_add]
  have c : seedWidth q T J h d+(q*d+h*cut J d)=T+1 := by unfold seedWidth; omega
  rw [c]

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearFastMoments6407
end UnitOfGradedShearFastMoments6407

-- Source unit GradedShearAffineMoments6407.lean
section UnitOfGradedShearAffineMoments6407
set_option Elab.async false

-- merged module GradedShearDiagonals6407
section Merged_GradedShearDiagonals6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407TotalDegree (diagonalTop diagonalTop_iff mixed_convert_ranges)
open B6407HomogeneousShear (cut)
open scoped BigOperators
set_option autoImplicit false

def diagonalWidth (s J d : ℕ) := diagonalTop s d+1-cut J d

private abbrev ShearBlock (s J : ℕ) :=
  {a : Fin (s+1) × Fin 2 × Fin (J/2+1) //
    a.1.val+a.2.1.val≤s ∧ 2*a.2.2.val+a.2.1.val≤J}

private abbrev GradeBlock (s J : ℕ) := Σ d : Fin (J+s+1), Fin (diagonalWidth s J d.val)

private def shearDiagonalEquiv (s J : ℕ) (hs : 0<s) : ShearBlock s J ≃ GradeBlock s J where
  toFun a := by
    let k := a.val.1.val
    let r := a.val.2.1.val
    let i := a.val.2.2.val
    let d := k+r+2*i
    have ok := a.property
    change k+r≤s ∧ 2*i+r≤J at ok
    have hr : r<2 := a.val.2.1.isLt
    have eq : (d-k)%2=r := by dsimp [d]; omega
    have kd : k≤d := by dsimp [d]; omega
    have top := (diagonalTop_iff hs).mpr ⟨kd,eq.symm ▸ ok.1⟩
    have lo : cut J d≤k := by unfold cut; dsimp [d]; omega
    refine ⟨⟨d,?_⟩,⟨k-cut J d,?_⟩⟩
    · dsimp [d]
      omega
    · change k-cut J d<diagonalTop s d+1-cut J d
      omega
  invFun a := by
    let d := a.1.val
    let k := cut J d+a.2.val
    let r := (d-k)%2
    let i := (d-k)/2
    have hh := a.2.isLt
    change a.2.val<diagonalTop s d+1-cut J d at hh
    have kt : k≤diagonalTop s d := by dsimp [k]; omega
    obtain ⟨kd,kr⟩ := (diagonalTop_iff hs).mp kt
    change k+r≤s at kr
    have hr : r<2 := Nat.mod_lt _ (by decide)
    have eq : k+r+2*i=d := by dsimp [r,i]; omega
    have hj : 2*i+r≤J := by
      have h : d-J≤k := by change cut J d≤k; dsimp [k]; omega
      omega
    exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
  left_inv a := by
    obtain ⟨⟨k,r,i⟩,p⟩ := a
    apply Subtype.ext
    let d := k.val+r.val+2*i.val
    have hlo : cut J d≤k.val := by
      have h := p.2
      change 2*i.val+r.val≤J at h
      unfold cut
      dsimp [d]
      omega
    have he : cut J d+(k.val-cut J d)=k.val := by omega
    have rr := r.isLt
    apply Prod.ext
    · exact Fin.ext he
    · apply Prod.ext
      · apply Fin.ext
        change (d-(cut J d+(k.val-cut J d)))%2=r.val
        rw [he]
        dsimp [d]
        omega
      · apply Fin.ext
        change (d-(cut J d+(k.val-cut J d)))/2=i.val
        rw [he]
        dsimp [d]
        omega
  right_inv a := by
    obtain ⟨d,k⟩ := a
    let x := cut J d.val+k.val
    have h := k.isLt
    change k.val<diagonalTop s d.val+1-cut J d.val at h
    have ht : x≤diagonalTop s d.val := by dsimp [x]; omega
    have kh := (diagonalTop_iff hs).mp ht
    have e : x+(d.val-x)%2+2*((d.val-x)/2)=d.val := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · apply (Fin.heq_ext_iff (congrArg (diagonalWidth s J) e)).mpr
      change x-cut J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
      rw [e]
      dsimp [x]
      omega

private theorem convert_rectangles {M : Type} [AddCommMonoid M] (s J : ℕ) (f : ℕ→ℕ→ℕ→M) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),f k.val r.val i.val)=
      ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i := by
  have inner (k r : ℕ) := Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
  have mid (k : ℕ) := Fin.sum_univ_eq_sum_range
    (fun r => ∑ i∈Finset.range (J/2+1),f k r i) 2
  simp_rw [inner,mid]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)

theorem shear_diagonal_sum {M : Type} [AddCommMonoid M] (s J : ℕ) (hs : 0<s) (f : ℕ→ℕ→M) :
    (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
      if k+r≤s ∧ 2*i+r≤J then f (k+r+2*i) k else 0)=
    ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (diagonalWidth s J d),f d (cut J d+k) := by
  classical
  rw [←convert_rectangles]
  have e := Fintype.sum_equiv (shearDiagonalEquiv s J hs)
    (fun t : ShearBlock s J => f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
    (fun t : GradeBlock s J => f t.1.val (cut J t.1.val+t.2.val))
    (fun t => by
      have hh := t.property.2
      have h : cut J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)≤t.val.1.val := by unfold cut; omega
      let d := t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
      change f d t.val.1.val=f d (cut J d+(t.val.1.val-cut J d))
      rw [Nat.add_sub_of_le h])
  rw [Fintype.sum_sigma] at e
  have old : (∑ t : ShearBlock s J, f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
      ∑ t : Fin (s+1) × Fin 2 × Fin (J/2+1),
        if t.1.val+t.2.1.val≤s ∧ 2*t.2.2.val+t.2.1.val≤J
        then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0 := by
    rw [←Finset.sum_filter]
    simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
      (p:=fun t : Fin (s+1) × Fin 2 × Fin (J/2+1) => t.1.val+t.2.1.val≤s ∧ 2*t.2.2.val+t.2.1.val≤J)
      (fun t => f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
  rw [old] at e
  simp only [Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
  rw [Fin.sum_univ_eq_sum_range
    (fun d => ∑ k : Fin (diagonalWidth s J d), f d (cut J d+k)) (J+s+1)] at e
  have inner (d : ℕ) := Fin.sum_univ_eq_sum_range (fun k => f d (cut J d+k)) (diagonalWidth s J d)
  simp_rw [inner] at e
  exact e

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearDiagonals6407

-- merged module GradedShearRectangle6407
section Merged_GradedShearRectangle6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6407HomogeneousShear
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def rectangleCharge (w tau J d k : ℕ) : ℤ := (w:ℤ)*d-k+tau*cut J d

def rectangleSeed (q T J h d : ℕ) : ℤ := (T:ℤ)+1-q*d-h*cut J d

def rectangleDimension (w W s q T J tau h : ℕ) (rounding : ℤ) : ℤ :=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    if k+r≤s ∧ 2*i+r≤J then
      ((W:ℤ)+rounding-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0

private theorem charge_cast (w tau J k r i : ℕ) (hw : 1<w) :
    (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k := by
  have w1 : 1≤w := hw.le
  unfold flatCharge rectangleCharge grade
  push_cast [Nat.cast_sub w1]
  rw [show k+(2*i+r)=k+r+2*i by omega]
  ring

theorem rectangle_bounds (w W s q T J tau h : ℕ) (hw : 1<w)
    (spatialRoom : w*(J+s)+tau*s≤W) (seedRoom : q*(J+s)+h*s≤T+1) :
    rectangleDimension w W s q T J tau h 1 ≤ 2*(gradedCount w W s q T J tau h:ℤ) ∧
    2*(gradedCount w W s q T J tau h:ℤ) ≤ rectangleDimension w W s q T J tau h 2 := by
  classical
  unfold rectangleDimension gradedCount
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  have bound (k r i : ℕ) :
      (if k+r≤s ∧ 2*i+r≤J then
        ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
        else 0) ≤
        2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) ∧
      2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) ≤
        (if k+r≤s ∧ 2*i+r≤J then
        ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
        else 0) := by
    by_cases valid : k+r≤s ∧ 2*i+r≤J
    · let d := k+r+2*i
      have gradeEq : k+(2*i+r)=d := by dsimp [d]; omega
      have du : d≤J+s := by dsimp [d]; omega
      have eu : cut J d≤s := by unfold cut; omega
      have wbase : k*(w-1)+r*w+2*i*w≤w*d := by
        have hk := Nat.mul_le_mul_left k (Nat.sub_le w 1)
        dsimp [d]
        rw [mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
        exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
      have wlim : flatCharge w tau J (k,r,i,0)≤W := by
        unfold flatCharge grade
        rw [gradeEq]
        simp only [mul_zero,add_zero]
        exact (Nat.add_le_add wbase le_rfl).trans
          ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left tau eu)).trans spatialRoom)
      have sl : q*d+h*cut J d≤T+1 :=
        (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans seedRoom
      have s1 : q*d≤T+1 := by omega
      have s2 : h*cut J d≤T+1-q*d := by omega
      have seedEq : (seedWidth q T J h d:ℤ)=rectangleSeed q T J h d := by
        unfold seedWidth rectangleSeed
        push_cast [Nat.cast_sub s1,Nat.cast_sub s2] <;> rfl
      have seedNon : 0≤rectangleSeed q T J h d := by rw [←seedEq]; exact Int.ofNat_zero_le _
      have fOn : k+r≤s ∧ 2*i+r≤J ∧ flatCharge w tau J (k,r,i,0)≤W :=
        ⟨valid.1,valid.2,wlim⟩
      simp only [ite_eq_left valid,flatWidth,ite_eq_left fOn,gradeEq,seedEq,←mul_assoc]
      have exactC := charge_cast w tau J k r i hw
      have rem : ((W-flatCharge w tau J (k,r,i,0):ℕ):ℤ)=W-rectangleCharge w tau J d k := by
        rw [Nat.cast_sub wlim,exactC]
      have a : ((W:ℤ)+1-rectangleCharge w tau J d k)≤2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ) := by
        omega
      have b : 2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ)≤((W:ℤ)+2-rectangleCharge w tau J d k) := by
        omega
      exact ⟨mul_le_mul_of_nonneg_right a seedNon,mul_le_mul_of_nonneg_right b seedNon⟩
    · have off : ¬(k+r≤s ∧ 2*i+r≤J ∧ flatCharge w tau J (k,r,i,0)≤W) :=
        fun h0 => valid ⟨h0.1,h0.2.1⟩
      simp [valid,flatWidth,off]
  constructor <;>
    apply Finset.sum_le_sum <;> intro k _ <;>
    apply Finset.sum_le_sum <;> intro r _ <;>
    apply Finset.sum_le_sum <;> intro i _
  · exact (bound k r i).1
  · exact (bound k r i).2

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearRectangle6407

-- merged module GradedShearAffineMoments6407
section Merged_GradedShearAffineMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open B6407HomogeneousShear
open B6407TotalDegree (diagonalTop diagonalTop_iff)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def diagonalIndexSum (s J d : ℕ) : ℕ :=
  cut J d*diagonalWidth s J d+diagonalWidth s J d*(diagonalWidth s J d-1)/2

def diagonalChargeSum (w s J d : ℕ) : ℕ :=
  w*d*diagonalWidth s J d-diagonalIndexSum s J d

def affineMomentAt (w s J d : ℕ) : Fin 8→ℕ :=
  let n := diagonalWidth s J d
  let e := cut J d
  let c := diagonalChargeSum w s J d
  ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]

def affineMoments (w s J len : ℕ) : Fin 8→ℕ :=
  ∑ d∈Finset.range len,affineMomentAt w s J d

private theorem sum_indices (s J d : ℕ) :
    (∑ k ∈ Finset.range (diagonalWidth s J d),(cut J d+k))=diagonalIndexSum s J d := by
  unfold diagonalIndexSum
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_range_id,mul_comm (diagonalWidth s J d) (cut J d)]

private theorem index_bound (w s J d : ℕ) (hw : 1≤w) (hs : 0<s) :
    diagonalIndexSum s J d≤w*d*diagonalWidth s J d := by
  rw [←sum_indices]
  calc
    _≤∑ _k ∈ Finset.range (diagonalWidth s J d),w*d := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := Finset.mem_range.mp hk
      unfold diagonalWidth at hi
      have kt : cut J d+k≤diagonalTop s d := by omega
      exact ((diagonalTop_iff hs).mp kt).1.trans (Nat.le_mul_of_pos_left _ hw)
    _=_ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]; ring

theorem rectangle_by_grade (w W s q T J tau h : ℕ) (a : ℤ) (hw : 1≤w) (hs : 0<s) :
    rectangleDimension w W s q T J tau h a =
    ∑ d∈Finset.range (J+s+1),
      (((W:ℤ)+a)*diagonalWidth s J d-diagonalChargeSum w s J d-(tau:ℤ)*cut J d*diagonalWidth s J d)*
        rectangleSeed q T J h d := by
  unfold rectangleDimension
  rw [shear_diagonal_sum s J hs
    (fun d k => ((W:ℤ)+a-rectangleCharge w tau J d k)*rectangleSeed q T J h d)]
  apply Finset.sum_congr rfl
  intro d _
  rw [←Finset.sum_mul]
  congr 1
  have idx := congrArg (fun z : ℕ => (z:ℤ)) (sum_indices s J d)
  push_cast at idx
  have up := index_bound w s J d hw hs
  have C : (diagonalChargeSum w s J d:ℤ)=
      (w:ℤ)*d*diagonalWidth s J d-diagonalIndexSum s J d := by
    unfold diagonalChargeSum
    push_cast [Nat.cast_sub up] <;> rfl
  rw [C,←idx]
  unfold rectangleCharge
  simp only [Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  ring

theorem rectangle_moment_formula (w W s q T J tau h : ℕ) (a : ℤ) (hw : 1≤w) (hs : 0<s) :
    let M := affineMoments w s J (J+s+1)
    rectangleDimension w W s q T J tau h a =
      ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
        ((T:ℤ)+1)*M 3 + q*M 4 + h*M 5 -
        tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7) := by
  rw [rectangle_by_grade w W s q T J tau h a hw hs]
  dsimp only [affineMoments]
  simp only [Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp [affineMomentAt,rectangleSeed]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

end Merged_GradedShearAffineMoments6407
end UnitOfGradedShearAffineMoments6407

-- Source unit B6410AffineMomentRanges.lean
section UnitOfB6410AffineMomentRanges
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)

def earlyNumerator (w n : ℤ) : Fin 8 → ℤ :=
  ![12*n*(n+1), 8*(n-1)*n*(n+1), 0, 4*(2*w-1)*(n-1)*n*(n+1),
    (2*w-1)*(n-1)*n*(n+1)*(3*n-2), 0, 0, 0]

private theorem earlyIncrement (w s J d : ℕ) (hw : 1 ≤ w) (hs : d ≤ s) (hj : d ≤ J)
    (i : Fin 8) :
    24 * ((affineMomentAt w s J d i : ℕ) : ℤ) =
      earlyNumerator w ((d:ℤ)+1) i - earlyNumerator w d i := by
  have cut0 : cut J d = 0 := Nat.sub_eq_zero_of_le hj
  have width : diagonalWidth s J d = d+1 := by
    simp [diagonalWidth, diagonalTop, min_eq_right hs, not_lt.mpr hs, cut0]
  have indices : diagonalIndexSum s J d = d*(d+1)/2 := by
    simp [diagonalIndexSum, cut0, width, Nat.mul_comm]
  have evenHalf : d*(d+1)/2*2 = d*(d+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
  have smaller : d*(d+1)/2 ≤ w*d*(d+1) :=
    (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
  have charge : 2*(diagonalChargeSum w s J d : ℤ) = (2*(w:ℤ)-1)*d*(d+1) := by
    unfold diagonalChargeSum
    rw [width, indices, Nat.cast_sub smaller]
    push_cast
    have hh := congrArg (fun k : ℕ => (k:ℤ)) evenHalf
    push_cast at hh
    linear_combination -hh
  fin_cases i <;> simp [affineMomentAt, earlyNumerator, width, cut0] <;>
    first | (ring <;> done) | (linear_combination 12*charge <;> done) | linear_combination 12*(d:ℤ)*charge

theorem earlyMomentPrefix (w s J n : ℕ) (hw : 1 ≤ w) (hs : n ≤ s+1) (hj : n ≤ J+1)
    (i : Fin 8) :
    24 * ((affineMoments w s J n i : ℕ) : ℤ) = earlyNumerator w n i := by
  induction n with
  | zero =>
    fin_cases i <;> simp [affineMoments, earlyNumerator]
  | succ n ih =>
    have step := earlyIncrement w s J n hw (by omega) (by omega) i
    have prev := ih (by omega) (by omega)
    have more : affineMoments w s J (n+1) = affineMoments w s J n + affineMomentAt w s J n := by
      simp [affineMoments, Finset.sum_range_succ]
    rw [more, Pi.add_apply, Nat.cast_add, Nat.cast_succ]
    linarith only [step, prev]

theorem earlyVectorReceipt (w s J n : ℕ) (hw : 1 ≤ w) (hs : n ≤ s+1) (hj : n ≤ J+1)
    (v : Fin 8 → ℕ) (hv : ∀ i, earlyNumerator w n i = 24*(v i : ℤ)) :
    affineMoments w s J n = v := by
  funext i
  have both := earlyMomentPrefix w s J n hw hs hj i
  rw [hv i] at both
  exact_mod_cast (by linarith only [both] : (affineMoments w s J n i : ℤ) = (v i : ℤ))

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)

def doubleRow (w d e n : ℤ) : Fin 8 → ℤ :=
  let c := 2*w*d*n - 2*e*n - n*(n-1)
  ![2*n, 2*d*n, 2*e*n, c, d*c, e*c, 2*e*d*n, 2*e*e*n]

theorem doubleMoment (w s J d : ℕ) (hw : 1 ≤ w) (i : Fin 8) :
    2*((affineMomentAt w s J d i : ℕ):ℤ) =
      doubleRow w d (cut J d) (diagonalWidth s J d) i := by
  let n := diagonalWidth s J d
  let e := cut J d
  have top : diagonalTop s d ≤ d := (Nat.sub_le _ _).trans (Nat.min_le_right _ _)
  have eBound : e ≤ d := Nat.sub_le _ _
  have room : n + e ≤ d+1 := by unfold n diagonalWidth e; omega
  have tri : n*(n-1)/2*2=n*(n-1) := by
    cases hn : n with
    | zero => decide
    | succ k =>
      simp only [Nat.succ_sub_one]
      simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
  have indexBound : diagonalIndexSum s J d ≤ w*d*n := by
    change e*n+n*(n-1)/2 ≤ w*d*n
    by_cases zero : n=0
    · simp [zero]
    have rng : e+(n-1)≤d := by omega
    have upper := Nat.mul_le_mul_right n rng
    have more := Nat.mul_le_mul_right (d*n) hw
    calc
      e*n+n*(n-1)/2 ≤ e*n+n*(n-1) := Nat.add_le_add_left (Nat.div_le_self _ _) _
      _ ≤ d*n := by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
      _ ≤ w*d*n := by simpa only [Nat.one_mul,Nat.mul_assoc] using more
  have charge : 2*(diagonalChargeSum w s J d : ℤ) =
      2*(w:ℤ)*d*n - 2*(e:ℤ)*n - (n:ℤ)*(n-1) := by
    change 2*((w*d*n-diagonalIndexSum s J d : ℕ):ℤ)=_
    rw [Nat.cast_sub indexBound]
    simp only [diagonalIndexSum, Nat.cast_add, Nat.cast_mul]
    change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
      2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
    by_cases hz : n=0
    · simp [hz]
    have hh : ((n*(n-1)/2:ℕ):ℤ)*2 = (n:ℤ)*(n-1) := by
      have H := congrArg (fun k : ℕ => (k:ℤ)) tri
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1≤n), Nat.cast_one] using H
    linear_combination -hh
  dsimp only [e,n] at charge
  fin_cases i <;> simp [affineMomentAt, doubleRow] <;>
    first | (ring <;> done) | (linear_combination charge <;> done) |
      (linear_combination (d:ℤ)*charge <;> done) | linear_combination (cut J d:ℤ)*charge

def cubicTotal (f : ℤ → ℤ) (k : ℤ) : ℤ :=
  24*k*f 0 + 12*k*(k-1)*(f 1-f 0) +
  4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
  k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)

def rowLine (w d e n ds es ns x : ℤ) : Fin 8 → ℤ :=
  doubleRow w (d+ds*x) (e+es*x) (n+ns*x)

private theorem rowLineStep (w d e n ds es ns k : ℤ) (i : Fin 8) :
    cubicTotal (fun x => rowLine w d e n ds es ns x i) (k+1) =
    cubicTotal (fun x => rowLine w d e n ds es ns x i) k + 24*rowLine w d e n ds es ns k i := by
  fin_cases i <;> simp [cubicTotal, rowLine, doubleRow] <;> ring

theorem certifyRowLine (w s J d j : ℕ) (b e n es ns : ℤ) (i : Fin 8) (hw : 1 ≤ w)
    (hd : (d:ℤ)=b+2*j) (he : (cut J d:ℤ)=e+es*j)
    (hn : (diagonalWidth s J d:ℤ)=n+ns*j) :
    2*((affineMomentAt w s J d i:ℕ):ℤ)=rowLine w b e n 2 es ns j i := by
  rw [doubleMoment w s J d hw i]
  unfold rowLine
  rw [←hd,←he,←hn]

theorem momentsNext (w s J a : ℕ) :
    affineMoments w s J (a+1)=affineMoments w s J a+affineMomentAt w s J a := by
  simp [affineMoments, Finset.sum_range_succ]

theorem pairInterval (w s J a k : ℕ) (e0 n0 e1 n1 es ns : ℤ) (i : Fin 8)
    (h0 : ∀ j<k, 2*((affineMomentAt w s J (a+2*j) i:ℕ):ℤ) =
      rowLine w a e0 n0 2 es ns j i)
    (h1 : ∀ j<k, 2*((affineMomentAt w s J (a+2*j+1) i:ℕ):ℤ) =
      rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) :
    48*((affineMoments w s J (a+2*k) i:ℕ):ℤ) =
    48*((affineMoments w s J a i:ℕ):ℤ) +
      cubicTotal (fun j => rowLine w a e0 n0 2 es ns j i) k +
      cubicTotal (fun j => rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k := by
  induction k with
  | zero => simp [cubicTotal]
  | succ k ih =>
    have base := ih (fun j h => h0 j (by omega)) (fun j h => h1 j (by omega))
    have evenRow := h0 k (by omega)
    have oddRow := h1 k (by omega)
    have evenDelta := rowLineStep w a e0 n0 2 es ns k i
    have oddDelta := rowLineStep w ((a:ℤ)+1) e1 n1 2 es ns k i
    rw [show a+2*(k+1)=a+2*k+1+1 by omega, momentsNext, Pi.add_apply, Nat.cast_add,
      momentsNext w s J (a+2*k), Pi.add_apply, Nat.cast_add, Nat.cast_succ]
    linarith only [base, evenRow, oddRow, evenDelta, oddDelta]

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

theorem extendPairReceipt (w s J a k : ℕ) (e0 n0 e1 n1 es ns : ℤ)
    (hw : 1 ≤ w) (v0 v1 : Fin 8 → ℕ) (hbase : affineMoments w s J a = v0)
    (h0 : ∀ j<k, (B6407HomogeneousShear.cut J (a+2*j):ℤ) = e0+es*j ∧
      (diagonalWidth s J (a+2*j):ℤ) = n0+ns*j)
    (h1 : ∀ j<k, (B6407HomogeneousShear.cut J (a+2*j+1):ℤ) = e1+es*j ∧
      (diagonalWidth s J (a+2*j+1):ℤ) = n1+ns*j)
    (hv : ∀ i, 48*(v0 i:ℤ) + cubicTotal (fun j => rowLine w a e0 n0 2 es ns j i) k +
      cubicTotal (fun j => rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k = 48*(v1 i:ℤ)) :
    affineMoments w s J (a+2*k) = v1 := by
  funext i
  have h := pairInterval w s J a k e0 n0 e1 n1 es ns i
    (fun j hj => certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
    (fun j hj => certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
  rw [hbase, hv i] at h
  exact_mod_cast (by linarith only [h] : (affineMoments w s J (a+2*k) i : ℤ) = (v1 i : ℤ))

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfB6410AffineMomentRanges

-- Source unit MixedGradedCleared6407.lean
section UnitOfMixedGradedCleared6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R]


/-- Native capture for mixed primary and miss powers. Regular order-two
misses use the tested slope resultant. Exceptional misses use the local
polynomial remainder and can have a different exponent at each site. -/
theorem cleared_from_solution {w W WF s q T H J : ℕ}
    (hw : 1<w) (hs : 1≤s)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (u : Global K w W s q T) (v : Aux K m k s 1 q T H)
    (proper : resultant F (source q T u) 1 s≠0)
    (qcap : (resultant F (source q T u) 1 s).natDegree≤J+4*s)
    (primary : ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
        localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
    (regTests : ∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s≤2*l+j → j≤J+4*s →
      ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
    (L : E→Fibre K)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (exTests : ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
      ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤J+4*s ∧
      excluded.card≤Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤W+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        W<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  classical
  let G := source q T u
  let Q := resultant F G 1 s
  have hw0 : 0<w := by omega
  obtain ⟨Gi,Gs,Gw,Gz⟩ := source_bounds hw0 u
  have Ftop : F.coeff 1≠0 := by rw [←slope,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr irr.ne_zero
  have ordR (i : I) : OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s) := by
    change OrdGE (resultant F G 1 s) (x i) (y i) _
    rw [heq]
    have p := ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
      (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
    simpa only [G,source,resultantOrder] using p
  have regOrd (r : R) : OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s) := by
    simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
      show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
  have loc (i : I) (hi : i∈regularSites) :
      C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q := by
    obtain ⟨r,hr,hb⟩ := cover i hi
    rw [←hr,←hb]
    apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
      slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
    rintro ⟨a,h⟩
    exact regF r (by simp [evalXAt,h])
  obtain ⟨excluded,loss,zcap,_,captures⟩ := capture_from_solution hw hs x y reg ex k m b br be er
    mark fc F heq height irr slope inv quartic ord kreg regF u v proper qcap primary regTests L exForm exTests
  obtain ⟨Q',qn,eq⟩ := factored x regularSites depth Q proper loc
  have ln := loc_ne x regularSites depth
  have qp : Q'.natDegree≤J+4*s := by
    change Q.natDegree≤J+4*s at qcap
    rw [eq,natDegree_mul ln qn] at qcap
    omega
  have weight : weightedSupportDegree Q' w+2*depth*regularSites.card≤W+s*(WF-(w-1)) := by
    have h : weightedSupportDegree Q w≤W+s*(WF-(w-1)) := by
      simpa only [one_mul] using
        weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
    rw [eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
    exact h
  refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩
  · intro i
    have hr := residual_line x regularSites depth i (y i) Q Q' qn eq
    have ho : resultantOrder (m i) (k i) s≤lineOrd Q (x i) (y i) :=
      (ordGE_iff proper _ _ _).mp (ordR i)
    omega
  · intro z hz P fits pd onF agree load
    have load' : W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) := by
      refine load.trans_le (Finset.sum_le_sum ?_)
      intro i _
      by_cases h : i∈fits
      · simp only [ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
      · simp only [ite_eq_right h,ite_eq_right (fun e => h ((agree i).mpr e)),le_refl]
    have root : BCHKSSubstitutionVanish.triEval Q z P=0 := captures z hz P pd onF load' 
    rw [eq,P64Cofactor.triEval_mul] at root
    exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)

end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfMixedGradedCleared6407

-- Source unit MixedGradedPricedCapture6407.lean
section UnitOfMixedGradedPricedCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K : Type} [Field K] [CharP K 2] {I R E : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]


private theorem generic_power (n : ℕ) (h : n≤5) :
    Bounds ((X:Fibre K)^n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
  rw [←map_pow,coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

theorem interpolate_cleared {w W WF s q T H J JB : ℕ}
    (hw : 1<w) (hs : 1≤s) (hH : H≤T) (hJB : W/(w-1)≤JB ∨ J+s≤JB)
    (x : I↪K) (y : I→K[X]) (reg : R→I) (ex : E→I)
    (regularSites : Finset I) (depth : ℕ)
    (k m b : I→ℕ) (br : R→ℕ) (be er : E→ℕ)
    (cover : ∀ i∈regularSites, ∃ r,reg r=i ∧ br r=depth)
    (mark : ∀ i,b i≠0 →
      (∃ r : R,reg r=i ∧ br r=b i) ∨ (∃ r : E,ex r=i ∧ be r=b i))
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤H)
    (irr : Irreducible F) (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (fweight : wdeg w F≤WF) (hwf : w-1≤WF)
    (quartic : (F.coeff 1).natDegree=4)
    (ord : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j,(F.coeff j).natDegree≤5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b≠0)
    (hy : ∀ i,(y i).natDegree≤q)
    (d : K[X][X]) (dn : d≠0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree=4)
    (kreg : ∀ r,k (reg r)=2)
    (regF : ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
    (L : E→Fibre K) (db : E→ℕ)
    (hd : ∀ i,db i≤JB) (hLne : ∀ i,L i≠0)
    (er5 : ∀ i,er i≤5) (hL : ∀ i,Bounds (L i) 0 (db i) H)
    (exForm : ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
      (X:Fibre K)^(er r)*L r)
    (surplus : (∑ i,Fintype.card (Seeds (m i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
        Fintype.card (ExceptionalRows E s JB T H be)+
        Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K)) (excluded : Finset K),Q'≠0 ∧ Q'.natDegree≤J+4*s ∧
      excluded.card≤Fintype.card R*H ∧
      (∀ j a,((Q'.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q' w+2*depth*regularSites.card≤W+s*(WF-(w-1)) ∧
      (∀ i,resultantOrder (m i) (k i) s≤
        lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
      ∀ z∉excluded,∀ (P : K[X]) (fits : Finset I),P.natDegree≤w → evalContact (evalZContact F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (x i)=(y i).eval z) →
        W<(∑ i,if i∈fits then 2*m i else 2*b i) →
        BCHKSSubstitutionVanish.triEval Q' z P=0 := by
  obtain ⟨u,v,proper,capG,primary,rtests,etests⟩  := interpolate_with_support hw hs hH hJB x y hy k m reg ex br be
    fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X:Fibre K)^er i) L db hd hLne
    (fun i => generic_power (er i) (er5 i)) hL surplus
  have gs := (source_bounds ((by decide : 0<1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree≤J+4*s :=
    B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_solution hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests

end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end UnitOfMixedGradedPricedCapture6407

-- Source unit TotalDegreeBudgetBridge6407.lean
section UnitOfTotalDegreeBudgetBridge6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem
open B6402MixedDegree B6402LocalMoments B6402RegularSystem B6402FilteredJets
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem seeds_exact (m s q T : ℕ) (room : q*(s+2*m)≤T+1) :
    Fintype.card (Seeds m s q T)+q*localMoment m s=rankKerD m s*(T+1) := by
  have card : Fintype.card (Seeds m s q T)=
      ∑ e : LocalBasisIdx m s,(T+1-q*localWeight e.val) := by
    simp only [Seeds,Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro e _
    exact Fintype.card_fin _
  rw [←local_moment,card]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  calc
    _ = ∑ _e : LocalBasisIdx m s,(T+1) := by
      apply Finset.sum_congr rfl
      intro e _
      exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (B6402Moments.local_grade_le m s e)).trans room)
    _ = _ := by simp [nsmul_eq_mul,card_localBasisIdx,card_localBasisFinset,Nat.cast_id]

theorem slots_mono (w W W' s q T J : ℕ) (hw : 0<w) (le : W≤W') :
    Fintype.card (TotalSlots w W s q T J)≤Fintype.card (TotalSlots w W' s q T J) := by
  let lift (e : KerDIdx w W s) : KerDIdx w W' s := ⟨e.val,by
    rcases e with ⟨⟨k,r,b,a⟩,mem⟩
    obtain ⟨r0,s0,cap⟩ := (mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp mem
    exact (mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mpr ⟨r0,s0,cap.trans le⟩⟩
  let f (i : TotalSlots w W s q T J) : TotalSlots w W' s q T J :=
    ⟨⟨lift i.val.1,i.val.2⟩,i.property⟩
  apply Fintype.card_le_of_injective f
  intro i j eq
  obtain ⟨⟨p,x⟩,hp⟩ := i
  obtain ⟨⟨r,z⟩,hr⟩ := j
  have eu := congrArg (fun a : TotalSlots w W' s q T J => a.val.1.val) eq
  have hpr : p=r := Subtype.ext eu
  subst r
  have el := congrArg (fun a : TotalSlots w W' s q T J => a.val.2.val) eq
  have hz : x=z := Fin.ext el
  subst z
  rfl

def feeRows (m s b J : ℕ) : ℕ := b*(J+s-2*m+1)+b*(b-1)

def Arithmetic (n w W WF m s b J q T H : ℕ) : Prop :=
  n*(rankKerD m s*(T+1)+feeRows m s b J*(T+s*H+1))+
    (T-H+1)*volume w (W-WF) (s-1) (J-5)+q*moment w W s J+
      n*(q*localMoment (m-2) (s-1)) <
  (T+1)*volume w W s J+n*(rankKerD (m-2) (s-1)*(T-H+1))+
    q*moment w (W-WF) (s-1) (J-5)+n*(q*localMoment m s)

theorem budget_of_arithmetic {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    (F : ContactPoly (Polynomial K)) (w W WF m s b J q T H : ℕ)
    (hw : 0<w) (size : 2*m≤J+s) (bm : b≤m)
    (slope : F.natDegree=1) (td : totalDegree F=5) (wt : WF≤wdeg w F) (hz : mixed q F=H)
    (roomS : q*J≤T+1) (roomC : q*(J-5)≤T-H+1)
    (roomP : q*(s+2*m)≤T+1) (roomA : q*((s-1)+2*(m-2))≤T-H+1)
    (budget : Arithmetic (Fintype.card I) w W WF m s b J q T H) :
    TotalSurplus (I:=I) F w W s q T H m b J := by
  unfold TotalSurplus
  rw [td,hz,card_tests m s b J _ size bm]
  let n := Fintype.card I
  let V := Fintype.card (TotalSlots w W s q T J)
  let C := Fintype.card (TotalSlots w (W-WF) (s-1) q (T-H) (J-5))
  have hC : Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-H) (J-5))≤C :=
    slots_mono w _ _ _ _ _ _ hw (Nat.sub_le_sub_left wt _)
  have hV := totalSlots_card w W s q T J hw roomS
  have hG := totalSlots_card w (W-WF) (s-1) q (T-H) (J-5) hw roomC
  have hP0 := seeds_exact m s q T roomP
  have hA0 := seeds_exact (m-2) (s-1) q (T-H) roomA
  have hP := congrArg (n*·) hP0
  have hA := congrArg (n*·) hA0
  rw [Nat.mul_add] at hP hA
  unfold Arithmetic at budget
  have b0 : n*(Fintype.card (Seeds m s q T)+feeRows m s b J*(T+s*H+1))+C <
      V+n*Fintype.card (Seeds (m-2) (s-1) q (T-H)) := by
    rw [Nat.mul_add]
    rw [Nat.mul_add] at budget
    change V+q*moment w W s J=(T+1)*volume w W s J at hV
    change C+q*moment w (W-WF) (s-1) (J-5)=(T-H+1)*volume w (W-WF) (s-1) (J-5) at hG
    have bn : n=Fintype.card I := rfl
    simp only [←bn] at budget
    omega
  exact (Nat.add_le_add_left hC _).trans_lt b0

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end UnitOfTotalDegreeBudgetBridge6407

-- Source unit CrossCompanionMoments6432.lean
section UnitOfCrossCompanionMoments6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12776

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2369 : affineMoments 1048575 2368 18647 2369 = ![2807265, 4431735680, 0, 4647005024788160, 8254242675279969200, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18647 : affineMoments 1048575 2368 18647 18647 = ![41361708, 409542549572, 0, 429436031062768124, 5364402857693359886504, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2368 18647 2369 8139 0 2368 0 2369 0 0 (by decide) _ _ sourcePrefix2369
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18648 : affineMoments 1048575 2368 18647 18648 = ![41364076, 409586705668, 0, 429482332038328796, 5365266231984639737288, 0, 0, 0] := by
  rw [show (18648 : ℕ) = 18647 + 1 by decide, momentsNext, sourcePrefix18647]
  decide +kernel

theorem source_moments : affineMoments 1048575 2368 18647 21016 = ![44167788, 464081988132, 2214464800, 486624718421890524, 6476849112159536635224, 46048801280621355920, 43915604714240, 2622479588640] := by
  apply extendPairReceipt 1048575 2368 18647 18648 1184 1 2368 2 2366 2 (-2) (by decide) _ _ sourcePrefix18648
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2368 : affineMoments 1048575 2367 18643 2368 = ![2804896, 4426125888, 0, 4641122739946656, 8240313424775287728, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18644 : affineMoments 1048575 2367 18643 18644 = ![41338326, 409239078822, 0, 429117819268032624, 5359552418982166247754, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2367 18643 2368 8138 0 2367 0 2368 0 0 (by decide) _ _ cofactorPrefix2368
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix21010 : affineMoments 1048575 2367 18643 21010 = ![44139670, 463676196102, 2211661088, 486199215099387792, 6469700944899943352058, 45980063433822707280, 43850051126336, 2618053462752] := by
  apply extendPairReceipt 1048575 2367 18643 18644 1183 1 2366 2 2366 2 (-2) (by decide) _ _ cofactorPrefix18644
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2367 18643 21011 = ![44139670, 463676196102, 2211661088, 486199215099387792, 6469700944899943352058, 45980063433822707280, 43850051126336, 2618053462752] := by
  rw [show (21011 : ℕ) = 21010 + 1 by decide, momentsNext, cofactorPrefix21010]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 685, 19140957963, 100, 174, 430392, 6991871146, 19141072052 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6388 28119 29907819783 147175932 q (806400088 * q)
      (5639095020997706554 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6388_2368 : rankKerD 6388 2368 = 80960816738 ∧ localMoment 6388 2368 = 412928342971060 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6388_2367 : rankKerD 6388 2367 = 80932328062 ∧ localMoment 6388 2367 = 412752336119404 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6389_2368 : rankKerD 6389 2368 = 80988276535 ∧ localMoment 6389 2368 = 413121676634840 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6387_2367 : rankKerD 6387 2367 = 80904883410 ∧ localMoment 6387 2367 = 412559144578216 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7428_2368 : rankKerD 7428 2368 = 112078311978 ∧ localMoment 7428 2368 = 648469209971460 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7426_2367 : rankKerD 7426 2367 = 111973182973 ∧ localMoment 7426 2367 = 647671380694638 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8185_2368 : rankKerD 8185 2368 = 137950197269 ∧ localMoment 8185 2368 = 867173040116896 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8182_2367 : rankKerD 8182 2367 = 137791928275 ∧ localMoment 8182 2367 = 865853932717626 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear
end UnitOfCrossCompanionMoments6432

-- Source unit CrossCompanionPayer6432.lean
section UnitOfCrossCompanionPayer6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12776

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  rw [hsum]
  ring

noncomputable def excTwo {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i : I => f.k i = 2 ∧ exceptional f i

private theorem excTwo_eq_exceptions {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = (B6407LabelAlphabet.exceptions f).card := rfl

private theorem excTwo_card_eq {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = exceptionalCount f := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i) = regular f := by unfold B regular; rw [Finset.filter_filter]
  have e : B.filter (exceptional f) = excTwo f := by unfold B excTwo; rw [Finset.filter_filter]
  rw [s, e] at eq
  have hec : exceptionalCount f = B.card - (regular f).card := rfl
  omega

private theorem tail_col_sum : (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1)) = 2369 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 21015 + 5 * i + 1)) = 49786904 := by
  decide +kernel

private theorem tail_debt (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2368 21015 T H (fun _ => 1)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2368 21015 T H (fun _ => 1) (fun _ => 2)) ≤
      n * (4738 * ((T : ℤ) + 1) + 49786904 * H) := by
  have single :
      (∑ i : Fin 1, (((testBox 2368 21015 T H i.val).card : ℤ) - (auxBox 2368 21015 T H 2 i.val).card)) ≤
        4738 * ((T : ℤ) + 1) + 49786904 * H := by
    have hsum : (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (21015 + 5 * (i : ℤ) + 1) * H)) =
        4738 * ((T : ℤ) + 1) + 49786904 * H := by
      have hsplit : (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (21015 + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range 1, ((2368 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 21015 + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold testBox auxBox; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ 21015 + 5 * i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((2368 : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 2368 21015 T H (fun _ => 1)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 1, ((testBox 2368 21015 T H i.val).card : ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 2368 21015 T H (fun _ => 1) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 1, ((auxBox 2368 21015 T H 2 i.val).card : ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (6388 * A + 1040 * (regular f).card + 1797 * (three f).card + 1 * (excTwo f).card) - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  6388 + (if i ∈ regular f then 1040 else 0) + (if i ∈ three f then 1797 else 0) + (if i ∈ excTwo f then 1 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  (if i ∈ regular f then 1040 else 0) + (if i ∈ excTwo f then 1 else 0)

def affineWeight (n₀ n₁ n₃ E : ℤ) : ℤ :=
  (23259581575 : ℤ) - 2080 * (n₀ + n₁) + 1514 * n₃ - 2078 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2368 : ℤ) * (T + 1) - q * (localMoment m 2368) -
    ((rankKerD (m - k) 2367 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2367))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 806303000 * q
  (W + 1) * ((T + 1) * 44167788 - q * 464081988132 - h * 2214464800) -
    (T + 1) * 486624718421890524 + q * 6476849112159536635224 + h * 46048801280621355920 -
    tau * ((T + 1) * 2214464800 - q * 43915604714240 - h * 2622479588640)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 806303000 * q
  (W - WF + 2) * ((T - H + 1) * 44139670 - q * 463676196102 - h * 2211661088) -
    (T - H + 1) * 486199215099387792 + q * 6469700944899943352058 + h * 45980063433822707280 -
    tau * ((T - H + 1) * 2211661088 - q * 43850051126336 - h * 2618053462752)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 806303000 * q
  n₀ * localCost q T H 6388 0 +
  n₁ * localCost q T H 6388 1 +
  nₑ * localCost q T H 6389 2 +
  nᵣ * localCost q T H 7428 2 +
  n₃ * localCost q T H 8185 3 +
  nᵣ * (feeRows 7428 2368 1040 18647) * ((T : ℤ) + 2368 * H + 1) +
  nₑ * (4738 * ((T : ℤ) + 1) + 49786904 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def AffinePassH41 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  1048575 * (18647 + 2368) + 2368 * tau ≤ affineWeight n₀ n₁ n₃ E ∧
  1048575 * (18647 + 2368 - 5) + 2367 * tau ≤ affineWeight n₀ n₁ n₃ E - (t + 5242874) ∧
  0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
  0 < rawMargin q (41*q) 0 t n₀ n₁ n₃ E tau ∧
  0 < rawMargin q (41*q) (36*q) t n₀ n₁ n₃ E tau

attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hv : 0 ≤ n₃) (he : 0 ≤ E) (hz : 0 ≤ tau)
    (plane : t + 2 * (n₀ + n₁) ≤ 467199) (ec : E + 3*n₃ ≤ 179966)
    (middle38 : 1000*t+1360*(n₀+n₁) ≤ 306700000+1051*n₃) (upper : t ≤ 364126) (ht : tau ≤ t)
    (row : 281376 * 1000000 ≤ 1000000*t + 2486881*n₀ + 1243338*n₁ - 1104114*n₃ - 63521*tau) :
    AffinePassH41 q t n₀ n₁ n₃ E tau := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,middle38,upper,ht]
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,middle38,upper,ht]
  all_goals
    rcases hq with rfl | rfl <;>
      norm_num [rawMargin, affineWeight, sourcePart, cofactorPart, groupedDebt,
        localCost, feeRows, B6402InterpolationPrice.regularCost,
        local_6388_2368.1, local_6388_2368.2,
        local_6388_2367.1, local_6388_2367.2,
        local_6389_2368.1, local_6389_2368.2,
        local_6387_2367.1, local_6387_2367.2,
        local_7428_2368.1, local_7428_2368.2,
        local_7426_2367.1, local_7426_2367.2,
        local_8185_2368.1, local_8185_2368.2,
        local_8182_2367.1, local_8182_2367.2] <;>
      linarith only [row,hn0,hn1,hv,he,hz]

theorem raw_margin_positive_H41 (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (hlo : 5 * q ≤ H) (hhi : H ≤ 41 * q) (hseed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E tau : ℤ) (pass : AffinePassH41 q t n₀ n₁ n₃ E tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨_, _, c0, c1, c2⟩ := pass
  have p0 : 0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau := c0
  have p1 : 0 < rawMargin q (41 * q) 0 t n₀ n₁ n₃ E tau := c1
  have p2 : 0 < rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E tau := c2
  have eq : 36 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E tau =
      (41 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (41 * q) 0 t n₀ n₁ n₃ E tau +
      (h : ℤ) * rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E tau := by
    unfold rawMargin sourcePart cofactorPart groupedDebt localCost; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 ≤ 41 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 36 * (q : ℤ)) bad
  rcases (show 0 < 41 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p0; have bp := mul_nonneg b p1.le; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_pos e p1; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_nonneg b p1.le; have cp := mul_pos e p2; omega

private theorem weight_affine (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (6388 * 1479141 + 1040 * nr + 1797 * n₃ + 1 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ n₃ E := by
  have pos : 1 ≤ 2 * (6388 * 1479141 + 1040 * nr + 1797 * n₃ + 1 * E) := by omega
  zify [pos]; unfold affineWeight; omega

private theorem uniform_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i) =
        (if i ∈ Az then 2 * 6388 else 0) +
        (if i ∈ regular f then 2 * 1040 else 0) +
        (if i ∈ three f then 2 * 1797 else 0) +
        (if i ∈ excTwo f then 2 * 1 else 0) := by
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f <;> by_cases hT : i ∈ three f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, hT, hE, ite_true, ite_false, primaryDepth]
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, nt, hE, ite_true, ite_false, missDepth]
  have hsum (S : Finset I) (c : ℕ) : (∑ i : I, if i ∈ S then c else 0) = S.card * c := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  simp only [split, Finset.sum_add_distrib, hsum]
  unfold weight; have hA : A = 1479141 := rfl; rw [hA] at many ⊢
  exact (fun a r t e (ha : 1479141 ≤ a) =>
    (by omega : 2 * (6388 * 1479141 + 1040 * r + 1797 * t + 1 * e) - 1 <
      a * (2 * 6388) + r * (2 * 1040) + t * (2 * 1797) + e * (2 * 1)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (6388 + r + t + e) k 2368 ≤ l + 2 * r) :
    (2 * 6388 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 2368 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_numeric (w wf nr nt ne : ℕ) (h1 : wf ≤ 5607000) (h2 : ne + 3 * nt ≤ 179966)
    (h3 : w + 2 * 1040 * nr ≤ 2 * (6388 * 1479141 + 1040 * nr + 1797 * nt + 1 * ne) - 1 + 2368 * (wf - 1048574)) :
    w ≤ 29907819783 := by
  have h4 := Nat.sub_le_sub_right h1 1048574
  have h5 := h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ h4))
  norm_num at h5
  linarith only [h2,h5,Nat.zero_le ne]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5607000) (charge : (excTwo f).card + 3 * (three f).card ≤ 179966)
    (wt : weightedSupportDegree Q wY + 2 * 1040 * (regular f).card ≤ weight f + 2368 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 29907819783 := by
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt
  unfold weight at wt
  have hA : A = 1479141 := rfl
  rw [hA] at wt
  exact cleaned_weight_numeric _ _ _ _ _ hi charge wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 179966)
    (wt : weightedSupportDegree Q wY + 2 * 1040 * (regular f).card ≤ weight f + 2368 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 2368 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2080 else 0))
    (gapHi : G_val f.WF f.k Az < 62001) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (6388 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 147175932 := by
  classical
  have site (i : I) :
      (12776 : ℤ) + (if i ∈ three f then (3594 : ℤ) else 0) + (if i ∈ excTwo f then (2 : ℤ) else 0) + 2368 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 1040 else 0) (if i ∈ three f then 1797 else 0)
      (if i ∈ excTwo f then 1 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 2080 * ((regular f).card : ℤ) ≤
      2 * (6388 * 1479141 + 1040 * ((regular f).card : ℤ) + 1797 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 + 2368 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (6388 * 1479141 + 1040 * (regular f).card + 1797 * (three f).card + 1 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (6388 * 1479141 + 1040 * r + 1797 * t + 1 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (6388 * 1479141 + 1040 * ((regular f).card : ℤ) + 1797 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1479141 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 62000 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 179966 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (6388 : ℤ) * ((Az.card : ℤ) - (1479141 : ℕ)) ≤ (147175932 : ℕ)
  push_cast at sumL hG ⊢; linarith only [wI, sumL, hG, hEC, hFitExc]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 6388 0 +
      (count f.k 1 : ℤ) * localCost q T H 6388 1 +
      (exceptionalCount f : ℤ) * localCost q T H 6389 2 +
      ((regular f).card : ℤ) * localCost q T H 7428 2 +
      (count f.k 3 : ℤ) * localCost q T H 8185 3 := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := excTwo f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 6388 0 else 0) +
      (if i ∈ s1 then localCost q T H 6388 1 else 0) +
      (if i ∈ s2e then localCost q T H 6389 2 else 0) +
      (if i ∈ s2r then localCost q T H 7428 2 else 0) +
      (if i ∈ s3 then localCost q T H 8185 3 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notexc (h : f.k i ≠ 2) : i ∉ excTwo f := fun he => h (Finset.mem_filter.mp he).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nt := notthree (by decide)
      by_cases hex : exceptional f i
      · have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 hex
        have he : i ∈ excTwo f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        simp [s0, s1, s2e, s2r, s3, hki, nr, he, nt, primaryDepth]
      · have hr : i ∈ regular f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        have he : i ∉ excTwo f := fun h => hex (Finset.mem_filter.mp h).2.2
        simp [s0, s1, s2e, s2r, s3, hki, hr, he, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, ht, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  dsimp only [s0, s1, s2e, s2r, s3]
  rw [excTwo_card_eq]; rfl

private theorem sum_int_sub {α : Type*} (s : Finset α) (f g : α → ℕ) :
    (∑ i ∈ s, ((f i : ℤ) - (g i : ℤ))) = ((∑ i ∈ s, f i : ℕ) : ℤ) - ((∑ i ∈ s, g i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem enum_finset (S : Finset I) :
    ∃ r : Fin S.card → I, (∀ j, r j ∈ S) ∧ (∀ i ∈ S, ∃ j, r j = i) := by
  classical
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 7428 ∧ missDepth f i = 1040 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  have ne : i ∉ excTwo f := fun he => fibre.2 (Finset.mem_filter.mp he).2.2
  refine ⟨fibre.1, fibre.2, ?_, ?_⟩
  · simp [primaryDepth, h, nt, ne]
  · simp [missDepth, h, ne]

private theorem exc_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ excTwo f) : f.k i = 2 ∧ exceptional f i ∧ missDepth f i = 1 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 fibre.2
  exact ⟨fibre.1, fibre.2, by simp [missDepth, nr, h]⟩

private theorem exc_tail {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ excTwo f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (Polynomial.X : Fibre K) ^ (2 + 1) * L := by
  obtain ⟨k, ex, _⟩ := exc_site f i hi
  obtain ⟨L, n, b, e⟩ := exceptional_fibre f height i ex
  rw [k] at b e; exact ⟨L, n, b, e⟩

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 9226 := by
  unfold primaryDepth; split_ifs <;> omega

private theorem partition_counts {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 ∧
    (three f).card = count f.k 3 := by
  classical
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card; intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  refine ⟨?_, h3⟩
  have hec : exceptionalCount f = count f.k 2 - (regular f).card := rfl
  exact (fun a b c d r e (h1 : 2097152 = a + b + c + d) (h2 : r ≤ c) (h3 : e = c - r) =>
    (by omega : a + b + d + r + e = 2097152)) _ _ _ _ _ _ sumk regs hec

private theorem three_mem {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) {i : I} (hi : i ∈ three f) :
    f.k i = 3 := (Finset.mem_filter.mp hi).2

attribute [local irreducible] excTwo regular three count exceptionalCount

private theorem hT_aux {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) : H ≤ 806303000 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5607000) :
    wf ≤ 2 * (6388 * 1479141 + 1040 * r + 1797 * t + 1 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hseed : h + 5 * q ≤ H) :
    q * (18647 + 2368) + h * 2368 ≤ 806303000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hseed : h + 5 * q ≤ H) :
    q * (18647 + 2368 - 5) + h * 2367 ≤ 806303000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 9226) :
    q * (2368 + 2 * pd) ≤ 806303000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hd : pd ≤ 9226) :
    q * (2367 + 2 * (pd - k)) ≤ 806303000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q)
    (h1 : d ≤ 806303000 * q + 2368 * H) : d ≤ 806400088 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

theorem payment_of_affine_H41 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5607000) (n3 : (three f).card ≤ 59988)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 62001)
    (pass : AffinePassH41 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (5639095020997706554 * q + 2097152 * (41 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 806303000 * q
  have height : H ≤ 41 * q := window.height
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 179966 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) := by
    unfold weight; have hA : A = 1479141 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (18647 + 2368) + 2368 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1479141 := rfl; rw [hA]
    exact wf_le_weight_aux hi
  have roomC : 1048575 * (18647 + 2368 - 5) + 2367 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this
    apply Int.ofNat_le.mp; push_cast [Nat.cast_sub hWF_le]; linarith only [this]
  have sr : q * (18647 + 2368) + h * 2368 ≤ T + 1 := sr_bound_aux hq height hseed
  have cr : q * (18647 + 2368 - 5) + h * 2367 ≤ T - H + 1 := cr_bound_aux hq height hseed
  have lowG : rectangleDimension 1048575 (weight f) 2368 q T 18647 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 2368 q T 18647 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 2368 q T 18647 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 2368 q T 18647 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) :=
    nr_eq_aux part
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 2368 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 2367 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (2368 + 2 * primaryDepth f i) ≤ T + 1 := r1_bound_aux hq hd
    have r2 : q * (2367 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := r2_bound_aux hq height hd
    have a := seeds_exact (primaryDepth f i) 2368 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 2367 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 7428 2368 1040 18647) * ((T : ℤ) + 2368 * H + 1) +
        (exceptionalCount f : ℤ) * (4738 * ((T : ℤ) + 1) + 49786904 * H)) <
      rectangleDimension 1048575 (weight f) 2368 q T 18647 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 7428 2368 1040 18647 (T + 2368 * H)) : ℤ) =
      (feeRows 7428 2368 1040 18647 : ℤ) * ((T : ℤ) + 2368 * H + 1) := by
    rw [B6402RegularSystem.card_tests 7428 2368 1040 18647 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have td := (tail_debt (excTwo f).card T H hT).trans_eq (by rw [excTwo_card_eq])
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 2368 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 7428 2368 1040 18647 (T + 2368 * H)) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2368 21015 T H (fun _ => 1)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 2368 q T 18647 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 2367 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2368 21015 T H (fun _ => 1) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; push_cast at budget td ⊢; linarith only [lowG, highG, budget, td]
  obtain ⟨r, rmem, ronto⟩ := enum_finset (regular f)
  obtain ⟨e, emem, eonto⟩ := enum_finset (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 2368 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2368 1040 18647 (T + 2368 * H))) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2368 21015 T H (fun _ => 1)) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 2367 q (T - mixed q f.F) 18643 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 2368 q T 18647 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 2367 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2368 21015 T H (fun _ => 1) (fun _ => 2)) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2368 1040 18647 (T + 2368 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 7428 2368 1040 18647 (T + 2368 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2368 1040 18647 (T + 2368 * H)) =
          Fintype.card (B6402RegularSystem.Tests 7428 2368 1040 18647 (T + 2368 * H)) :=
        fun j => card_tests_congr (facts j).2.2.1 _ _ _ _
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    have gc : Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 2367 q (T - mixed q f.F) 18643 d.natDegree h) =
        Fintype.card (GradedSlots wY (weight f - f.WF) 2367 q (T - H) 18643 d.natDegree h) :=
      card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (1040 : ℕ) = 1040 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ 1040 = missDepth f i) ∨ (∃ j, e j = i ∧ 1 = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (regular_site f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site f i he).2.2.symm⟩
    · simp [missDepth, hr, he] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 18647) (JB := 21015) (by decide : 1 < wY) (by decide) hT (Or.inr (by decide))
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1040 f.k (primaryDepth f) (missDepth f)
    (fun _ => 1040) (fun _ => 1) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => by decide) Ln (fun _ => by decide) Lb Lf num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (41 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 806400088 * q := fun j a =>
    upper_bound_aux hq height (sc j a)
  have hcharge : (excTwo f).card + 3 * (three f).card ≤ 179966 := by
    rw [excTwo_eq_exceptions,h3]
    have he : count f.k 3 = (B6407LabelAlphabet.forced f).card := by unfold count B6407LabelAlphabet.forced; rfl
    rw [he]
    have ch := window.charge
    unfold B6407LabelAlphabet.charge at ch
    omega
  have qw : weightedSupportDegree Q wY ≤ 29907819783 := cleaned_weight hi hcharge wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'; rw [← dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact three_mem f hi'
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨dz⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := dz.message ▸ dz.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← dz.message, ← dz.contact]; unfold B6407Table4Common.KerD45Data.F; exact dz.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← dz.fitSet, dz.fullFits, dz.message, dz.received]
    have many : A ≤ (Az z).card := dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (uniform_load f (Az z) many (forced z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (6388 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 147175932 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 5639095020997706554 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 6388 28119 (806400088 * q) 29907819783 147175932
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost


end ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear
end UnitOfCrossCompanionPayer6432

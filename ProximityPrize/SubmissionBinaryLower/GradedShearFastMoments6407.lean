import ProximityPrize.SubmissionBinaryLower.GradedShearSource6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
import Mathlib.Algebra.BigOperators.Intervals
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

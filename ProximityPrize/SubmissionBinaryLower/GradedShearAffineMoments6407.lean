import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GradedShearFastMoments6407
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

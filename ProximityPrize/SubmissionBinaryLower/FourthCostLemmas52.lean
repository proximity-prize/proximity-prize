import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432

section Batch68PackOfH16TotalMomentReceipts6407
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open B6401QuotInterp B6402SeedCoordinates
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def spatialWidth (w W s J k r i:ℕ):ℕ:=
 let charge:=k*(w-1)+r*w+2*i*w
 if k+r≤ s∧k+r+2*i≤ J∧charge≤ W then (W-charge)/2+1 else 0
theorem spatialWidth_iff (w W s J k r i x:ℕ):
  x< spatialWidth w W s J k r i ↔
   k+r≤ s∧k+r+2*i≤ J∧k*(w-1)+r*w+2*i*w+2*x≤ W:=by
 unfold spatialWidth
 dsimp only
 split_ifs with h
 ·obtain ⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 ·constructor
  ·intro
   omega
  ·rintro ⟨hs,hj,hw⟩
   exact (h ⟨hs,hj,by omega⟩).elim
abbrev Book (w W s q T J:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (spatialWidth w W s J k.val r.val i.val) × Fin (T+1-q*(k.val+r.val+2*i.val))
noncomputable def bookEquiv (w W s q T J:ℕ) (hw:0< w):
  TotalSlots w W s q T J ≃ Book w W s q T J where
 toFun a:=by
  obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩:=a
  obtain ⟨hr,hs,hw'⟩:=(mem_kerDIdxFinset_iff w W s hw k r i x).mp mem
  have hj:k+r+2*i≤ J:=by change 2*i+r+k≤ J at cap;omega
  have castZ:z.val< T+1-q*(k+r+2*i):=by
   have zr:=z.isLt
   change z.val< T+1-q*(2*i+r+k) at zr
   rwa [show k+r+2*i=2*i+r+k by omega]
  exact ⟨⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩,
   ⟨⟨x,(spatialWidth_iff w W s J k r i x).mpr ⟨hs,hj,hw'⟩⟩,⟨z.val,castZ⟩⟩⟩
 invFun a:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  have hh:x< spatialWidth w W s J k r i:=hx
  obtain ⟨hs,hj,hw'⟩:=(spatialWidth_iff w W s J k r i x).mp hh
  let e:KerDIdx w W s:=⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s hw _ _ _ _).mpr ⟨hr,hs,hw'⟩⟩
  have hz':z< width q T e:=by
   change z< T+1-q*(k+r+2*i) at hz
   change z< T+1-q*(2*i+r+k)
   rwa [show 2*i+r+k=k+r+2*i by omega]
  have grade':grade e.val≤ J:=by change 2*i+r+k≤ J;omega
  exact ⟨⟨e,⟨z,hz'⟩⟩,grade'⟩
 left_inv a:=by
  obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩:=a
  rfl
 right_inv a:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  rfl
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open scoped BigOperators
theorem mixed_convert_ranges (s J:ℕ) (f:ℕ→ℕ→ℕ→ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
def linearDimension (w W s q T J correction:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2, ∑ i∈Finset.range (J/2+1),
  if k+r≤ s∧k+r+2*i≤ J then
   (W-(k*(w-1)+r*w+2*i*w)+correction)*(T+1-q*(k+r+2*i))
  else 0
theorem linearDimension_bounds (w W s q T J:ℕ) (hw:0< w) (room:w*J≤ W):
  linearDimension w W s q T J 1≤2*Fintype.card (TotalSlots w W s q T J) ∧
  2*Fintype.card (TotalSlots w W s q T J)≤linearDimension w W s q T J 2:=by
 classical
 have eq:Fintype.card (TotalSlots w W s q T J) =
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2, ∑ i∈Finset.range (J/2+1),
    spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)):=by
  rw[Fintype.card_congr (bookEquiv w W s q T J hw)]
  simp only[Book,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact mixed_convert_ranges s J (fun k r i=> spatialWidth w W s J k r i*(T+1-q*(k+r+2*i)))
 rw[eq]
 simp only[linearDimension,Finset.mul_sum]
 have bounds (k r i:ℕ):
   (if k+r≤ s∧k+r+2*i≤ J then
    (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0) ≤
     2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ∧
   2*(spatialWidth w W s J k r i*(T+1-q*(k+r+2*i))) ≤
   (if k+r≤ s∧k+r+2*i≤ J then
    (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0):=by
  by_cases valid:k+r≤ s∧k+r+2*i≤ J
  ·have ht:=Nat.mul_le_mul_right w valid.2
   have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
   have hc:k*(w-1)+r*w+2*i*w≤(k+r+2*i)*w:=by
    rw[add_mul,add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have weight:k*(w-1)+r*w+2*i*w≤ W:=
    hc.trans (ht.trans (by simpa only [Nat.mul_comm] using room))
   have on:k+r≤ s∧k+r+2*i≤ J∧k*(w-1)+r*w+2*i*w≤ W:=
    ⟨valid.1,valid.2,weight⟩
   simp only[ite_eq_left valid,spatialWidth,ite_eq_left on,←mul_assoc]
   constructor<;>apply Nat.mul_le_mul_right<;>omega
  ·have neg: ¬(k+r≤ s∧k+r+2*i≤ J∧k*(w-1)+r*w+2*i*w≤ W):=
    fun hh=> valid ⟨hh.1,hh.2.1⟩
   simp[valid,spatialWidth,neg]
 constructor <;>
  apply Finset.sum_le_sum<;>intro k _ <;>
  apply Finset.sum_le_sum<;>intro r _ <;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact (bounds k r i).1
 ·exact (bounds k r i).2
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open scoped BigOperators
def diagonalTop (s d:ℕ):ℕ:=min s d-(if s< d∧(d-s)%2=1 then 1 else 0)
theorem diagonalTop_iff {s d k:ℕ} (hs:0< s):
  k≤ diagonalTop s d↔k≤ d∧k+(d-k)%2≤ s:=by
 unfold diagonalTop
 by_cases h:s< d∧(d-s)%2=1
 ·rw[if_pos h,min_eq_left (by omega:s≤ d)]
  constructor
  ·intro hk
   omega
  ·rintro ⟨hk,hr⟩
   by_contra hn
   have e:k=s:=by omega
   rw[e,h.2] at hr
   omega
 ·rw[if_neg h,Nat.sub_zero]
  constructor
  ·intro hk
   have hk':=le_min_iff.mp hk
   by_cases e:k=s
   ·subst k
    have hz:(d-s)%2=0:=by omega
    omega
   ·omega
  ·rintro ⟨hk,hr⟩
   exact le_min (by omega) hk
private abbrev OldBlock (s J:ℕ):=
 { a:Fin (s+1) × Fin 2 × Fin (J/2+1) //
  a.1.val+a.2.1.val≤ s∧a.1.val+a.2.1.val+2*a.2.2.val≤ J }
private abbrev DiagonalBlock (s J:ℕ):=Σ d:Fin (J+1),Fin (diagonalTop s d.val+1)
def diagonalEquiv (s J:ℕ) (hs:0< s):OldBlock s J ≃ DiagonalBlock s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  obtain ⟨h₁,h₂⟩:=a.property
  change k+r≤ s at h₁
  change d≤ J at h₂
  have hr:r<2:=a.val.2.1.isLt
  have e:(d-k)%2=r:=by dsimp[d];omega
  exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((diagonalTop_iff hs).mpr ⟨by dsimp[d];omega,e.symm ▸ h₁⟩)⟩⟩
 invFun a:=by
  let d:=a.1.val
  let k:=a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=(diagonalTop_iff hs).mp (Nat.le_of_lt_succ a.2.isLt)
  change k≤ d∧k+r≤ s at hh
  have hd:d≤ J:=a.1.isLt |> Nat.le_of_lt_succ
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have e:k+r+2*i=d:=by dsimp[r,i];omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  apply Prod.ext
  ·apply Fin.ext
   rfl
  ·apply Prod.ext
   ·apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)%2=r.val
    have:=r.isLt
    omega
   ·apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)/2=i.val
    have:=r.isLt
    omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a
  have hh:=(diagonalTop_iff hs).mp (Nat.le_of_lt_succ k.isLt)
  have e:k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·exact (Fin.heq_ext_iff (congrArg (fun a=> diagonalTop s a+1) e)).mpr rfl
theorem diagonal_sum (s J:ℕ) (hs:0< s) (f:ℕ→ℕ→ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
   if k.val+r.val≤ s∧k.val+r.val+2*i.val≤ J then f (k.val+r.val+2*i.val) k.val else 0)=
   ∑ d:Fin (J+1),∑ k:Fin (diagonalTop s d.val+1),f d.val k.val:=by
 classical
 have e:=Fintype.sum_equiv (diagonalEquiv s J hs)
  (fun t:OldBlock s J=> f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:DiagonalBlock s J=> f t.1.val t.2.val)
  (fun _=> rfl)
 rw[Fintype.sum_sigma] at e
 have eq:(∑ t:OldBlock s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
   ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
    if t.1.val+t.2.1.val≤ s∧t.1.val+t.2.1.val+2*t.2.2.val≤ J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[← Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=>
    t.1.val+t.2.1.val≤ s∧t.1.val+t.2.1.val+2*t.2.2.val≤ J)
   (fun t=> f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[eq,Fintype.sum_prod_type] at e
 simpa only [Fintype.sum_prod_type] using e
theorem linearDimension_diagonal (w W s q T J c:ℕ) (hs:0< s) (w':1≤ w) (room:w*J≤ W):
  linearDimension w W s q T J c =
   ∑ d∈Finset.range (J+1),
    let a:=diagonalTop s d
    ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d):=by
 classical
 let f (d k:ℕ):=(W-w*d+c+k)*(T+1-q*d)
 unfold linearDimension
 rw[← mixed_convert_ranges]
 calc
  _ = ∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
    if k.val+r.val≤ s∧k.val+r.val+2*i.val≤ J
    then f (k.val+r.val+2*i.val) k.val else 0:=by
   apply Finset.sum_congr rfl
   intro k _
   apply Finset.sum_congr rfl
   intro r _
   apply Finset.sum_congr rfl
   intro i _
   by_cases h:k.val+r.val≤ s∧k.val+r.val+2*i.val≤ J
   ·simp only[ite_eq_left h,f]
    have t:w*(k.val+r.val+2*i.val)≤ W:=(Nat.mul_le_mul_left _ h.2).trans room
    have c':w*(k.val+r.val+2*i.val) =
      k.val*(w-1)+r.val*w+2*i.val*w+k.val:=by
     have h':=Nat.mul_sub_left_distrib k.val w 1
     rw[Nat.mul_one] at h'
     have hk:=Nat.mul_le_mul_left k.val w'
     rw[mul_one] at hk
     rw[mul_add,mul_add,show w*k.val=k.val*w by ring,
      show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
     omega
    exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
   ·simp[h]
  _ = ∑ d:Fin (J+1),∑ k:Fin (diagonalTop s d.val+1),f d.val k.val:=
   diagonal_sum s J hs f
  _=_:=by
   rw[Fin.sum_univ_eq_sum_range (fun d=> ∑ k:Fin (diagonalTop s d+1),f d k) (J+1)]
   apply Finset.sum_congr rfl
   intro d _
   rw[Fin.sum_univ_eq_sum_range]
   change (∑ k∈Finset.range (diagonalTop s d+1),(W-w*d+c+k)*(T+1-q*d))=_
   rw[←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_range_id]
   rw[Nat.add_sub_cancel,Nat.mul_comm (diagonalTop s d+1)]
   simp only[Nat.cast_id]
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open scoped BigOperators
def gradeCount (s d:ℕ):ℕ:=diagonalTop s d+1
def gradeCharge (w s d:ℕ):ℕ:=
 w*d*gradeCount s d-(diagonalTop s d)*gradeCount s d/2
def momentsAt (w s d:ℕ):ℕ×ℕ×ℕ×ℕ:=
 (gradeCount s d,d*gradeCount s d,gradeCharge w s d,d*gradeCharge w s d)
def moments (w s n:ℕ):ℕ×ℕ×ℕ×ℕ:=
 ∑ d∈Finset.range n,momentsAt w s d
theorem dimension_eq_moments (w W s q T J c:ℕ) (hs:0< s) (hw:1≤ w)
  (room:w*J≤ W) (gradeRoom:q*J≤ T+1):
  let m:=moments w s (J+1)
  linearDimension w W s q T J c+(W+c)*q*m.2.1+(T+1)*m.2.2.1 =
  (W+c)*(T+1)*m.1+q*m.2.2.2:=by
 rw[linearDimension_diagonal w W s q T J c hs hw room]
 have p1:((moments w s (J+1)).1) = ∑ d∈Finset.range (J+1),gradeCount s d:=by
  exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
 have p2:((moments w s (J+1)).2.1) = ∑ d∈Finset.range (J+1),d*gradeCount s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
 have p3:((moments w s (J+1)).2.2.1) = ∑ d∈Finset.range (J+1),gradeCharge w s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 have p4:((moments w s (J+1)).2.2.2) = ∑ d∈Finset.range (J+1),d*gradeCharge w s d:=by
  exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 dsimp only
 rw[p1,p2,p3,p4]
 simp only[Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d hd
 have dj:d≤ J:=Nat.le_of_lt_succ (Finset.mem_range.mp hd)
 let n:=gradeCount s d
 let a:=diagonalTop s d
 let C:=gradeCharge w s d
 have a0:a≤ d:=(diagonalTop_iff hs).mp (le_refl a) |>.1
 have n0:a*(a+1)/2≤ w*d*n:=by
  apply (Nat.div_le_self _ _).trans
  change a*n≤ w*d*n
  exact Nat.mul_le_mul_right _ (a0.trans (Nat.le_mul_of_pos_left _ hw))
 have ch:C+a*(a+1)/2=w*d*n:=Nat.sub_add_cancel n0
 have cw:W-w*d+w*d=W:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans room)
 have cg:T+1-q*d+q*d=T+1:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans gradeRoom)
 have l:(a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n:=by
  change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
  rw[add_assoc,add_comm _ C,ch,mul_comm n,←add_mul,
   add_right_comm (W-w*d) c (w*d),cw]
 change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
  (W+c)*(T+1)*n+q*(d*C)
 have fact:=congrArg (fun x:ℕ=> x*(T+1-q*d)) l
 rw[Nat.add_mul] at fact
 have ga:=congrArg (fun x:ℕ=> (W+c)*n*x) cg
 have gb:=congrArg (C*·) cg
 rw[Nat.mul_add] at ga gb
 ring_nf at fact ga gb ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
end ProximityPrize.SubmissionBinaryLower.B6407H16Moments
end
end
end Batch68PackOfH16TotalMomentReceipts6407

section Batch68FourthCostLemmas52
set_option linter.all false

section UnitGroupOfCrossCompanionPayer6432
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6401QuotInterp B6402SeedCoordinates
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6401QuotInterp B6402SeedCoordinates
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def seedWidth (q T J h d:ℕ):ℕ:=T+1-q*d-h*cut J d
private theorem width_tax (q T J h d v:ℕ) (grade:v=d-cut J d)
  (room:cut J d*(q+h)≤ T):
  T-cut J d*(q+h)+1-q*v=seedWidth q T J h d:=by
 have eq:cut J d*(q+h)+q*v=q*d+h*cut J d:=by
  have e:cut J d+v=d:=by unfold cut at *;omega
  calc
   _=q*(cut J d+v)+h*cut J d:=by ring
   _=_:=by rw[e]
 unfold seedWidth
 omega
noncomputable def gradedWidthEquiv (w W s q T J t h:ℕ):
  GradedSlots w W s q T J t h ≃
   (e:ShearSlots w W s J t) × Fin (seedWidth q T J h e.1.val) where
 toFun:=by
  rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩
  change B6402SeedCoordinates.grade e.val=d.val.val-cut J d.val.val at ge
  let z:ShearSlots w W s J t:=⟨d.val,⟨e,⟨by
   unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine ⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val< T-cut J d.val.val*(q+h)+1-q*B6402SeedCoordinates.grade e.val at hk
  rwa [width_tax q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro ⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain ⟨ge,ws,sl⟩:=he
  have ek:B6402SeedCoordinates.grade e.val=d.val-cut J d.val:=by
   unfold B6402SeedCoordinates.grade B6407HomogeneousShear.grade at *
   omega
  have time:cut J d.val*(q+h)≤ T:=by
   have eq:cut J d.val*(q+h)+q*B6402SeedCoordinates.grade e.val=q*d.val+h*cut J d.val:=by
    have de:cut J d.val+B6402SeedCoordinates.grade e.val=d.val:=by
     unfold cut at *
     omega
    calc
     _=q*(cut J d.val+B6402SeedCoordinates.grade e.val)+h*cut J d.val:=by ring
     _=_:=by rw[de]
   have hk:=k.isLt
   change k.val< seedWidth q T J h d.val at hk
   unfold seedWidth at hk
   omega
  let dd:Grades w W s q T J t h:=⟨d,ws,sl,time⟩
  refine ⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val< T-cut J d.val*(q+h)+1-q*B6402SeedCoordinates.grade e.val
  rw[width_tax q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro ⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
theorem gradedSlots_card (w W s q T J t h:ℕ):
  Fintype.card (GradedSlots w W s q T J t h)=
   ∑ e:ShearSlots w W s J t,seedWidth q T J h e.1.val:=by
 rw[Fintype.card_congr (gradedWidthEquiv w W s q T J t h),Fintype.card_sigma]
 simp only[Fintype.card_fin]
def gradedCount (w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))
theorem gradedCount_card (w W s q T J t h:ℕ) (hw:1< w):
  Fintype.card (GradedSlots w W s q T J t h)=gradedCount w W s q T J t h:=by
 rw[gradedSlots_card]
 let E:=(flatSlotsEquiv w W s J t hw).trans (flatToNested w W s J t hw)
 have e (u:NestedSlots w W s J t):
   ((E.symm u:ShearSlots w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have eq:=Fintype.sum_equiv E.symm
  (fun u:NestedSlots w W s J t=> seedWidth q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:ShearSlots w W s J t=> seedWidth q T J h z.1.val) (fun u=> by rw[e])
 rw[←eq]
 simp only[NestedSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold gradedCount
 have inner (k r:ℕ):
   (∑ b:Fin (J/2+1),flatWidth w W s J t k r b.val*seedWidth q T J h (k+(2*b.val+r)))=
   ∑ b∈Finset.range (J/2+1),flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=> flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 have middle (k:ℕ):
   (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r.val b*seedWidth q T J h (k+(2*b+r.val)))=
   ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=> ∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 simp_rw[inner,middle]
 exact Fin.sum_univ_eq_sum_range
  (fun k:ℕ=> ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) (s+1)
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407TotalDegree (diagonalTop diagonalTop_iff mixed_convert_ranges)
open B6407HomogeneousShear (cut)
open scoped BigOperators
def diagonalWidth (s J d:ℕ):=diagonalTop s d+1-cut J d
private abbrev ShearBlock (s J:ℕ):=
 {a:Fin (s+1) × Fin 2 × Fin (J/2+1) //
  a.1.val+a.2.1.val≤ s∧2*a.2.2.val+a.2.1.val≤ J}
private abbrev GradeBlock (s J:ℕ):=Σ d:Fin (J+s+1),Fin (diagonalWidth s J d.val)
private def shearDiagonalEquiv (s J:ℕ) (hs:0< s):ShearBlock s J ≃ GradeBlock s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  have ok:=a.property
  change k+r≤ s∧2*i+r≤ J at ok
  have hr:r<2:=a.val.2.1.isLt
  have eq:(d-k)%2=r:=by dsimp[d];omega
  have kd:k≤ d:=by dsimp[d];omega
  have top:=(diagonalTop_iff hs).mpr ⟨kd,eq.symm ▸ ok.1⟩
  have lo:cut J d≤ k:=by unfold cut;dsimp[d];omega
  refine ⟨⟨d,?_⟩,⟨k-cut J d,?_⟩⟩
  ·dsimp[d]
   omega
  ·change k-cut J d< diagonalTop s d+1-cut J d
   omega
 invFun a:=by
  let d:=a.1.val
  let k:=cut J d+a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=a.2.isLt
  change a.2.val< diagonalTop s d+1-cut J d at hh
  have kt:k≤ diagonalTop s d:=by dsimp[k];omega
  obtain ⟨kd,kr⟩:=(diagonalTop_iff hs).mp kt
  change k+r≤ s at kr
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r≤ J:=by
   have h:d-J≤ k:=by change cut J d≤ k;dsimp[k];omega
   omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  let d:=k.val+r.val+2*i.val
  have hlo:cut J d≤ k.val:=by
   have h:=p.2
   change 2*i.val+r.val≤ J at h
   unfold cut
   dsimp[d]
   omega
  have he:cut J d+(k.val-cut J d)=k.val:=by omega
  have rr:=r.isLt
  apply Prod.ext
  ·exact Fin.ext he
  ·apply Prod.ext
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))%2=r.val
    rw[he]
    dsimp[d]
    omega
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))/2=i.val
    rw[he]
    dsimp[d]
    omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a
  let x:=cut J d.val+k.val
  have h:=k.isLt
  change k.val< diagonalTop s d.val+1-cut J d.val at h
  have ht:x≤ diagonalTop s d.val:=by dsimp[x];omega
  have kh:=(diagonalTop_iff hs).mp ht
  have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·apply (Fin.heq_ext_iff (congrArg (diagonalWidth s J) e)).mpr
   change x-cut J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
   rw[e]
   dsimp[x]
   omega
private theorem convert_rectangles {M:Type} [AddCommMonoid M] (s J:ℕ) (f:ℕ→ℕ→ℕ→ M):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
theorem shear_diagonal_sum {M:Type} [AddCommMonoid M] (s J:ℕ) (hs:0< s) (f:ℕ→ℕ→ M):
  (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
   if k+r≤ s∧2*i+r≤ J then f (k+r+2*i) k else 0)=
  ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (diagonalWidth s J d),f d (cut J d+k):=by
 classical
 rw[←convert_rectangles]
 have e:=Fintype.sum_equiv (shearDiagonalEquiv s J hs)
  (fun t:ShearBlock s J=> f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:GradeBlock s J=> f t.1.val (cut J t.1.val+t.2.val))
  (fun t=> by
   have hh:=t.property.2
   have h:cut J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)≤ t.val.1.val:=by unfold cut;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
   change f d t.val.1.val=f d (cut J d+(t.val.1.val-cut J d))
   rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have old:(∑ t:ShearBlock s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
   ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
    if t.1.val+t.2.1.val≤ s∧2*t.2.2.val+t.2.1.val≤ J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[←Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=> t.1.val+t.2.1.val≤ s∧2*t.2.2.val+t.2.1.val≤ J)
   (fun t=> f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[old] at e
 simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=> ∑ k:Fin (diagonalWidth s J d),f d (cut J d+k)) (J+s+1)] at e
 have inner (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=> f d (cut J d+k)) (diagonalWidth s J d)
 simp_rw[inner] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407HomogeneousShear
open scoped BigOperators
set_option maxHeartbeats 1800000
def rectangleCharge (w tau J d k:ℕ):ℤ:=(w:ℤ)*d-k+tau*cut J d
def rectangleSeed (q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*cut J d
def rectangleDimension (w W s q T J tau h:ℕ) (rounding:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r≤ s∧2*i+r≤ J then
   ((W:ℤ)+rounding-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
  else 0
private theorem charge_cast (w tau J k r i:ℕ) (hw:1< w):
  (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k:=by
 have w1:1≤ w:=hw.le
 unfold flatCharge rectangleCharge grade
 push_cast [Nat.cast_sub w1]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
theorem rectangle_bounds (w W s q T J tau h:ℕ) (hw:1< w)
  (spatialRoom:w*(J+s)+tau*s≤ W) (seedRoom:q*(J+s)+h*s≤ T+1):
  rectangleDimension w W s q T J tau h 1≤2*(gradedCount w W s q T J tau h:ℤ) ∧
  2*(gradedCount w W s q T J tau h:ℤ)≤rectangleDimension w W s q T J tau h 2:=by
 classical
 unfold rectangleDimension gradedCount
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have bound (k r i:ℕ):
   (if k+r≤ s∧2*i+r≤ J then
    ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0) ≤
    2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) ∧
   2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) ≤
    (if k+r≤ s∧2*i+r≤ J then
    ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0):=by
  by_cases valid:k+r≤ s∧2*i+r≤ J
  ·let d:=k+r+2*i
   have gradeEq:k+(2*i+r)=d:=by dsimp[d];omega
   have du:d≤ J+s:=by dsimp[d];omega
   have eu:cut J d≤ s:=by unfold cut;omega
   have wbase:k*(w-1)+r*w+2*i*w≤ w*d:=by
    have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have wlim:flatCharge w tau J (k,r,i,0)≤ W:=by
    unfold flatCharge grade
    rw[gradeEq]
    simp only[mul_zero,add_zero]
    exact (Nat.add_le_add wbase le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left tau eu)).trans spatialRoom)
   have sl:q*d+h*cut J d≤ T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans seedRoom
   have s1:q*d≤ T+1:=by omega
   have s2:h*cut J d≤ T+1-q*d:=by omega
   have seedEq:(seedWidth q T J h d:ℤ)=rectangleSeed q T J h d:=by
    unfold seedWidth rectangleSeed
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have seedNon:0≤ rectangleSeed q T J h d:=by rw[←seedEq];exact Int.ofNat_zero_le _
   have fOn:k+r≤ s∧2*i+r≤ J∧flatCharge w tau J (k,r,i,0)≤ W:=
    ⟨valid.1,valid.2,wlim⟩
   simp only[ite_eq_left valid,flatWidth,ite_eq_left fOn,gradeEq,seedEq,←mul_assoc]
   have exactC:=charge_cast w tau J k r i hw
   have rem:((W-flatCharge w tau J (k,r,i,0):ℕ):ℤ)=W-rectangleCharge w tau J d k:=by
    rw[Nat.cast_sub wlim,exactC]
   have a:((W:ℤ)+1-rectangleCharge w tau J d k)≤2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ)≤((W:ℤ)+2-rectangleCharge w tau J d k):=by
    omega
   exact ⟨mul_le_mul_of_nonneg_right a seedNon,mul_le_mul_of_nonneg_right b seedNon⟩
  ·have off: ¬(k+r≤ s∧2*i+r≤ J∧flatCharge w tau J (k,r,i,0)≤ W):=
    fun h0=> valid ⟨h0.1,h0.2.1⟩
   simp[valid,flatWidth,off]
 constructor <;>
  apply Finset.sum_le_sum<;>intro k _ <;>
  apply Finset.sum_le_sum<;>intro r _ <;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact (bound k r i).1
 ·exact (bound k r i).2
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open B6407HomogeneousShear
open B6407TotalDegree (diagonalTop diagonalTop_iff)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def diagonalIndexSum (s J d:ℕ):ℕ:=
 cut J d*diagonalWidth s J d+diagonalWidth s J d*(diagonalWidth s J d-1)/2
def diagonalChargeSum (w s J d:ℕ):ℕ:=
 w*d*diagonalWidth s J d-diagonalIndexSum s J d
def affineMomentAt (w s J d:ℕ):Fin 8→ℕ:=
 let n:=diagonalWidth s J d
 let e:=cut J d
 let c:=diagonalChargeSum w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def affineMoments (w s J len:ℕ):Fin 8→ℕ:=
 ∑ d∈Finset.range len,affineMomentAt w s J d
private theorem sum_indices (s J d:ℕ):
  (∑ k∈Finset.range (diagonalWidth s J d),(cut J d+k))=diagonalIndexSum s J d:=by
 unfold diagonalIndexSum
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (diagonalWidth s J d) (cut J d)]
private theorem index_bound (w s J d:ℕ) (hw:1≤ w) (hs:0< s):
  diagonalIndexSum s J d≤ w*d*diagonalWidth s J d:=by
 rw[←sum_indices]
 calc
  _≤∑ _k∈Finset.range (diagonalWidth s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k hk
   have hi:=Finset.mem_range.mp hk
   unfold diagonalWidth at hi
   have kt:cut J d+k≤ diagonalTop s d:=by omega
   exact ((diagonalTop_iff hs).mp kt).1.trans (Nat.le_mul_of_pos_left _ hw)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
theorem rectangle_by_grade (w W s q T J tau h:ℕ) (a:ℤ) (hw:1≤ w) (hs:0< s):
  rectangleDimension w W s q T J tau h a =
  ∑ d∈Finset.range (J+s+1),
   (((W:ℤ)+a)*diagonalWidth s J d-diagonalChargeSum w s J d-(tau:ℤ)*cut J d*diagonalWidth s J d)*
    rectangleSeed q T J h d:=by
 unfold rectangleDimension
 rw[shear_diagonal_sum s J hs
  (fun d k=> ((W:ℤ)+a-rectangleCharge w tau J d k)*rectangleSeed q T J h d)]
 apply Finset.sum_congr rfl
 intro d _
 rw[←Finset.sum_mul]
 congr 1
 have idx:=congrArg (fun z:ℕ=> (z:ℤ)) (sum_indices s J d)
 push_cast at idx
 have up:=index_bound w s J d hw hs
 have C:(diagonalChargeSum w s J d:ℤ)=
   (w:ℤ)*d*diagonalWidth s J d-diagonalIndexSum s J d:=by
  unfold diagonalChargeSum
  push_cast [Nat.cast_sub up]<;>rfl
 rw[C,←idx]
 unfold rectangleCharge
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
theorem rectangle_moment_formula (w W s q T J tau h:ℕ) (a:ℤ) (hw:1≤ w) (hs:0< s):
  let M:=affineMoments w s J (J+s+1)
  rectangleDimension w W s q T J tau h a =
   ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
    ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
    tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by
 rw[rectangle_by_grade w W s q T J tau h a hw hs]
 dsimp only[affineMoments]
 simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 simp[affineMomentAt,rectangleSeed]
 ring
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)
def earlyNumerator (w n:ℤ):Fin 8→ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private theorem earlyIncrement (w s J d:ℕ) (hw:1≤w) (hs:d≤s) (hj:d≤J)
  (i:Fin 8):
  24*((affineMomentAt w s J d i:ℕ):ℤ) =
   earlyNumerator w ((d:ℤ)+1) i-earlyNumerator w d i:=by
 have cut0:cut J d=0:=Nat.sub_eq_zero_of_le hj
 have width:diagonalWidth s J d=d+1:=by
  simp[diagonalWidth,diagonalTop,min_eq_right hs,not_lt.mpr hs,cut0]
 have indices:diagonalIndexSum s J d=d*(d+1)/2:=by
  simp[diagonalIndexSum,cut0,width,Nat.mul_comm]
 have evenHalf:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have smaller:d*(d+1)/2≤w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
 have charge:2*(diagonalChargeSum w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold diagonalChargeSum
  rw[width,indices,Nat.cast_sub smaller]
  push_cast
  have hh:=congrArg (fun k:ℕ=> (k:ℤ)) evenHalf
  push_cast at hh
  linear_combination -hh
 fin_cases i<;>simp[affineMomentAt,earlyNumerator,width,cut0] <;>
  first | (ring<;>done) | (linear_combination 12*charge<;>done) | linear_combination 12*(d:ℤ)*charge
theorem earlyMomentPrefix (w s J n:ℕ) (hw:1≤w) (hs:n≤s+1) (hj:n≤J+1)
  (i:Fin 8):
  24*((affineMoments w s J n i:ℕ):ℤ)=earlyNumerator w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[affineMoments,earlyNumerator]
 | succ n ih=>
  have step:=earlyIncrement w s J n hw (by omega) (by omega) i
  have prev:=ih (by omega) (by omega)
  have more:affineMoments w s J (n+1)=affineMoments w s J n+affineMomentAt w s J n:=by
   simp[affineMoments,Finset.sum_range_succ]
  rw[more,Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[step,prev]
theorem earlyVectorReceipt (w s J n:ℕ) (hw:1≤w) (hs:n≤s+1) (hj:n≤J+1)
  (v:Fin 8→ℕ) (hv: ∀ i,earlyNumerator w n i=24*(v i:ℤ)):
  affineMoments w s J n=v:=by
 funext i
 have both:=earlyMomentPrefix w s J n hw hs hj i
 rw[hv i] at both
 exact_mod_cast (by linarith only[both]:(affineMoments w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open scoped BigOperators
open B6407TotalDegree (diagonalTop)
open B6407HomogeneousShear (cut)
def doubleRow (w d e n:ℤ):Fin 8→ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
theorem doubleMoment (w s J d:ℕ) (hw:1≤w) (i:Fin 8):
  2*((affineMomentAt w s J d i:ℕ):ℤ) =
   doubleRow w d (cut J d) (diagonalWidth s J d) i:=by
 let n:=diagonalWidth s J d
 let e:=cut J d
 have top:diagonalTop s d≤d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have eBound:e≤d:=Nat.sub_le _ _
 have room:n+e≤d+1:=by unfold n diagonalWidth e;omega
 have tri:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=> decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have indexBound:diagonalIndexSum s J d≤w*d*n:=by
  change e*n+n*(n-1)/2≤w*d*n
  by_cases zero:n=0
  ·simp[zero]
  have rng:e+(n-1)≤ d:=by omega
  have upper:=Nat.mul_le_mul_right n rng
  have more:=Nat.mul_le_mul_right (d*n) hw
  calc
   e*n+n*(n-1)/2≤e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _≤d*n:=by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
   _≤w*d*n:=by simpa only [Nat.one_mul,Nat.mul_assoc] using more
 have charge:2*(diagonalChargeSum w s J d:ℤ) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-diagonalIndexSum s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub indexBound]
  simp only[diagonalIndexSum,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases hz:n=0
  ·simp[hz]
  have hh:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=> (k:ℤ)) tri
   simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1≤ n),Nat.cast_one] using H
  linear_combination -hh
 dsimp only[e,n] at charge
 fin_cases i<;>simp[affineMomentAt,doubleRow] <;>
  first | (ring<;>done) | (linear_combination charge<;>done) |
   (linear_combination (d:ℤ)*charge<;>done) | linear_combination (cut J d:ℤ)*charge
def cubicTotal (f:ℤ→ℤ) (k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0) +
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def rowLine (w d e n ds es ns x:ℤ):Fin 8→ℤ:=
 doubleRow w (d+ds*x) (e+es*x) (n+ns*x)
private theorem rowLineStep (w d e n ds es ns k:ℤ) (i:Fin 8):
  cubicTotal (fun x=> rowLine w d e n ds es ns x i) (k+1) =
  cubicTotal (fun x=> rowLine w d e n ds es ns x i) k+24*rowLine w d e n ds es ns k i:=by
 fin_cases i<;>simp[cubicTotal,rowLine,doubleRow]<;>ring
theorem certifyRowLine (w s J d j:ℕ) (b e n es ns:ℤ) (i:Fin 8) (hw:1≤w)
  (hd:(d:ℤ)=b+2*j) (he:(cut J d:ℤ)=e+es*j)
  (hn:(diagonalWidth s J d:ℤ)=n+ns*j):
  2*((affineMomentAt w s J d i:ℕ):ℤ)=rowLine w b e n 2 es ns j i:=by
 rw[doubleMoment w s J d hw i]
 unfold rowLine
 rw[←hd,←he,←hn]
theorem momentsNext (w s J a:ℕ):
  affineMoments w s J (a+1)=affineMoments w s J a+affineMomentAt w s J a:=by
 simp[affineMoments,Finset.sum_range_succ]
theorem pairInterval (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ) (i:Fin 8)
  (h0: ∀ j< k,2*((affineMomentAt w s J (a+2*j) i:ℕ):ℤ) =
   rowLine w a e0 n0 2 es ns j i)
  (h1: ∀ j< k,2*((affineMomentAt w s J (a+2*j+1) i:ℕ):ℤ) =
   rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i):
  48*((affineMoments w s J (a+2*k) i:ℕ):ℤ) =
  48*((affineMoments w s J a i:ℕ):ℤ) +
   cubicTotal (fun j=> rowLine w a e0 n0 2 es ns j i) k +
   cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k:=by
 induction k with
 | zero=> simp[cubicTotal]
 | succ k ih=>
  have base:=ih (fun j h=> h0 j (by omega)) (fun j h=> h1 j (by omega))
  have evenRow:=h0 k (by omega)
  have oddRow:=h1 k (by omega)
  have evenDelta:=rowLineStep w a e0 n0 2 es ns k i
  have oddDelta:=rowLineStep w ((a:ℤ)+1) e1 n1 2 es ns k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,momentsNext,Pi.add_apply,Nat.cast_add,
   momentsNext w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[base,evenRow,oddRow,evenDelta,oddDelta]
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
theorem extendPairReceipt (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ)
  (hw:1≤w) (v0 v1:Fin 8→ℕ) (hbase:affineMoments w s J a=v0)
  (h0: ∀ j< k,(B6407HomogeneousShear.cut J (a+2*j):ℤ)=e0+es*j ∧
   (diagonalWidth s J (a+2*j):ℤ)=n0+ns*j)
  (h1: ∀ j< k,(B6407HomogeneousShear.cut J (a+2*j+1):ℤ)=e1+es*j ∧
   (diagonalWidth s J (a+2*j+1):ℤ)=n1+ns*j)
  (hv: ∀ i,48*(v0 i:ℤ)+cubicTotal (fun j=> rowLine w a e0 n0 2 es ns j i) k +
   cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k=48*(v1 i:ℤ)):
  affineMoments w s J (a+2*k)=v1:=by
 funext i
 have h:=pairInterval w s J a k e0 n0 e1 n1 es ns i
  (fun j hj=> certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
  (fun j hj=> certifyRowLine _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
 rw[hbase,hv i] at h
 exact_mod_cast (by linarith only[h]:(affineMoments w s J (a+2*k) i:ℤ)=(v1 i:ℤ))
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
section
open B6402ExceptionalSystem B6402ExceptionalFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem cleared_from_solution {w W WF s q T H J:ℕ}
  (hw:1< w) (hs:1≤ s)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree≤ J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s≤2*l+j→j≤ J+4*s →
   ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E→ Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (B6402ExceptionalInterpolation.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=source_bounds hw0 u
 have Ftop:F.coeff 1≠0:=by rw[←slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[←hr,←hb]
  apply B6402RegularLocator.regular_locator F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=capture_from_solution hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v proper qcap primary regTests L exForm exTests
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree≤ J+4*s:=by
  change Q.natDegree≤ J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)):=by
  have h:weightedSupportDegree Q w≤ W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    weightedSupportDegree_resultant_le F G w WF W 1 s fweight Gw (by simpa using hwf)
  rw[eq,weightedSupportDegree_mul _ _ _ ln qn,weighted_locator,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,quotient_seed Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=residual_line x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s≤ lineOrd Q (x i) (y i):=
   (ordGE_iff proper _ _ _).mp (ordR i)
  omega
 ·intro z hz P fits pd onF agree load
  have load':W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF load'
  rw[eq,P64Cofactor.triEval_mul] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
section
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem generic_power (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem interpolate_cleared {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=interpolate_with_support hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> generic_power (er i) (er5 i)) hL surplus
 have gs:=(source_bounds ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact cleared_from_solution hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem
open B6402MixedDegree B6402LocalMoments B6402RegularSystem B6402FilteredJets
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
theorem seeds_exact (m s q T:ℕ) (room:q*(s+2*m)≤ T+1):
  Fintype.card (Seeds m s q T)+q*localMoment m s=rankKerD m s*(T+1):=by
 have card:Fintype.card (Seeds m s q T)=
   ∑ e:LocalBasisIdx m s,(T+1-q*localWeight e.val):=by
  simp only[Seeds,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Fintype.card_fin _
 rw[←local_moment,card]
 rw[Finset.mul_sum,←Finset.sum_add_distrib]
 calc
  _ = ∑ _e:LocalBasisIdx m s,(T+1):=by
   apply Finset.sum_congr rfl
   intro e _
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (B6402Moments.local_grade_le m s e)).trans room)
  _=_:=by simp[nsmul_eq_mul,card_localBasisIdx,card_localBasisFinset,Nat.cast_id]
def feeRows (m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
section
private theorem sourcePrefix2455:affineMoments 1048575 2454 19289 2455 = ![3014740,4932114640,0,5171689642580680,9519787709580386710,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix18631:affineMoments 1048575 2454 19289 19289 = ![44333793,454132203538,0,476191622170650658,6153372333006057823303,0,0,0]:=by
 apply extendPairReceipt 1048575 2454 19289 2455 8417 0 2454 0 2455 0 0 (by decide) _ _ sourcePrefix2455
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix18632:affineMoments 1048575 2454 19289 19290 = ![44336247,454179538744,0,476241256681272277,6154329733081438232194,0,0,0]:=by
 rw[show (19290:ℕ)=19289+1 by decide,momentsNext,sourcePrefix18631]
 decide +kernel
theorem source_moments:affineMoments 1048575 2454 19289 21744 = ![47347305,514724387070,2464550564,539727066088616430,7431926955340013901045,53019444600314301634,50563335131976,3024619302980]:=by
 apply extendPairReceipt 1048575 2454 19289 19290 1227 1 2454 2 2452 2 (-2) (by decide) _ _ sourcePrefix18632
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix2454:affineMoments 1048575 2453 19285 2454 = ![3012285,4926090070,0,5165372432105215,9504285275073595600,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix18628:affineMoments 1048575 2453 19285 19286 = ![44309597,453807227062,0,475850860012660671,6147998206816494889168,0,0,0]:=by
 apply extendPairReceipt 1048575 2453 19285 2454 8416 0 2453 0 2454 0 0 (by decide) _ _ cofactorPrefix2454
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix20994:affineMoments 1048575 2453 19285 21738 = ![47318201,514289694708,2461539506,539271258604494713,7424003646909445366375,52943053249430977237,50490482586120,3019693212910]:=by
 apply extendPairReceipt 1048575 2453 19285 19286 1226 1 2452 2 2452 2 (-2) (by decide) _ _ cofactorPrefix18628
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor_moments:affineMoments 1048575 2453 19285 21739 = ![47318201,514289694708,2461539506,539271258604494713,7424003646909445366375,52943053249430977237,50490482586120,3019693212910]:=by
 rw[show (21739:ℕ)=21738+1 by decide,momentsNext,cofactorPrefix20994]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,707,13293371174,150,174,428711,7289652586,(if q=1 then 20580926608 else 37518134925),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 6618 29105 31156427385 185788198 q (814204556*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_6618_2454:rankKerD 6618 2454=90045991244∧localMoment 6618 2454=475828614748027:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6618_2453:rankKerD 6618 2453=90015417443∧localMoment 6618 2453=475632902035975:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6619_2454:rankKerD 6619 2454=90075471630∧localMoment 6619 2454=476043654256990:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6617_2453:rankKerD 6617 2453=89985952748∧localMoment 6617 2453=475418015087602:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7706_2454:rankKerD 7706 2454=125023480364∧localMoment 7706 2454=750320901119995:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7704_2453:rankKerD 7704 2453=124910388800∧localMoment 7704 2453=749430720808515:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8409_2454:rankKerD 8409 2454=150714219575∧localMoment 8409 2454=974517227787580:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8406_2453:rankKerD 8406 2453=150546381065∧localMoment 8406 2453=973077761211327:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,B6402ResidualGap.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):B6402ResidualGap.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold B6402ResidualGap.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem excTwo_eq_exceptions {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(B6407LabelAlphabet.exceptions f).card:=rfl
private theorem excTwo_card_eq {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem tail_col_sum:(∑ i∈Finset.range 1,((2454:ℤ)+3*i+1))=2455:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 1,((2454:ℤ)+3*i+1)*(2*(i:ℤ)+21743+5*i+1))=53381520:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2454 21743 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2454 21743 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(4910*((T:ℤ)+1)+53381520*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2454 21743 T H i.val).card:ℤ)-(auxBox 2454 21743 T H 2 i.val).card)) ≤
    4910*((T:ℤ)+1)+53381520*H:=by
  have hsum:(∑ i∈Finset.range 1,((2454:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(21743+5*(i:ℤ)+1)*H)) =
    4910*((T:ℤ)+1)+53381520*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2454:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(21743+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2454:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2454:ℤ)+3*i+1)*(2*(i:ℤ)+21743+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤21743+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2454:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2454 21743 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2454 21743 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2454 21743 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2454 21743 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6618*A+1088*(regular f).card+1791*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6618+(if i∈regular f then 1088 else 0)+(if i∈three f then 1791 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1088 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (24119063311:ℤ)-2176*(n₀+n₁)+1406*n₃-2174*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2454:ℤ)*(T+1)-q*(localMoment m 2454) -
  ((rankKerD (m-k) 2453:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2453))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=814101488*q
 (W+1)*((T+1)*47347305-q*514724387070-h*2464550564) -
  (T+1)*539727066088616430+q*7431926955340013901045+h*53019444600314301634 -
  tau*((T+1)*2464550564-q*50563335131976-h*3024619302980)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=814101488*q
 (W-WF+2)*((T-H+1)*47318201-q*514289694708-h*2461539506) -
  (T-H+1)*539271258604494713+q*7424003646909445366375+h*52943053249430977237 -
  tau*((T-H+1)*2461539506-q*50490482586120-h*3019693212910)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=814101488*q
 n₀*localCost q T H 6618 0 +
 n₁*localCost q T H 6618 1 +
 nₑ*localCost q T H 6619 2 +
 nᵣ*localCost q T H 7706 2 +
 n₃*localCost q T H 8409 3 +
 nᵣ*(feeRows 7706 2454 1088 19289)*((T:ℤ)+2454*H+1) +
 nₑ*(4910*((T:ℤ)+1)+53381520*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def AffinePassH41 (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(19289+2454)+2454*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(19289+2454-5)+2453*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤510260) (ec:E+3*n₃≤255599)
  (tight42:1000*t+1317*(n₀+n₁)≤315700000+1145*n₃) (upper:t≤408626) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<289951*1000000)
  (row:295072*1000000≤1000000*t+2490636*n₀+1245221*n₁-1108016*n₃-63613*tau):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_6618_2454.1,local_6618_2454.2,
    local_6618_2453.1,local_6618_2453.2,
    local_6619_2454.1,local_6619_2454.2,
    local_6617_2453.1,local_6617_2453.2,
    local_7706_2454.1,local_7706_2454.2,
    local_7704_2453.1,local_7704_2453.2,
    local_8409_2454.1,local_8409_2454.2,
    local_8406_2453.1,local_8406_2453.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem raw_margin_positive_H41 (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:AffinePassH41 q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem weight_affine (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(6618*1477460+1088*nr+1791*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(6618*1477460+1088*nr+1791*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem uniform_load {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*6618 else 0) +
    (if i∈regular f then 2*1088 else 0) +
    (if i∈three f then 2*1791 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1477460:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1477460≤a)=>
  (by omega:2*(6618*1477460+1088*r+1791*t+1*e)-1 <
   a*(2*6618)+r*(2*1088)+t*(2*1791)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (6618+r+t+e) k 2454≤l+2*r):
  (2*6618:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2454*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem cleaned_weight_numeric (w wf nr nt ne:ℕ) (h1:wf≤5651500) (h2:ne+3*nt≤255599)
  (h3:w+2*1088*nr≤2*(6618*1477460+1088*nr+1791*nt+1*ne)-1+2454*(wf-1048574)):
  w≤31156427385:=by
 omega
private theorem cleaned_weight {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5651500) (charge:(excTwo f).card+3*(three f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1088*(regular f).card≤weight f+2454*(f.WF-(wY-1))):
  weightedSupportDegree Q wY≤31156427385:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1477460:=rfl
 rw[hA] at wt
 exact cleaned_weight_numeric _ _ _ _ _ hi charge wt
private theorem cleaned_deficit {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤255599)
  (wt:weightedSupportDegree Q wY+2*1088*(regular f).card≤weight f+2454*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2454≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2176 else 0))
  (gapHi:G_val f.WF f.k Az<75501):
  (weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6618:ℤ)*((Az.card:ℤ)-(A:ℤ))≤185788198:=by
 classical
 have site (i:I):
   (13236:ℤ)+(if i∈three f then (3582:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2454*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1088 else 0) (if i∈three f then 1791 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,B6402ResidualGap.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,B6402ResidualGap.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold B6402ResidualGap.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(weightedSupportDegree Q wY:ℤ)+2176*((regular f).card:ℤ) ≤
   2*(6618*1477460+1088*((regular f).card:ℤ)+1791*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2454*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(6618*1477460+1088*(regular f).card+1791*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(6618*1477460+1088*r+1791*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(6618*1477460+1088*((regular f).card:ℤ)+1791*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1477460:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤75500:=by omega
 have hEC:((excTwo f).card:ℤ)≤255599:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(6618:ℤ)*((Az.card:ℤ)-(1477460:ℕ))≤(185788198:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem local_cost_grouped {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 6618 0 +
   (count f.k 1:ℤ)*localCost q T H 6618 1 +
   (exceptionalCount f:ℤ)*localCost q T H 6619 2 +
   ((regular f).card:ℤ)*localCost q T H 7706 2 +
   (count f.k 3:ℤ)*localCost q T H 8409 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 6618 0 else 0) +
   (if i∈s1 then localCost q T H 6618 1 else 0) +
   (if i∈s2e then localCost q T H 6619 2 else 0) +
   (if i∈s2r then localCost q T H 7706 2 else 0) +
   (if i∈s3 then localCost q T H 8409 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[excTwo_card_eq];rfl
private theorem sum_int_sub {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem enum_finset (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=7706∧missDepth f i=1088:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=exceptional_fibre f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤9498:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem partition_counts {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤814101488*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem wf_le_weight_aux {wf r t e:ℕ} (h:wf≤5651500):
  wf≤2*(6618*1477460+1088*r+1791*t+1*e)-1:=by omega
private theorem sr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(19289+2454)+h*2454≤814101488*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem cr_bound_aux {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(19289+2454-5)+h*2453≤814101488*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem r1_bound_aux {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤9498):
  q*(2454+2*pd)≤814101488*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem r2_bound_aux {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤9498):
  q*(2453+2*(pd-k))≤814101488*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem upper_bound_aux {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤814101488*q+2454*H):d≤814204556*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem card_graded_congr {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem sum_test_card48 {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
  n*Fintype.card (B6402RegularSystem.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem payment_of_affine_H41 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5651500) (n3:(three f).card≤85200)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<75501)
  (pass:AffinePassH41 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=814101488*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤255599:=by
  have hc:=window.charge
  unfold B6407LabelAlphabet.charge at hc
  rw[excTwo_eq_exceptions]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=partition_counts f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1477460:=rfl
  rw[hA,h3,excTwo_card_eq];exact weight_affine (regular f).card _ _ _ _ part
 have roomS:1048575*(19289+2454)+2454*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1477460:=rfl;rw[hA]
  exact wf_le_weight_aux hi
 have roomC:1048575*(19289+2454-5)+2453*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(19289+2454)+h*2454≤T+1:=sr_bound_aux hq height hseed
 have cr:q*(19289+2454-5)+h*2453≤T-H+1:=cr_bound_aux hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2454 q T 19289 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2454 q T 19289 d.natDegree h):ℤ):=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f) 2454 q T 19289 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h 2:=by
  rw[gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (rectangle_bounds 1048575 (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2454 q T 19289 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),source_moments]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide),cofactor_moments,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2454 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2453 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2454+2*primaryDepth f i)≤T+1:=r1_bound_aux hq hd
  have r2:q*(2453+2*(primaryDepth f i-f.k i))≤T-H+1:=r2_bound_aux hq height hd
  have a:=seeds_exact (primaryDepth f i) 2454 q T r1
  have b:=seeds_exact (primaryDepth f i-f.k i) 2453 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7706 2454 1088 19289)*((T:ℤ)+2454*H+1) +
    (exceptionalCount f:ℤ)*(4910*((T:ℤ)+1)+53381520*H)) <
   rectangleDimension 1048575 (weight f) 2454 q T 19289 d.natDegree h 1:=by
  rw[se,ce,local_cost_grouped f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[sum_int_sub] at budget
 have rr:(Fintype.card (B6402RegularSystem.Tests 7706 2454 1088 19289 (T+2454*H)):ℤ) =
   (feeRows 7706 2454 1088 19289:ℤ)*((T:ℤ)+2454*H+1):=by
  rw[B6402RegularSystem.card_tests 7706 2454 1088 19289 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[excTwo_card_eq])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2454 q T)) +
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7706 2454 1088 19289 (T+2454*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2454 21743 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2454 q T 19289 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2453 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2454 21743 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=enum_finset (regular f)
 obtain ⟨e,emem,eonto⟩:=enum_finset (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=regular_site f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2454 q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2454 1088 19289 (T+2454*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2454 21743 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2453 q (T-mixed q f.F) 19285 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2454 q T 19289 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2453 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2454 21743 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2454 1088 19289 (T+2454*H))) =
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 7706 2454 1088 19289 (T+2454*H)):=by
   exact sum_test_card48 (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2453 q (T-mixed q f.F) 19285 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2453 q (T-H) 19285 d.natDegree h):=
   card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1088:ℕ)=1088:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1088=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(regular_site f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=interpolate_cleared
  (J:=19289) (JB:=21743) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1088 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1088) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤814204556*q:=fun j a=>
  upper_bound_aux hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤255599:=by
  rw[excTwo_eq_exceptions,h3]
  have he:count f.k 3=(B6407LabelAlphabet.forced f).card:=by unfold count B6407LabelAlphabet.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega
 have qw:weightedSupportDegree Q wY≤31156427385:=cleaned_weight hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold B6407Table4Common.KerD45Data.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (uniform_load f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (weightedSupportDegree Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(6618:ℤ)*((Az z).card-(A:ℤ))≤185788198:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6618 29105 (814204556*q) 31156427385 185788198
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end
end ProximityPrize.SubmissionBinaryLower.B6432CrossCompanionShear
end
end UnitGroupOfCrossCompanionPayer6432

section UnitFourthCostLemmas52
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402LocalMoments B6407TotalDegree B6407GradedShear
open B6401FactorBound (G_val)
open B6407HomogeneousShear (cut)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace B6430StrongFourthGates
theorem moments_eq_affineMoments (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
     affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
   simp[diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,affineMomentAt,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
theorem charge_gap_identity {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (Az:Finset I):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(B6402ResidualGap.charge (f.k i):ℤ)) =
   G_val f.WF f.k Az:=by
 have hterm (i:I):(B6402ResidualGap.charge (f.k i):ℤ) =
   (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 3 else 0)+(if 3≤f.k i then 5 else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[B6402ResidualGap.charge]
 have hsum:(∑ i∈Az,(B6402ResidualGap.charge (f.k i):ℤ)) =
   -((Az.filter fun i=> f.k i=0).card:ℤ)+((Az.filter fun i=> f.k i=1).card:ℤ) +
   3*((Az.filter fun i=> f.k i=2).card:ℤ)+5*((Az.filter fun i=> 3≤f.k i).card:ℤ):=by
  simp only[hterm,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  ring
 unfold G_val
 rw[hsum]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end B6430StrongFourthGates
namespace B6407NativeLabelAssembly
theorem small_payment47 {u₀ u₁:I→ K} {q:ℕ} {S:Finset K}
  {P:K→ K[X]} {Az:K→ Finset I} {cap:ℕ} (h:S.card≤ cap):
  FamilyPayment u₀ u₁ q S P Az cap:=by
 exact ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,
  fun i=> Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
theorem combine47 {u₀ u₁:I→ K} {q:ℕ} {S V:Finset K}
  {P:K→ K[X]} {Az:K→ Finset I} {b c:ℕ}
  (sub:V ⊆ S)
  (a:FamilyPayment u₀ u₁ q V P Az b) (d:FamilyPayment u₀ u₁ q (S \ V) P Az c):
  FamilyPayment u₀ u₁ q S P Az (b+c):=by
 classical
 obtain ⟨E,m,H,f,u,v,t,x⟩:=a
 obtain ⟨F,n,J,g,U,Vv,T,Xb⟩:=d
 refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left]
   exact (u k).trans sub
  ·rw[Fin.append_right]
   exact (U k).trans Finset.sdiff_subset
 ·intro z hz
  by_cases h:z∈V
  ·rcases Finset.mem_union.mp (v h) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.castAdd n i,Finset.mem_univ _,by rw[Fin.append_left];exact hi⟩)
  ·rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.natAdd m i,Finset.mem_univ _,by rw[Fin.append_right];exact hi⟩)
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left,Fin.append_left]
   exact t k
  ·rw[Fin.append_right,Fin.append_right]
   exact T k
 ·rw[Fin.sum_univ_add]
  simp only[Fin.append_left,Fin.append_right]
  have h:=Finset.card_union_le E F
  omega
end B6407NativeLabelAssembly
end ProximityPrize.SubmissionBinaryLower
end UnitFourthCostLemmas52
end Batch68FourthCostLemmas52

section Batch68NativeCompanionQuotient6435
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
inductive Case where
 | product
 | flat
 | logarithm
def Case.cap (route:Case) (n:ℤ):ℤ:=
 match route with
 | .product=> n/2
 | _=> 0
def Case.point (route:Case) (k θ a g R T V:ℤ):Prop:=
 match route with
 | .product=> R+T-(R+T)%2≤V
 | .flat=> (R+T)%2=0∧(θ+T-a)%2=0
 | .logarithm=> (R+T)%2=0 ∧ -((θ+T-a)%2)≤V ∧
   min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2)-(θ+T-a)≤V
private def evenPart (x:ℤ):=x-x%2
private theorem bound (x:L) (v:G) (vn:v≠0):
  ∂ v=0∨evenPart (ord x v)≤ord x (∂ v):=by
 by_cases flat: ∂ v=0
 ·exact Or.inl flat
 exact Or.inr (rational_derivative_lower_order x vn flat)
theorem log_bound (w c u v:G) (wn:w≠0) (un:u≠0) (vn:v≠0)
  (du: ∂ u≠0) (eq:w=c^2+(u+v)) (x:L):
  -(ord x u%2)≤ord x (∂ u/u) ∧
  min (evenPart (ord x w)) (evenPart (ord x v))-ord x u≤ord x (∂ u/u):=by
 have h: ∂ w+∂ v=∂ u:=by
  rw[eq,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_add,
   add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=general_ord_add_lower x (show ∂ w+∂ v≠0 by rwa [h]) (bound x w wn) (bound x v vn)
 rw[h] at low
 have self:=rational_derivative_lower_order x un du
 rw[ord_div x du un]
 exact ⟨by omega,by omega⟩
theorem normalized35
  {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  : ∃ (t:Case) (v:G),v≠0∧(t=.logarithm → ∂ (ext R*ext T)=0) ∧
   deg v≤t.cap (NativeAlphaData.bound4 D s-2097152) ∧
   ∀ x:L,
    let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let θ:=ord x (ext (planeMap q))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    k%2=0∧t.point k θ a g (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.g2_ne_zero
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have rel:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:nativeShiftedQuotient s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:nativeDeterminantValue p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> native_determinant_nonzero s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [spatialDegree_extend jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[spatialDegree_extend jK _ zero]
  exact rd.resolve_left zero
 let u:=planeMap q*T/a
 let y:=f*e*d*R/a
 have uu:u≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
 have yy:y≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have split:w=(c*R)^2+(u+y):=by
  have ph:A.phi=d*R+e*T:=rfl
  unfold w g J u y
  rw[qe,ph]
  field_simp
  ring
 have wo (x:L):ord x (ext (nativeDeterminantValue p q r))=
   2*ord x (ext w)+2*ord x (ext a):=by
  rw[we,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),
   ord_pow x (ne _ wn),ord_pow x (ne _ an)]
  rfl
 have ke (x:L):(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)%2=0:=by
  have k:=wo x
  clear * - k
  omega
 by_cases prod: ∂ (ext R*ext T)=0
 ·have rt (x:L):(ord x (ext R)+ord x (ext T))%2=0:=by
   rw[←ord_mul x (ne _ Rn) (ne _ Tn)]
   exact Companion32.flat_order (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod x
  have uo (x:L):ord x (ext u)=ord x (ext (planeMap q))+ord x (ext T)-ord x (ext a):=by
   unfold u
   rw[map_div₀,map_mul,ord_div x (mul_ne_zero (ne _ (nz _ qn)) (ne _ Tn)) (ne _ an),
    ord_mul x (ne _ (nz _ qn)) (ne _ Tn)]
  by_cases flat: ∂ (ext u)=0
  ·refine ⟨.flat,1,one_ne_zero,(by intro hx;cases hx),by simp[Case.cap,spatialDegree],fun x=> ⟨ke x,rt x,?_⟩⟩
   rw[←uo x]
   exact Companion32.flat_order (ne _ uu) flat x
  refine ⟨.logarithm,∂ (ext u)/ext u,div_ne_zero flat (ne _ uu),fun _=> prod,?_,?_⟩
  ·rw[spatialDegree_div flat (ne _ uu)]
   change _≤(0:ℤ)
   have c:=rational_derivative_spatial_degree_le _ flat
   clear * - c
   omega
  intro x
  have sx:ext w=(ext (c*R))^2+(ext u+ext y):=by rw[split,map_add,map_pow,map_add]
  have log:=log_bound _ _ _ _ (ne _ wn) (ne _ uu) (ne _ yy) flat sx x
  rw[uo] at log
  refine ⟨ke x,rt x,log.1,?_⟩
  have kd:=wo x
  have ht:0≤alphaThreeCredit D x:=by unfold alphaThreeCredit;split<;>decide
  have yt:ord x (ext (planeMap q))+ord x (ext R)-ord x (ext a)-ord x (ext e) ≤
    ord x (ext y):=by
   have dn0:0≤ord x (ext d):=by unfold d;rw[extended_polynomial_order];positivity
   unfold y
   rw[qe,map_div₀,map_mul,map_pow,map_mul,map_mul,map_mul,
    ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en),
    ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
    ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
   clear * - dn0
   omega
  refine le_trans (sub_le_sub (min_le_min ?_ ?_) (le_refl _)) log.2
  ·unfold evenPart
   unfold a at kd
   clear * - kd ht
   omega
  ·unfold evenPart
   unfold a e at yt
   clear * - yt
   omega
 ·have cap:=Companion32.product_degree (ext R) (ext T) (ext (planeMap A.nu))
   _ (ne _ Tn) (Companion32.ext_deriv (Companion32.nu_low A)) tl rl prod
  refine ⟨.product,∂ (ext R*ext T),prod,(by intro hx;cases hx),by change _≤(NativeAlphaData.bound4 D s-2097152)/2;omega,?_⟩
  intro x
  have h:=rational_derivative_lower_order x (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod
  rw[ord_mul x (ne _ Rn) (ne _ Tn)] at h
  exact ⟨ke x,h⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
end Batch68NativeCompanionQuotient6435

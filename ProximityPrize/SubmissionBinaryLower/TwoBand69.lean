import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
variable {F : Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}

private theorem shift_row69 {b T k d:ℕ} (hk:k<T)
  (x y:Fin (b+1) × Fin (k+1))
  (e:d+x.1.val*T+x.2.val=d+y.1.val*T+y.2.val) : x=y:=by
 have v : x.1.val=y.1.val := by
  rcases lt_trichotomy x.1.val y.1.val with z|z|z
  ·have u:=Nat.mul_le_mul_right T (show x.1.val+1≤y.1.val from z)
   rw[Nat.add_mul,one_mul] at u
   omega
  ·exact z
  ·have u:=Nat.mul_le_mul_right T (show y.1.val+1≤x.1.val from z)
   rw[Nat.add_mul,one_mul] at u
   omega
 rw[v] at e
 exact Prod.ext (Fin.ext v) (Fin.ext (by omega))

private theorem shift_cross69 {b T k u d D:ℕ} (hu:T+u<D) (hk:b≤1 ∨ D+k<2*T)
  (x:Fin (b+1) × Fin (u+1)) (y:Fin (b+1) × Fin (k+1)) :
  d+x.1.val*T+x.2.val≠d+D+y.1.val*T+y.2.val:=by
 intro e
 by_cases z:x.1.val≤y.1.val+1
 ·have r:=Nat.mul_le_mul_right T z
  rw[Nat.add_mul,one_mul] at r
  omega
 have r:=Nat.mul_le_mul_right T (show y.1.val+2≤x.1.val by omega)
 rw[Nat.add_mul] at r
 omega

/-- On the lower row, the denominator costs just twice its degree.
Using the unspent degree for additional shifts increases the interpolation dimension. -/
theorem Frame.twoRows69 (f:Frame S P D h l p) {d c T:ℕ}
 (ed:S.e.natDegree=d) (yd:S.U.natDegree=P*d+T)
 (bound:d+max d p.natDegree≤c)
 (b u k r M:ℕ) (pos:0<r) (low:r≤P)
 (pay:d+d+u≤c+k) (uu:u<T) (ku:k<T) (hu:T+u<D) (hk:b≤1 ∨ D+k<2*T)
 (high:d+D+b*(P*d+T)+k<(M+1)*r)
 (count:(c+k+1)*r<(b+1)*(u+1)+(b+1)*(k+1)) : Cut S M:=by
 obtain ⟨g,v⟩:=f.axes ed yd bound
 have tiny:Offers S 1 0 (d+d) d:=⟨S.e,f.en,ed,by rw[←ed];exact pack_e S⟩
 let RowX := Fin (b+1) × Fin (u+1)
 let RowY := Fin (b+1) × Fin (k+1)
 let degX (x:RowX) := d+b*(P*d)+x.1.val*T+x.2.val
 let degY (y:RowY) := d+b*(P*d)+D+y.1.val*T+y.2.val
 let deg : RowX ⊕ RowY → ℕ := Sum.elim degX degY
 have offer (i:RowX ⊕ RowY) : Offers S (1+b*0) (0+b*P) (c+k) (deg i) := by
  cases i with
  | inl x =>
    have z:=((tiny.mul (v.mix b x.1)).shift x.2.val)
    simp only[Nat.mul_zero,Nat.add_zero] at z
    rw[←Nat.add_assoc] at z
    simp only[deg,Sum.elim_inl,degX,Nat.mul_zero,Nat.add_zero]
    exact z.raise (by omega)
  | inr y =>
    have z:=((g.2.mul (v.mix b y.1)).shift y.2.val)
    have e:d+D+(b*(P*d)+y.1.val*T)=d+b*(P*d)+D+y.1.val*T:=by omega
    rw[e] at z
    simp only[deg,Sum.elim_inr,degY]
    apply z.raise
    simp only[Nat.mul_zero,Nat.add_zero]
    omega
 apply schedule deg offer r M pos (by rw[f.len];exact low)
 ·rintro (x|x) (y|y) e
  ·exact congrArg Sum.inl (shift_row69 (d:=d+b*(P*d)) uu x y e)
  ·exact False.elim (shift_cross69 (d:=d+b*(P*d)) hu hk x y e)
  ·exact False.elim (shift_cross69 (d:=d+b*(P*d)) hu hk y x e.symm)
  ·exact congrArg Sum.inr (shift_row69 (d:=d+b*(P*d)+D) ku x y e)
 ·rw[Nat.mul_add b] at high
  rintro (x|x)
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change d+b*(P*d)+x.1.val*T+x.2.val<_
   omega
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change d+b*(P*d)+D+x.1.val*T+x.2.val<_
   omega
 ·simpa only[RowX,RowY,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using count

end ProximityPrize.SubmissionBinaryLower.B6444Jet

import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option Elab.async false
set_option linter.all false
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
 (hd:h.natDegree=D) (hn:h≠0) (cc:max d p.natDegree≤c)
 (b u k r M:ℕ) (pos:0<r) (low:r≤P)
 (pay:d+u≤c+k) (uu:u<T) (ku:k<T) (hu:T+u<D) (hk:b≤1 ∨ D+k<2*T)
 (high:D+b*(P*d+T)+k<(M+1)*r)
 (count:(c+k+1)*r<(b+1)*(u+1)+(b+1)*(k+1)) : Cut S M:=by
 obtain ⟨_,v⟩:=f.axes ed yd (le_refl _)
 rw[←ed] at cc
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 have tiny:Offers S 1 0 d 0:=⟨1,one_ne_zero,natDegree_one,ed ▸ e0⟩
 have big:Offers S 1 0 c D:=⟨h,hn,hd,e1⟩
 let RowX := Fin (b+1) × Fin (u+1)
 let RowY := Fin (b+1) × Fin (k+1)
 let degX (x:RowX) := b*(P*d)+x.1.val*T+x.2.val
 let degY (y:RowY) := b*(P*d)+D+y.1.val*T+y.2.val
 let deg : RowX ⊕ RowY → ℕ := Sum.elim degX degY
 have offer (i:RowX ⊕ RowY) : Offers S (1+b*0) (0+b*P) (c+k) (deg i) := by
  cases i with
  | inl x =>
    have z:=((tiny.mul (v.mix b x.1)).shift x.2.val)
    simp only[Nat.mul_zero,Nat.add_zero] at z
    simp only[zero_add] at z
    simp only[deg,Sum.elim_inl,degX,Nat.mul_zero,Nat.add_zero]
    rw[zero_add];apply z.raise;omega
  | inr y =>
    have z:=((big.mul (v.mix b y.1)).shift y.2.val)
    have e:D+(b*(P*d)+y.1.val*T)=b*(P*d)+D+y.1.val*T:=by omega
    rw[e] at z
    simp only[deg,Sum.elim_inr,degY]
    apply z.raise
    simp only[Nat.mul_zero,Nat.add_zero]
    omega
 apply schedule deg offer r M pos (by rw[f.len];exact low)
 ·rintro (x|x) (y|y) e
  ·exact congrArg Sum.inl (shift_row69 (d:=b*(P*d)) uu x y e)
  ·exact False.elim (shift_cross69 (d:=b*(P*d)) hu hk x y e)
  ·exact False.elim (shift_cross69 (d:=b*(P*d)) hu hk y x e.symm)
  ·exact congrArg Sum.inr (shift_row69 (d:=b*(P*d)+D) ku x y e)
 ·rw[Nat.mul_add b] at high
  rintro (x|x)
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change b*(P*d)+x.1.val*T+x.2.val<_
   omega
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change b*(P*d)+D+x.1.val*T+x.2.val<_
   omega
 ·simpa only[RowX,RowY,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using count

end ProximityPrize.SubmissionBinaryLower.B6444Jet

import ProximityPrize.SubmissionBinaryLower.LiftProbe72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {B k c r D P:ℕ} {h l p:F[X]}
variable {ι:Type} [Fintype ι]
def Test (P:ℕ) (Q₀:ι→F[X]):Prop :=
 ∀ w:ι→F,(Polynomial.X:F[X])^P ∣ ∑i,C (w i)*Q₀ i → ∀ i,w i=0
theorem via (no:¬Cut S B)
 (W:ι→F[X][X]) (T:ι→F[X]) (d a b:ℕ)
 (wd:∀i,(W i).natDegree≤c) (td:∀i,(T i).natDegree≤d)
 (atShift:∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
    y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
    ∀i,(S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) (T i) =
       (S.e.eval₂ σ x)^b*see σ x y (W i))
 (test:Test S.ℓ (fun i=>(W i).coeff c))
 (cheap:c+k≤B) (pos:0<r) (low:r≤S.ℓ)
 (high:d+k<(B+1)*r) (count:(c+k+1)*r<Fintype.card ι*(k+1)):False:=by
 let V (j:ι × Fin (k+1)):=W j.1*(Polynomial.X+C Polynomial.X)^j.2.val
 let Q (j:ι × Fin (k+1)):=T j.1*Polynomial.X^j.2.val
 have sd:((Polynomial.X:F[X][X])+C Polynomial.X).natDegree≤1:=
   natDegree_add_le _ _ |>.trans (max_le natDegree_X.le (by simp))
 have box (j:ι × Fin (k+1)):(V j).natDegree≤c+j.2.val:=
  natDegree_mul_le.trans (Nat.add_le_add (wd _) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left j.2.val sd))
 have cut (j:ι × Fin (k+1)):(V j).natDegree≤c+k:=(box j).trans (by omega)
 obtain ⟨w,wn,z⟩:=vanish V (c+k) r cut (by simpa only [Fintype.card_prod,Fintype.card_fin] using count)
 let Q₀:=∑j,C (C (w j))*V j
 let R₀:=∑j,C (w j)*Q j
 have sy:Q₀.natDegree≤B:=(natDegree_sum_le_of_forall_le _ _ fun j _=>
    (natDegree_C_mul_le _ _).trans (cut j)).trans cheap
 have ev (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R)
  (nil:y^S.ℓ=0) (hj:S.J.eval₂ σ x=0) (hu:S.U.eval₂ σ x=0) (he:IsUnit (S.e.eval₂ σ x)):
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) R₀=(S.e.eval₂ σ x)^b*see σ x y Q₀:=by
  unfold Q₀ R₀
  rw[map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  simp only[Q,V,map_mul,map_add,map_pow,see_scalar,see_X,see_eval,eval₂_X]
  simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]
  have h:=atShift R σ x y nil hj hu he j.1
  simp only [coe_eval₂RingHom] at h
  linear_combination σ (w j)*(x+y)^j.2.val*h
 have rz:R₀=0:=by
  by_contra ne
  apply no
  refine ⟨r,pos,R₀,ne,?_,?_⟩
  ·apply lt_of_le_of_lt _ high
   apply natDegree_sum_le_of_forall_le
   intro i _
   refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (td _) ?_))
   rw[natDegree_X_pow];omega
  intro R _ _ σ x y nil hj hu he
  apply (he.pow a).mul_right_inj.mp
  rw[mul_zero,ev R σ x y (pow_eq_zero_of_le low nil) hj hu he,see_zero σ x y r nil Q₀ z,mul_zero]
 have vanishY (n:ℕ): (Polynomial.X:F[X])^S.ℓ∣Q₀.coeff n:=by
  apply probe no Q₀ sy _ n
  intro R _ _ σ x y nil hj hu he
  apply (he.pow b).mul_right_inj.mp
  rw[mul_zero,←ev R σ x y nil hj hu he,rz,map_zero,mul_zero]
 have all (t:Fin (k+1)) (up:∀i:ι,∀u:Fin (k+1),t.val<u.val→w (i,u)=0):
    ∀i,w (i,t)=0:=by
  have eq:Q₀.coeff (c+t.val)=∑i:ι,C (w (i,t))*(W i).coeff c:=by
   unfold Q₀
   rw[Fintype.sum_prod_type,finsetSum_coeff]
   refine Finset.sum_congr rfl fun i _=>?_
   rw[finsetSum_coeff,Finset.sum_eq_single t]
   ·rw[coeff_C_mul]
    unfold V
    rw[coeff_mul_add_eq_of_natDegree_le (wd i) (by rw[natDegree_pow];simpa using Nat.mul_le_mul_left t.val sd)]
    have q:=coeff_pow_of_natDegree_le (m:=t.val) sd
    simp at q
    dsimp only
    rw[q,mul_one]
   ·intro u _ ne
    rw[coeff_C_mul]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l|g
    ·rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (box (i,u)) (by dsimp;omega)),mul_zero]
    rw[up i u g,map_zero,zero_mul]
   simp
  exact test (fun i=>w (i,t)) (eq ▸ vanishY _)
 apply wn
 funext ⟨i,t⟩
 change w (i,t)=0
 suffices ∀u:Fin (k+1),∀i,w (i,u)=0 from this t i
 have step (n:ℕ) (u:Fin (k+1)) (lt:k < u.val+n):∀i,w (i,u)=0:=by
  induction n generalizing u with
  | zero=>omega
  | succ n ih=>exact all u fun i v h=>ih v (by omega) i
 exact fun u=>step (k+1) u (by omega)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72

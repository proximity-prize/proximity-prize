import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticCap47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Cubic49
open Quintic47
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℝ)

def phi (s x:ℝ):=(x-s)*(x+340)^2

theorem upper (s:ℝ) (sn:0≤ s)
    (diag:∀i∈S,dot Q f i i≤800000)
    (pair:∀i∈S,∀j∈S,i≠j→ dot Q f i j≤ s) :
    (∑i∈S,∑j∈S,phi s (dot Q f i j)) ≤ (S.card:ℝ)*(800000*800340^2) := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi s (dot Q f i j))≤800000*800340^2 := by
    calc
      _ ≤ ∑j∈S,if i=j then (800000:ℝ)*800340^2 else 0 := by
        refine Finset.sum_le_sum fun j hj=>?_
        unfold phi
        split_ifs with h
        · subst j
          have a := diag i hi
          have b : 0≤ dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by norm_num)
          · linarith
          · exact pow_le_pow_left₀ (by linarith) (by linarith) _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ hi _ hj h)) (sq_nonneg _)
      _ = _ := by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

def level (B:ℕ) (D s:ℝ) : Prop :=
  0< D ∧ 0≤ s ∧ s≤680 ∧ 0≤3*D^2+2097154*(340^2-680*s) ∧
  2097152*(800000*800340^2) < ((680-s)*D^2-2097152*340^2*s)*B

theorem lower (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D:ℝ) (diag:∀i∈S,dot T f i i=D)
    (s:ℝ) (sl:s≤680) (sq:0≤3*D^2+2097154*(340^2-680*s)) :
    ((680-s)*D^2-2097152*340^2*s)*(S.card:ℝ)^2 ≤
      2097152*(∑i∈S,∑j∈S,phi s (dot Q f i j)) := by
  let G:=dot Q f
  let A (i j:I) := 2097154*G i j^3-3*D^2*G i j
  have ap : Pos S A:=spread S Q f T sub count D diag
  have aa:=ap (fun _=>1)
  have dp:=dot_pos S Q f (fun _=>1)
  simp only [one_mul] at aa dp
  let e:=3*D^2+2097154*(340^2-680*s)
  let V (i j:I):=phi s (G i j)
  have eq (i j:I) : 2097154*V i j =
      A i j+e*G i j+2097154*(680-s)*G i j^2-2097154*340^2*s := by
    unfold V A e phi
    ring
  have sum:=Finset.sum_congr (s₁:=S) rfl (fun i _=>Finset.sum_congr (s₁:=S) rfl fun j _=>eq i j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at sum
  have base:=square S Q f T sub count D diag
  have bound:=mul_le_mul_of_nonneg_left base (sub_nonneg.mpr sl)
  have z:=mul_nonneg (show 0≤ e from sq) dp
  unfold V G at *
  linarith only [bound,sum,aa,z]

theorem size (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s:ℝ) (B:ℕ) (hl:level B D s)
    (diag:∀i∈S,dot T f i i=D)
    (top:∀i∈S,dot Q f i i≤800000)
    (pair:∀i∈S,∀j∈S,i≠j→ dot Q f i j≤ s) :
    S.card≤ B := by
  obtain ⟨dn,sn,sl,qp,crit⟩:=hl
  have ub:=upper S Q f s sn top pair
  have lb:=lower S Q f T sub count D diag s sl qp
  by_contra fail
  have cap:(B:ℝ)< S.card:=by exact_mod_cast not_le.mp fail
  have pz : 0<(S.card:ℝ) := by linarith
  have below:=mul_lt_mul_of_pos_right crit pz
  have hp : 0≤(680-s)*D^2-2097152*340^2*s := by
    by_contra! h
    linarith only [crit,mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg B)]
  have above:=mul_le_mul_of_nonneg_left cap.le (mul_nonneg hp pz.le)
  linarith only [ub,lb,below,above]

theorem scale (f:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (D s:ℤ) (B:ℕ) (hl:level B ((D:ℝ)/10000000000) ((s:ℝ)/10000000000))
    (diag:∀i∈S,D≤ Sphere47.gram T f i i)
    (top:∀i∈S,Sphere47.gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q f i j≤ s) :
    S.card≤ B := by
  let c (i:I) := Real.sqrt ((D:ℝ)/(Sphere47.gram T f i i:ℝ))
  let p (i:I) (j:J):=c i*(f i j:ℝ)/100000
  have pos (i:I) (hi:i∈S) : 0<(Sphere47.gram T f i i:ℝ) := by
    have d:0<(D:ℝ):=by linarith only [hl.1]
    have b : (D:ℝ)≤(Sphere47.gram T f i i:ℝ):=by exact_mod_cast diag i hi
    linarith
  have le (i:I) (hi:i∈S): c i≤1 := by
    apply Real.sqrt_le_one.mpr
    rw [div_le_iff₀ (pos i hi),one_mul]
    exact_mod_cast diag i hi
  have nonneg (i:I):0≤ c i:=Real.sqrt_nonneg _
  have eq (R:Finset J) (i j:I) :
      dot R p i j=c i*c j*(Sphere47.gram R f i j:ℝ)/10000000000 := by
    unfold dot p Sphere47.gram
    push_cast
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun k _=>by ring
  have scaled (x m:ℝ) (i j:I) (hi:i∈S) (hj:j∈S) (mn:0≤ m)
      (xm:x≤ m*10000000000) : c i*c j*x/10000000000≤ m := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<10000000000)]
    exact (mul_le_mul_of_nonneg_left xm (mul_nonneg (nonneg i) (nonneg j))).trans
      (mul_le_of_le_one_left (by positivity)
        (mul_le_one₀ (le i hi) (nonneg j) (le j hj)))
  apply size S Q p T sub count _ _ _ hl
  · intro i hi
    have d:0<(D:ℝ):=by linarith only [hl.1]
    have t:=pos i hi
    rw [eq,←sq]
    unfold c
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
  · intro i hi
    rw [eq]
    apply scaled _ _ _ _ hi hi (by norm_num)
    norm_num
    exact_mod_cast top i hi
  · intro i hi j hj ne
    rw [eq]
    apply scaled _ _ _ _ hi hj hl.2.1
    rw [div_mul_cancel₀ _ (by norm_num : (10000000000:ℝ)≠0)]
    exact_mod_cast pair i hi j hj ne


theorem cardinal (g:I→ J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card≤2097152)
    (u:ℤ) (n:0≤ u) (l:u≤90000)
    (diag:∀i∈S,4355000000000000-5000000000*u≤ Sphere47.gram T g i i)
    (top:∀i∈S,Sphere47.gram Q g i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ Sphere47.gram Q g i j≤2700000000000-7000000*u) :
    S.card≤90000000000 := by
  refine scale S Q g T sub count _ _ _ ?_ diag top pair
  rw [show (((4355000000000000-5000000000*u:ℤ):ℝ)/10000000000)=435500-0.5*(u:ℝ) by push_cast;ring,
    show (((2700000000000-7000000*u:ℤ):ℝ)/10000000000)=270-0.0007*(u:ℝ) by push_cast;ring]
  have p : 0≤(u:ℝ):=by exact_mod_cast n
  have q : (u:ℝ)≤90000:=by exact_mod_cast l
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · linarith only [p,q,sq_nonneg (u:ℝ)]
  · push_cast
    linarith only [p,mul_nonneg p (sub_nonneg.mpr q),pow_nonneg p 3]

end
end Cubic49

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

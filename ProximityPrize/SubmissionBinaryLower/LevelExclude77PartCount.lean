import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLevels
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Count77
open umd
open u3i (dot)
open scoped BigOperators Classical
abbrev limit:ℕ:=0x2985b825ce58f60
abbrev unit77:ℚ:=100000000000000
variable {I J : Type} (S : Finset I) (Q : Finset J)
/-- The diagonal factor is x-s. Keeping the subtracted s reserves
    enough room for the second population, including at the final cell. -/
theorem reserve {N:ℕ} (f:I->J->ℝ) (T:Finset J) (sub:T ⊆ Q)
 (cnt:T.card<=N) {d s m a b p : ℝ} (hl:level limit d s m a b p N)
 (hs:1<=s) (hm:m<=800000)
 (diag : ∀ i ∈ S,dot T f i i=d) (top : ∀ i ∈ S,dot Q f i i ≤ m)
 (pair : ∀ i ∈ S,∀ j ∈ S,i ≠ j->dot Q f i j ≤ s) :
 S.card<=limit-800000:=by
 obtain ⟨_,sn,mn,an,bn,hp,h4,h3,h2,h1,hc⟩:=hl
 have hd:=lower S Q f T sub cnt diag hp h4 h3 h2 h1
 let G:=c2 s a b p*d^2-(N:ℝ)*s*b^2
 let B : ℝ:=limit
 have bl:800000*800000<=B:=by norm_num [B,limit]
 have hb:0 < B:=by norm_num [B,limit]
 have hb' : 0 < B-800000:=by norm_num [B,limit]
 have ca:0<=cap m a b:=mul_nonneg mn (sq_nonneg _)
 have each (i:I) (hi:i ∈ S) :
  B*(∑ j ∈ S,poly s a b (dot Q f i j))<=(B-800000)*cap m a b:=by
  rw [Finset.mul_sum]
  calc
   _<=∑ j ∈ S,if i=j then (B-800000)*cap m a b else 0:=by
    apply Finset.sum_le_sum
    intro j hj
    unfold poly
    split
    ·subst j
     have nn:0<=dot Q f i i:=Finset.sum_nonneg fun _ _ => mul_self_nonneg _
     have le:=top i hi
     have main:B*(dot Q f i i-s)<=(B-800000)*m:=by
      linear_combination (mul_le_mul_of_nonneg_left le hb.le) +
       (mul_le_mul_of_nonneg_left hs hb.le)+800000*hm+bl
     rw [<- mul_assoc,cap,<- mul_assoc]
     exact mul_le_mul main (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (add_le_add (pow_le_pow_left₀ nn le _)
       (mul_le_mul_of_nonneg_left le an)) _) _) (sq_nonneg _) (by positivity)
    ·exact mul_nonpos_of_nonneg_of_nonpos hb.le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair i hi j hj ‹_›)) (sq_nonneg _))
   _=_:=by simp [hi]
 have hu:=Finset.sum_le_sum each
 rw [<- Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hu
 have posG:0 < G:=pos_of_mul_pos_right
  ((mul_nonneg (Nat.cast_nonneg N) ca).trans_lt hc) hb.le
 by_contra! fail
 have sc:0 < (S.card:ℝ):=by exact_mod_cast (show 0 < S.card by omega)
 have ge:B-800000<=(S.card:ℝ):=by
  have le:((limit-800000:ℕ):ℝ)<=S.card:=by exact_mod_cast fail.le
  rw [Nat.cast_sub (by decide:800000<=limit)] at le
  simpa only [B,Nat.cast_ofNat] using le
 have q:=mul_lt_mul_of_pos_left hc hb'
 have r:=mul_le_mul_of_nonneg_right ge (mul_nonneg hb.le posG.le)
 change (S.card:ℝ)^2*G<=_ at hd
 change (B-800000)*((N:ℝ)*cap m a b) < (B-800000)*(B*G) at q
 have bad:=mul_lt_mul_of_pos_left (q.trans_le r) sc
 exact (not_lt_of_ge (show (S.card:ℝ)*(S.card*(B*G))<=
  S.card*((B-800000)*((N:ℝ)*cap m a b)) by
  linear_combination (mul_le_mul_of_nonneg_left hd hb.le) +
   (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)))) bad
def gram (Q:Finset J) (f:I->J->ℚ) (i j:I):ℚ:=∑ x ∈ Q,f i x*f j x
/-- Rational version of the native scaling step. The reduction can choose
    any rational shift, so restricting the parameter to integers loses cases. -/
theorem scale {N:ℕ} (f:I->J->ℚ) (T:Finset J) (sub:T ⊆ Q)
 (cnt:T.card<=N) {d s m:ℚ} {a b p : ℝ}
 (hl:level limit d s m a b p N) (hs:1<=s) (hm:m<=800000)
 (diag : ∀ i ∈ S,d*unit77 ≤ gram T f i i)
 (top : ∀ i ∈ S,gram Q f i i ≤ m*unit77)
 (pair : ∀ i ∈ S,∀ j ∈ S,i ≠ j->gram Q f i j ≤ s*unit77) :
 S.card<=limit-800000:=by
 let c (i:I):=Real.sqrt ((d:ℝ)*100000000000000/(gram T f i i:ℝ))
 let v (i:I) (x:J):=c i*(f i x:ℝ)/10000000
 have pos (i:I) (hi:i ∈ S):0 < (gram T f i i:ℝ):=by
  have h:(d:ℝ)*100000000000000<=gram T f i i:=by
   exact_mod_cast diag i hi
  exact (mul_pos hl.1 (by norm_num)).trans_le h
 have le (i:I) (hi:i ∈ S):c i<=1:=by
  apply Real.sqrt_le_one.mpr
  rw [div_le_iff₀ (pos i hi),one_mul]
  exact_mod_cast diag i hi
 have nn (i:I):0<=c i:=Real.sqrt_nonneg _
 have eq (R:Finset J) (i j:I) :
  dot R v i j=c i*c j*(gram R f i j:ℝ)/100000000000000:=by
  unfold dot v gram
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring
 have upper' (i j:I) (hi:i ∈ S) (hj:j ∈ S) (u:ℚ) (un:0<=(u:ℝ))
  (h:gram Q f i j<=u*unit77):dot Q v i j<=(u:ℝ):=by
  rw [eq,div_le_iff₀ (by norm_num:(0:ℝ) < 100000000000000)]
  have t:(gram Q f i j:ℝ)<=(u:ℝ)*100000000000000:=by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left t (mul_nonneg (nn i) (nn j))).trans
   (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (nn j) (le i hi)).trans (le j hj)))
 apply reserve S Q v T sub cnt hl (by exact_mod_cast hs) (by exact_mod_cast hm)
 ·intro i hi
  rw [eq,<- sq]
  have hd:=hl.1
  have t:=pos i hi
  unfold c
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne',mul_div_cancel_right₀ _ (by norm_num)]
 ·exact fun i hi => upper' i i hi hi m hl.2.2.1 (top i hi)
 exact fun i hi j hj ne => upper' i j hi hj s hl.2.1 (pair i hi j hj ne)
/-- At unit negative separation, a diagonal of at most 800000 units
    permits 800001 vectors. -/
theorem high (f:I->J->ℚ)
 (top : ∀ i ∈ S,gram Q f i i ≤ 800000*unit77)
 (pair : ∀ i ∈ S,∀ j ∈ S,i ≠ j->gram Q f i j ≤ -unit77) :
 S.card<=800001:=by
 have pos:0<=∑ i ∈ S,∑ j ∈ S,gram Q f i j:=by
  calc
   _<=∑ x ∈ Q,(∑ i ∈ S,f i x)^2:=Finset.sum_nonneg fun _ _ => sq_nonneg _
   _=_:=by
    unfold gram
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
 have each (i:I) (hi:i ∈ S) :
  (∑ j ∈ S,gram Q f i j)<=800001*unit77-S.card*unit77:=by
  calc
   _<=∑ j ∈ S,((if i=j then 800001*unit77 else 0)-unit77):=by
    apply Finset.sum_le_sum
    intro j hj
    split
    ·subst j
     exact (top i hi).trans (by norm_num [unit77])
    ·simpa only [zero_sub] using pair i hi j hj ‹_›
   _=_:=by simp [Finset.sum_sub_distrib,hi]
 have z:=pos.trans (Finset.sum_le_sum each)
 rw [Finset.sum_const,nsmul_eq_mul] at z
 by_contra! bad
 have hb:(800001:ℚ) < S.card:=by exact_mod_cast bad
 exact (not_lt_of_ge z) (mul_neg_of_pos_of_neg (by positivity)
  (sub_neg.mpr (mul_lt_mul_of_pos_right hb (by norm_num [unit77]))))
end ProximityPrize.SubmissionBinaryLower.ucD.Count77
end

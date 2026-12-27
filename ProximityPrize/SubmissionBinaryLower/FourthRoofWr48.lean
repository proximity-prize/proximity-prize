import ProximityPrize.SubmissionBinaryLower.FourthRoofLinear48
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
section
include K in
theorem six49 (V:Finset K) (card:7≤ V.card) (H:ℕ)
  (a b c d e f g:K[X])
  (small:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree≤ H):
  b.natDegree≤ H∧d.natDegree≤ H∧f.natDegree≤ H:=by
 suffices hh: ∀j,H< j→ b.coeff j=0∧d.coeff j=0∧f.coeff j=0 by
  exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.2⟩
 intro j hj
 let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
  C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
 have cap:p.natDegree≤6:=by
  unfold p
  repeat first | apply (natDegree_add_le _ _).trans | apply max_le
  ·rw[natDegree_C];decide
  all_goals exact (natDegree_C_mul_le _ _).trans (by simp)
 have pz:p=0:=by
  by_contra pn
  have sub:V⊆p.roots.toFinset:=by
   intro z hz
   rw[Multiset.mem_toFinset,mem_roots pn]
   have h:=coeff_eq_zero_of_natDegree_lt ((small z hz).trans_lt hj)
   simp only[coeff_add,coeff_C_mul] at h
   simpa only [IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
    mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
  have c:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap))
  omega
 have atj (j:ℕ):p.coeff j=0:=by rw[pz,coeff_zero]
 have h1:=atj 1
 have h3:=atj 3
 have h5:=atj 5
 norm_num[p,coeff_add,coeff_C_mul,coeff_X_pow] at h1 h3 h5
 exact ⟨h1,h3,h5⟩
end
section
open B6407ExteriorHasse
noncomputable def class49 (M₀ M₁ M₂ a b c P Q:K[X]):=
  Q^6*M₀+Q^4*M₁*P^2+Q^2*M₂*P^4+(Q*P*(a*P^4+b*P^2*Q^2+c*Q^4)).derivative
private theorem split49 (M₀ M₁ M₂ a b c P Q:K[X]):
  class49 M₀ M₁ M₂ a b c P Q =
  Q^4*(Q^2*M₀+M₁*P^2+(Q*P*c).derivative)+
  Q^2*P^2*(M₂*P^2+(Q*P*b).derivative)+P^4*(Q*P*a).derivative:=by
 unfold class49
 rw[show Q*P*(a*P^4+b*P^2*Q^2+c*Q^4) =
   (Q*P*a)*P^4+(Q*P*b)*(P*Q)^2+(Q*P*c)*Q^4 by ring,
   derivative_add,derivative_add,derivative_mul (f:=Q*P*a),
   derivative_mul (f:=Q*P*b),derivative_mul (f:=Q*P*c),
   derivative_square,derivative_fourth,derivative_fourth]
 ring
private theorem split49d (T R V a:K[X]) (z:K):
  ((T+C z*R)*(C z*V)*a).derivative=
  C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
 rw[show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw[map_pow];ring,
   derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
 ring
theorem odd49 (U:Finset K) (card:7≤ U.card)
  (M₀ M₁ M₂ a b c T R V:K[X]) (H:ℕ)
  (small:∀z∈U,(class49 M₀ M₁ M₂ a b c (C z*V) (T+C z*R)).natDegree≤ H):
  (T^4*(T*V*c).derivative).natDegree≤ H ∧
  (T^2*(V^2*(T*V*b).derivative)).natDegree≤ H ∧
  (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree≤ H:=by
 let W₀:=T^2*M₀
 let W₁:=R^2*M₀+M₁*V^2+(R*V*c).derivative
 let W₂:=V^2*(M₂*V^2+(R*V*b).derivative)
 let W₃:=V^4*(R*V*a).derivative
 refine six49 U card H (T^4*W₀) _ (T^4*W₁) _ (R^4*W₀+T^2*W₂) _ (R^4*W₁+R^2*W₂+W₃) ?_
 intro z hz
 have two:(T+C z*R)^2=T^2+C z^2*R^2:=by rw[add_pow_char _ _ 2,mul_pow]
 have four:(T+C z*R)^4=T^4+C z^4*R^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 refine Eq.trans_le (congrArg natDegree ?_) (small z hz)
 rw[split49,split49d,split49d,split49d,four,two]
 unfold W₀ W₁ W₂ W₃
 simp only[map_pow]
 ring
end
section
theorem power49 (T R V a b c:K[X]) (W w e d:ℕ)
  (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
  (vn:V≠0) (vd:V.natDegree=d+w+e)
  (wh:4*(w+e)≤ W)
  (p0:(T^4*(T*V*c).derivative).natDegree≤6*d+W)
  (p1:(T^2*(V^2*(T*V*b).derivative)).natDegree≤6*d+W)
  (p2:(V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative).natDegree≤6*d+W):
  (T*V*c).derivative.natDegree≤2*d+W ∧
  (T*V*b).derivative.natDegree+2*(w+e)≤2*d+W ∧
  (T*V*a).derivative.natDegree+4*(w+e)≤2*d+W:=by
 have b0:(T*V*c).derivative.natDegree≤2*d+W:=by
  by_cases h:(T*V*c).derivative=0
  ·simp[h]
  rw[natDegree_mul (pow_ne_zero _ tn) h,natDegree_pow] at p0
  omega
 have b1:(T*V*b).derivative.natDegree+2*(w+e)≤2*d+W:=by
  by_cases h:(T*V*b).derivative=0
  ·rw[h,natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero _ tn) (mul_ne_zero (pow_ne_zero _ vn) h),
   natDegree_mul (pow_ne_zero _ vn) h,natDegree_pow,natDegree_pow] at p1
  omega
 refine ⟨b0,b1,?_⟩
 have rb:(R^2*(V^2*(T*V*b).derivative)).natDegree≤6*d+W:=by
  have l:=natDegree_mul_le (p:=R^2) (q:=V^2*(T*V*b).derivative)
  have h:=natDegree_mul_le (p:=V^2) (q:=(T*V*b).derivative)
  rw[natDegree_pow] at l h
  omega
 have rc:(R^4*(T*V*c).derivative).natDegree≤6*d+W:=by
  have l:=natDegree_mul_le (p:=R^4) (q:=(T*V*c).derivative)
  rw[natDegree_pow] at l
  omega
 have keep (x y:K[X]) (xy:(x+y).natDegree≤6*d+W) (hy:y.natDegree≤6*d+W):x.natDegree≤6*d+W:=by
  conv_lhs=>rw[←add_sub_cancel_right x y]
  exact (natDegree_sub_le _ _).trans (max_le xy hy)
 have last:=keep _ _ (keep _ _ p2 rc) rb
 by_cases h:(T*V*a).derivative=0
 ·rw[h,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ vn) h,natDegree_pow] at last
 omega
end
section
include K in
theorem evenSix49 (V:Finset K) (card:7≤ V.card) (H:ℕ)
  (a b c d e f g:K[X])
  (small:∀z∈V,(a+C z*b+C (z^2)*c+C (z^3)*d+C (z^4)*e+C (z^5)*f+C (z^6)*g).natDegree≤ H):
  c.natDegree≤ H∧e.natDegree≤ H∧g.natDegree≤ H:=by
 suffices hh: ∀j,H< j→ c.coeff j=0∧e.coeff j=0∧g.coeff j=0 by
  exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.1,
   natDegree_le_iff_coeff_eq_zero.mpr fun j h=>(hh j h).2.2⟩
 intro j hj
 let p:=C (a.coeff j)+C (b.coeff j)*X+C (c.coeff j)*X^2+C (d.coeff j)*X^3+
  C (e.coeff j)*X^4+C (f.coeff j)*X^5+C (g.coeff j)*X^6
 have cap:p.natDegree≤6:=by
  unfold p
  repeat first | apply (natDegree_add_le _ _).trans | apply max_le
  ·rw[natDegree_C];decide
  all_goals exact (natDegree_C_mul_le _ _).trans (by simp)
 have pz:p=0:=by
  by_contra pn
  have sub:V⊆p.roots.toFinset:=by
   intro z hz
   rw[Multiset.mem_toFinset,mem_roots pn]
   have h:=coeff_eq_zero_of_natDegree_lt ((small z hz).trans_lt hj)
   simp only[coeff_add,coeff_C_mul] at h
   simpa only [IsRoot,p,eval_add,eval_C,eval_mul,eval_pow,eval_X,mul_comm (b.coeff j),
    mul_comm (c.coeff j),mul_comm (d.coeff j),mul_comm (e.coeff j),mul_comm (f.coeff j),mul_comm (g.coeff j)] using h
  have c:=(Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap))
  omega
 have atj (j:ℕ):p.coeff j=0:=by rw[pz,coeff_zero]
 have h1:=atj 2
 have h3:=atj 4
 have h5:=atj 6
 norm_num[p,coeff_add,coeff_C_mul,coeff_X_pow] at h1 h3 h5
 exact ⟨h1,h3,h5⟩
open B6407ExteriorHasse
private theorem splitE49 (M₀ M₁ M₂ a b c P Q:K[X]):
  class49 M₀ M₁ M₂ a b c P Q =
  Q^4*(Q^2*M₀+M₁*P^2+(Q*P*c).derivative)+
  Q^2*P^2*(M₂*P^2+(Q*P*b).derivative)+P^4*(Q*P*a).derivative:=by
 unfold class49
 rw[show Q*P*(a*P^4+b*P^2*Q^2+c*Q^4) =
   (Q*P*a)*P^4+(Q*P*b)*(P*Q)^2+(Q*P*c)*Q^4 by ring,
   derivative_add,derivative_add,derivative_mul (f:=Q*P*a),
   derivative_mul (f:=Q*P*b),derivative_mul (f:=Q*P*c),
   derivative_square,derivative_fourth,derivative_fourth]
 ring
private theorem splitE49d (T R V a:K[X]) (z:K):
  ((T+C z*R)*(C z*V)*a).derivative=
  C z*(T*V*a).derivative+C z^2*(R*V*a).derivative:=by
 rw[show (T+C z*R)*(C z*V)*a=C z*(T*V*a)+C (z^2)*(R*V*a) by rw[map_pow];ring,
   derivative_add,derivative_mul (f:=C z),derivative_mul (f:=C (z^2)),derivative_C,derivative_C,map_pow]
 ring
theorem even49 (U:Finset K) (card:7≤ U.card)
  (M₀ M₁ M₂ a b c T R V:K[X]) (H:ℕ)
  (small:∀z∈U,(class49 M₀ M₁ M₂ a b c (C z*V) (T+C z*R)).natDegree≤ H):
  (T^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)).natDegree≤ H ∧
  (R^4*(T^2*M₀)+T^2*(V^2*(M₂*V^2+(R*V*b).derivative))).natDegree≤ H ∧
  (R^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)+R^2*(V^2*(M₂*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree≤ H:=by
 let W₀:=T^2*M₀
 let W₁:=R^2*M₀+M₁*V^2+(R*V*c).derivative
 let W₂:=V^2*(M₂*V^2+(R*V*b).derivative)
 let W₃:=V^4*(R*V*a).derivative
 refine evenSix49 U card H (T^4*W₀) (T^4*(T*V*c).derivative) (T^4*W₁)
  (T^2*(V^2*(T*V*b).derivative)) (R^4*W₀+T^2*W₂)
  (V^4*(T*V*a).derivative+R^2*(V^2*(T*V*b).derivative)+R^4*(T*V*c).derivative)
  (R^4*W₁+R^2*W₂+W₃) ?_
 intro z hz
 have two:(T+C z*R)^2=T^2+C z^2*R^2:=by rw[add_pow_char _ _ 2,mul_pow]
 have four:(T+C z*R)^4=T^4+C z^4*R^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 refine Eq.trans_le (congrArg natDegree ?_) (small z hz)
 rw[splitE49,splitE49d,splitE49d,splitE49d,four,two]
 unfold W₀ W₁ W₂ W₃
 simp only[map_pow]
 ring
end
section
open B6407ExteriorHasse
private theorem drop49 (x y:K[X]) (k:ℕ) (sm:(x+y).natDegree≤ k) (sy:y.natDegree≤ k):
  x.natDegree≤ k:=by
 conv_lhs=>rw[←add_sub_cancel_right x y]
 exact (natDegree_sub_le _ _).trans (max_le sm sy)
private theorem shrink49 (T A:K[X]) (tn:T≠0) (k n m:ℕ) (ge:m≤ k)
  (bound:(T^n*A).natDegree+m≤ n*T.natDegree+k):A.natDegree+m≤ k:=by
 by_cases z:A=0
 ·rw[z,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ tn) z,natDegree_pow] at bound
 omega
theorem mirror49 (T R V M₀ M₁ M₂ a b c:K[X]) (W w d:ℕ)
  (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
  (vn:V≠0) (vd:V.natDegree=d+w)
  (wh:4*w≤ W) (m0:M₀.natDegree≤ W)
  (p0:(T^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)).natDegree≤6*d+W)
  (p1:(R^4*(T^2*M₀)+T^2*(V^2*(M₂*V^2+(R*V*b).derivative))).natDegree≤6*d+W)
  (p2:(R^4*(R^2*M₀+M₁*V^2+(R*V*c).derivative)+R^2*(V^2*(M₂*V^2+(R*V*b).derivative))+V^4*(R*V*a).derivative).natDegree≤6*d+W):
  (M₁*V^2+(R*V*c).derivative).natDegree≤2*d+W ∧
  (M₂*V^2+(R*V*b).derivative).natDegree+2*w≤2*d+W ∧
  (R*V*a).derivative.natDegree+4*w≤2*d+W:=by
 have a1:(R^2*M₀+M₁*V^2+(R*V*c).derivative).natDegree≤2*d+W:=by
  exact shrink49 T _ tn _ 4 0 (by omega) (by rw[td];omega)
 have a2:(V^2*(M₂*V^2+(R*V*b).derivative)).natDegree≤4*d+W:=by
  have e:(R^4*(T^2*M₀)).natDegree≤6*d+W:=by
   have l:=natDegree_mul_le (p:=R^4) (q:=T^2*M₀)
   have t:=natDegree_mul_le (p:=T^2) (q:=M₀)
   rw[natDegree_pow] at l t
   omega
  rw[add_comm] at p1
  have b2:=drop49 _ _ _ p1 e
  exact shrink49 T _ tn _ 2 0 (by omega) (by rw[td];omega)
 have a3:(V^4*(R*V*a).derivative).natDegree≤6*d+W:=by
  rw[add_comm] at p2
  apply drop49 _ _ _ p2
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 refine ⟨?_,?_,?_⟩
 ·rw[add_assoc,add_comm] at a1
  exact drop49 _ _ _ a1 (natDegree_mul_le.trans (by rw[natDegree_pow];omega))
 ·by_cases z:(M₂*V^2+(R*V*b).derivative)=0
  ·rw[z,natDegree_zero];omega
  rw[natDegree_mul (pow_ne_zero _ vn) z,natDegree_pow] at a2
  omega
 by_cases z:(R*V*a).derivative=0
 ·rw[z,natDegree_zero];omega
 rw[natDegree_mul (pow_ne_zero _ vn) z,natDegree_pow] at a3
 omega
theorem mirror_grade49 (T R V M a b:K[X]) (W w e d L s:ℕ)
  (tn:T≠0) (td:T.natDegree=d) (rd:R.natDegree≤ d)
  (vn:V≠0) (vd:V.natDegree=d+w+e)
  (an:a≠0) (ad:a.natDegree+4*(w+e)+w+s≤ W+1) (bd:b.natDegree+L+w+s≤ W+1)
  (low:L+2*(w+e)≤ W)
  (tl:(T*V*b).derivative.natDegree+L≤2*d+W)
  (tz:(T*V*a).derivative.natDegree+4*(w+e)≤2*d+W)
  (rz:(R*V*a).derivative.natDegree+4*(w+e)≤2*d+W)
  (rl:(M*V^2+(R*V*b).derivative).natDegree+L≤2*d+W):
  M.natDegree+L+2*(w+e)+a.natDegree+4*(w+e)+w+s≤2*W+1:=by
 by_cases h:M=0
 ·rw[h,natDegree_zero];omega
 have id:T*a*(M*V^2)=T*a*(M*V^2+(R*V*b).derivative)+
   T*b*(R*V*a).derivative+R*a*(T*V*b).derivative+R*b*(T*V*a).derivative:=by
  simp only[derivative_mul]
  linear_combination -(T*a*b*R.derivative*V+T*a*b*R*V.derivative+
   T*a*R*V*b.derivative+T*b*R*V*a.derivative+R*a*b*T.derivative*V+
   R*a*b*T*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
 have up:(T*a*(M*V^2)).natDegree+L+4*(w+e)+w+s≤3*d+2*W+1:=by
  rw[id]
  have tt (q p r:K[X]):(q*p*r).natDegree≤ q.natDegree+p.natDegree+r.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
  have l:=(natDegree_add_le (T*a*(M*V^2+(R*V*b).derivative)+
   T*b*(R*V*a).derivative+R*a*(T*V*b).derivative) (R*b*(T*V*a).derivative)).trans
   (max_le_max ((natDegree_add_le _ _).trans
    (max_le_max ((natDegree_add_le _ _).trans
     (max_le_max (tt _ _ _) (tt _ _ _))) (tt _ _ _))) (tt _ _ _))
  omega
 rw[natDegree_mul (mul_ne_zero tn an) (mul_ne_zero h (pow_ne_zero _ vn)),
  natDegree_mul tn an,natDegree_mul h (pow_ne_zero _ vn),natDegree_pow] at up
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47
section
theorem enough49 (u:v.Equiv w) (a:Span47.Param47 S 84 f.a) {z:K} (hz:z∈S):
  ∃L⊆u.V,7≤ L.card∧∀x∈L,(j.h z).natDegree≤(j.h x).natDegree:=by
 obtain ⟨F,fd,fe⟩:=a (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z hz)
 have fn:F≠0:=by
  intro e
  exact n ((fe z hz).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card≤84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let L:=u.V \ F.roots.toFinset
 have low(x:K)(hx:x∈L):(j.h z).natDegree≤(j.h x).natDegree:=by
  obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree≤(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ hz,j.ea _ mem,natDegree_mul (j.hn z hz) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.V.card≤ L.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans fc
  unfold L
  lia
 have:=u.size
 exact ⟨L,Finset.sdiff_subset,by lia,low⟩
theorem samples49 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
  (pa:Span47.Param47 S 84 f.a)
  {z:K} (h0:z=u.z∨z∈u.V) (hz:p.Good z):
  let T:=p.r z*v.t
  let R:=p.r₁*v.t
  ∃U:Finset K,7≤ U.card∧R.natDegree≤ T.natDegree ∧
   ∀x∈U,(class49 (w.M0 z) (w.M1 z) (w.M2 z) (f.a z) (f.H*f.b z) (f.c z)
     (C x*v.V) (T+C x*R)).natDegree≤6*T.natDegree+g.WF:=by
 let T:=p.r z*v.t
 let R:=p.r₁*v.t
 let a (x:K):=z^q+x^q
 have inj:Function.Injective a:=by
  intro x y he
  have e:x^q=y^q:=add_left_cancel he
  by_contra n
  exact gapn hq n (by unfold gap LinearJet.x;rw[e,CharTwo.add_self_eq_zero])
 have eq (x:K):T+C (a x)*R=p.r x*v.t:=by
  unfold T R a LinearJet.Pencil.r LinearJet.x
  rw[map_add]
  linear_combination C (z^q)*p.r₁*v.t*CharTwo.two_eq_zero (R:=K[X])
 have eq' (x:K):C (a x)*v.V=v.u z x:=by
  unfold a LinearJet.Pencil.Reduced.u LinearJet.x
  rw[map_add]
 have rs:(p.r z).natDegree=(p.r u.z).natDegree:=by
  rcases h0 with e|e
  ·rw[e]
  exact (u.same _ e).symm
 have re (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=rs.trans (u.same _ hx)
 obtain ⟨L,sub,sz,hh⟩:=enough49 u pa hz.mem
 refine ⟨L.image a,by rw[Finset.card_image_of_injective _ inj];exact sz,?_,?_⟩
 ·obtain ⟨x,hx,y,hy,zx,_⟩:=enough48 u pa hz.mem
  have an:C (a x)≠0:=by
   unfold a
   rw[map_add]
   exact gapn hq zx
  by_cases rn:R=0
  ·change R.natDegree≤_
   rw[rn,natDegree_zero]
   exact Nat.zero_le _
  have c:C (a x)*R=p.r x*v.t-T:=by rw[←eq];ring
  have b:=(congrArg natDegree c).le.trans (natDegree_sub_le _ _)
  rw[natDegree_mul an rn,natDegree_C,zero_add,natDegree_mul (u.good x hx).rn v.tn,
    ←re x hx] at b
  change R.natDegree≤ T.natDegree
  unfold T at *
  rw[natDegree_mul hz.rn v.tn] at b ⊢
  simpa using b
 ·intro l hl
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hl
  have xy:=sub hx
  have d:=mf_cap48 (pin.d x (u.good x xy).mem).D 0
  rw[←pin.m0 x (u.good x xy).mem] at d
  have md:=(show (w.M0 x).natDegree≤ g.WF by simpa only [Fin.val_zero,mul_zero,zero_mul,add_zero,(pin.d _ _).weight] using d)
  have cap:=crossing_cap48 u h0 xy hz (re _ xy) (hh x hx) _ md
  unfold LinearJet.Pencil.con at cap
  rw[form48 hz.mem,←re _ xy] at cap
  change (class49 _ _ _ _ _ _ _ (T+C (a x)*R)).natDegree≤6*T.natDegree+g.WF
  rw[eq,eq']
  unfold T
  rw[natDegree_mul hz.rn v.tn]
  exact cap
end
section
theorem energy48 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
  (pa:Span47.Param47 S 84 f.a)
  {z:K} (h0:z=u.z∨z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e):
  (w.M1 z).natDegree+2*wY+e≤ g.WF∧(w.M2 z).natDegree+4*wY+3*e≤ g.WF:=by
 have hz:p.Good z:=h0.elim (fun h=> h.symm ▸ u.hz) (u.good z)
 by_cases he:e=0
 ·have one:=mf_cap48 (pin.d _ hz.mem).D 1
  have two:=mf_cap48 (pin.d _ hz.mem).D 2
  rw[←pin.m1,(pin.d _ hz.mem).weight] at one
  rw[←pin.m2,(pin.d _ hz.mem).weight] at two
  simp only[he,mul_zero,add_zero]
  exact ⟨one,two⟩
 have hv:v.V≠0:=by
  intro k
  simp[excess,k] at de
  omega
 have rs:(p.r z).natDegree=(p.r u.z).natDegree:=by
  rcases h0 with e|e
  ·rw[e]
  exact (u.same _ e).symm
 have re (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=rs.trans (u.same _ hx)
 obtain ⟨x,hx,y,hy,zx,zy,xy,ax,ay⟩:=enough48 u pa hz.mem
 let d:=(p.r z).natDegree+v.t.natDegree
 have cap(t:K)(ht:t∈u.V):(p.r t*v.t).natDegree=d:=by
  rw[natDegree_mul (u.good t ht).rn v.tn,←re _ ht]
 have ud (x y:K)(n:x≠y):(v.u x y).natDegree=d+wY+e:=by
  rw[(ugap_degree48 hq hv n).2]
  unfold excess at de
  unfold d
  lia
 have a:=mlinear48 u pin hq h0 hx zx hz (re _ hx) hv ax h de (by omega)
 have b:=mlinear48 u pin hq h0 hy zy hz (re _ hy) hv ay h de (by omega)
 have dc:v.u z x*(p.r y*v.t)+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
  rw[mul_comm (v.u z x),triangle48]
 have hn:=mul_ne_zero hz.rn v.tn
 have vn:=(ugap_degree48 hq hv xy.symm).1
 have dd:(p.r z*v.t*v.u y x).natDegree=2*d+wY+e:=by
  rw[natDegree_mul hn vn,natDegree_mul hz.rn v.tn,ud _ _ xy.symm]
  unfold d
  lia
 have lo:4*(wY+e)≤ g.WF:=by
  have:=h.1
  simp only[wY] at *
  lia
 exact solve48 lo (ud _ _ zx) (cap _ hx) (ud _ _ zy) (cap _ hy)
  (dc.symm ▸ mul_ne_zero hn vn) (by rw[dc];exact dd) a b
def Axis49 (D:KerD45Data) (e:ℕ):Prop:=
 e=0∨∃U:K[X],U≠0∧∀i:Fin 3,
  (U*D.gj i).derivative.natDegree+(wY+e)+2*i.val*(wY+e)≤ D.W_F+U.natDegree
theorem axis49 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
  (pa:Span47.Param47 S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z∨z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e):
  Axis49 (pin.d z hz).D e:=by
 by_cases zero:e=0
 ·exact Or.inl zero
 have good:p.Good z:=h0.elim (fun h=> h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold excess at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold excess at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=samples49 u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=odd49 U sz _ _ _ _ _ _ _ _ _ _ sm
 have wide:4*(wY+e)≤ g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.hWF_lo
  rw[(pin.d z hz).weight] at lo
  simp only[wY] at *
  omega
 obtain ⟨c,b,a⟩:=power49 _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
 right
 refine ⟨T*v.V,mul_ne_zero tn vn,?_⟩
 intro i
 rw[natDegree_mul tn vn,(pin.d z hz).weight]
 rw[pin.a z hz] at a
 rw[pin.b z hz] at b
 rw[pin.c z hz] at c
 fin_cases i
 ·change (T*v.V*(pin.d z hz).D.gj 0).derivative.natDegree+(wY+e)+0*(wY+e)≤_
  omega
 ·change (T*v.V*(pin.d z hz).D.gj 1).derivative.natDegree+(wY+e)+2*(wY+e)≤_
  omega
 ·change (T*v.V*(pin.d z hz).D.gj 2).derivative.natDegree+(wY+e)+4*(wY+e)≤_
  omega
def JetRoof48 (D:KerD45Data) (e:ℕ):Prop:=
 (D.gj 2).natDegree+4*e+5242874≤ D.W_F ∧
 (D.gj 1).natDegree+2*e+2+5242874≤2097152+D.W_F ∧
 (Mi D 1).natDegree+2*wY+e≤ D.W_F∧(Mi D 2).natDegree+4*wY+3*e≤ D.W_F∧Axis49 D e
theorem roof48 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
  (pa:Span47.Param47 S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z∨z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e):
  JetRoof48 (pin.d z hz).D e:=by
 have t:=energy48 u pin hq pa h0 h de
 have wf:=(pin.d z hz).D.hWF_lo
 rw[(pin.d z hz).weight] at wf
 unfold JetRoof48
 refine ⟨?_,?_,?_,?_,axis49 u pin hq pa hz h0 h de⟩
 all_goals simp only[←pin.a,←pin.b,←pin.m1,←pin.m2,(pin.d z hz).weight]
 all_goals obtain ⟨a,b⟩:=h;simp only[wY] at *;lia
end
end Roof47
end LinearJet.Pencil.Reduced
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem roofheight48 {D:KerD45Data} {ix:ℕ} (H:JetRoof48 D ix) (i:Fin 3):
  (D.gj i).natDegree+(2*i.val*wY+wY)+2*i.val*ix≤ D.W_F+1 ∧
  (Mi D i).natDegree+2*i.val*wY+2*i.val*ix≤ D.W_F+ix:=by
 obtain ⟨a,b,c,d,_⟩:=H
 fin_cases i
 ·have l:=D.natDegree_gj_le 0
  have u:=D.hWF_lo
  have m:=mf_cap48 D 0
  simp[wY] at *
  lia
 ·simp[wY] at *
  lia
 ·simp[wY] at *
  lia
theorem roofheight_int48 {D:KerD45Data} {ix:ℕ} (H:JetRoof48 D ix) (i:Fin 3):
  ((D.gj i).natDegree:ℤ)+ (2*i.val*wY+wY)+2*i.val*ix≤ D.W_F+1 ∧
  ((Mi D i).natDegree:ℤ)+2*i.val*wY+2*i.val*ix≤ D.W_F+ix:=by
 exact_mod_cast roofheight48 H i
theorem native_wronskian_ax49 {D:KerD45Data} {ix:ℕ} (H:JetRoof48 D ix)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+2*ix≤
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 let I:=2*i.val*wY
 let J:=2*j.val*wY
 have iEq:(I:ℤ)=2*(i.val:ℤ)*wY:=by unfold I;push_cast;rfl
 have jEq:(J:ℤ)=2*(j.val:ℤ)*wY:=by unfold J;push_cast;rfl
 rw[←iEq,←jEq]
 have gi:=(roofheight_int48 H i).1
 have gj:=(roofheight_int48 H j).1
 rw[←iEq] at gi
 rw[←jEq] at gj
 rcases H.2.2.2.2 with he | ⟨U,un0,wide⟩
 ·have hn:(D.gj i*D.gj j).derivative≠0:=fun z=> pow_ne_zero _ un (sq.trans z)
  have hl:(D.gj i*D.gj j).natDegree≠0:=fun z=> hn (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt hl
  rw[←sq,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree≤(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 have w (i:Fin 3):((U*D.gj i).derivative.natDegree:ℤ)+(wY+ix)+
   2*(i.val:ℤ)*(wY+ix)≤ D.W_F+U.natDegree:=by exact_mod_cast wide i
 have wi:=w i
 have wj:=w j
 rw[mul_add,←iEq] at wi
 rw[mul_add,←jEq] at wj
 have rel:U*u^2=D.gj i*(U*D.gj j).derivative+D.gj j*(U*D.gj i).derivative:=by
  simp only[sq,derivative_mul]
  linear_combination -(D.gj i*D.gj j*U.derivative)*CharTwo.two_eq_zero (R:=K[X])
 have b:=(congrArg natDegree rel).le.trans ((natDegree_add_le _ _).trans
  (max_le_max natDegree_mul_le natDegree_mul_le))
 rw[natDegree_mul un0 (pow_ne_zero _ un),natDegree_pow] at b
 omega
theorem native_wronskian_cap48 {D:KerD45Data} (S:KerD45Syzygy D) {ix:ℕ} (H:JetRoof48 D ix)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (spatialDegree (planeValue S)-wY)≤
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 let w:=wY
 let I:=2*i.val*w
 let J:=2*j.val*w
 change 2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max 0 (spatialDegree (planeValue S)-w)≤
  2*(D.W_F:ℤ)+1-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w+ix
 have iEq:(I:ℤ)=2*(i.val:ℤ)*w:=by unfold I;push_cast;rfl
 have jEq:(J:ℤ)=2*(j.val:ℤ)*w:=by unfold J;push_cast;rfl
 rw[←iEq,←jEq]
 have gi:=roofheight_int48 H i
 have gj:=roofheight_int48 H j
 change ((D.gj i).natDegree:ℤ)+(2*i.val*w+w)+2*i.val*ix≤ D.W_F+1 ∧
  ((Mi D i).natDegree:ℤ)+2*i.val*w+2*i.val*ix≤ D.W_F+ix at gi
 change ((D.gj j).natDegree:ℤ)+(2*j.val*w+w)+2*j.val*ix≤ D.W_F+1 ∧
  ((Mi D j).natDegree:ℤ)+2*j.val*w+2*j.val*ix≤ D.W_F+ix at gj
 rw[←iEq] at gi
 rw[←jEq] at gj
 have plain:2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix≤2*(D.W_F:ℤ)+1-I-J-2*w:=by
  have hn:(D.gj i*D.gj j).derivative≠0:=fun z=> pow_ne_zero _ un (sq.trans z)
  have hl:(D.gj i*D.gj j).natDegree≠0:=fun z=> hn (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt hl
  rw[←sq,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree≤(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 by_cases pos:w< spatialDegree (planeValue S)
 ·have vn:planeValue S≠0:=fun z=> by
   rw[z,show spatialDegree (0:E)=0 by simp[spatialDegree]] at pos
   omega
  let Cᵢ:=Mi D i
  let Cⱼ:=Mi D j
  have ci:(Cᵢ.natDegree:ℤ)+(I:ℤ)+2*(i.val:ℤ)*ix≤ D.W_F+ix:=gi.2
  have cj:(Cⱼ.natDegree:ℤ)+(J:ℤ)+2*(j.val:ℤ)*ix≤ D.W_F+ix:=gj.2
  have rel:=native_plane_wronskian_product S i j
  change planeMap (D.gj i*D.gj j).derivative*planeValue S=
   planeMap (D.gj i*Cⱼ+D.gj j*Cᵢ) at rel
  rw[←sq,map_pow] at rel
  have deg:=congrArg spatialDegree rel
  rw[spatialDegree_mul (pow_ne_zero _ (nz _ un)) vn,spatialDegree_pow (nz _ un),
   spatialDegree_algebraMap,spatialDegree_algebraMap] at deg
  have h:((D.gj i*Cⱼ+D.gj j*Cᵢ).natDegree:ℤ)≤
    max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree) (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree):=by
   exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  have b:(max (((D.gj i).natDegree:ℤ)+Cⱼ.natDegree)
    (((D.gj j).natDegree:ℤ)+Cᵢ.natDegree))≤2*(D.W_F:ℤ)+1-I-J-w+ix-2*(i.val:ℤ)*ix-2*(j.val:ℤ)*ix:=
   max_le (by omega) (by omega)
  rw[max_eq_right (by omega)]
  omega
 ·rw[max_eq_left (by omega),add_zero]
  omega
theorem native_wronskian_mx49 {D:KerD45Data} (S:KerD45Syzygy D) {ix:ℕ} (H:JetRoof48 D ix)
  (i j:Fin 3) (u:K[X]) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+2*(i.val:ℤ)*ix+2*(j.val:ℤ)*ix+max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))≤
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY+ix:=by
 rw[←max_add_add_left]
 exact max_le (native_wronskian_ax49 H i j u un sq) (native_wronskian_cap48 S H i j u un sq)

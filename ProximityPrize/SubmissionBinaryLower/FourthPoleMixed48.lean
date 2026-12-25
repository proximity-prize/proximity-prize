import ProximityPrize.SubmissionBinaryLower.FourthPoleTests48
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
theorem top_kill (A P R:K[X][X]) (r:K[X]) (k:ℕ)
  (cop:IsCoprime A.leadingCoeff r) (cap:k< A.natDegree)
  (md:C r∣P-A*R) (high:∀i,k < i → r∣P.coeff i) :
  C r∣P:=by
 let I:=Ideal.span {r}
 let φ:=Ideal.Quotient.mk I
 have rhs (x:K[X]):φ x=0↔r∣x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 have low:(P.map φ).natDegree≤ k:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
  rw[coeff_map]
  exact (rhs _).mpr (high i hi)
 have ep:P.map φ=A.map φ*R.map φ:=by
  obtain ⟨U,e⟩:=md
  have H:=congrArg (fun Q => Polynomial.map φ Q) e
  simp only[Polynomial.map_sub,Polynomial.map_mul,map_C,(rhs r).mpr (dvd_refl _),map_zero,zero_mul] at H
  exact sub_eq_zero.mp H
 have target:P.map φ=0:=by
  by_contra pn
  haveI:Nontrivial (K[X] ⧸ I):=by
   by_contra! h
   exact pn (Subsingleton.elim _ _)
  have rn:R.map φ≠0:=by
   intro e
   exact pn (by rw[ep,e,mul_zero])
  have unit:IsUnit (φ A.leadingCoeff):=(cop.map φ).isUnit_of_dvd
   (by rw[(rhs r).mpr (dvd_refl _)];exact dvd_zero _)
  have lc:(A.map φ).leadingCoeff*(R.map φ).leadingCoeff ≠0:=by
   rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ unit.ne_zero]
   exact fun e => leadingCoeff_ne_zero.mpr rn (unit.mul_left_cancel (e.trans (mul_zero _).symm))
  rw[ep,natDegree_mul' lc,natDegree_map_of_leadingCoeff_ne_zero φ unit.ne_zero] at low
  omega
 apply (C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 rw[←rhs,←coeff_map,target,coeff_zero]
theorem tail_change {R:Type} [CommRing R] (P:R[X]) (z r:R) (k:ℕ)
  (high:∀i,k < i → r∣P.coeff i) :
  r∣(taylor z P).coeff k-P.coeff k:=by
 have rep (n:ℕ) (a:R) :
   r∣(taylor z (monomial n a)).coeff k-(monomial n a).coeff k∨k< n:=by
  by_cases h:k< n
  ·exact Or.inr h
  left
  rw[taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial]
  by_cases en:n=k
  ·simp[en]
  ·simp[en,Nat.choose_eq_zero_of_lt (by omega:n< k)]
 conv_rhs => rw[P.as_sum_range_C_mul_X_pow]
 simp only[map_sum,finset_sum_coeff,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro i hi
 rw[C_mul_X_pow_eq_monomial]
 rcases rep i (P.coeff i) with h|h
 ·exact h
 rw[taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial,Finsupp.single_eq_of_ne (by omega:k≠i),sub_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (high i h) _) _
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
def Span2 {A:Type} [CommRing A] (a b p:A):= ∃u:A,a∣p-b*u
namespace Span2
variable {A:Type} [CommRing A] {a b p:A}
theorem sum {ι:Type} (s:Finset ι) (f:ι→ A)
  (h:∀i∈s,Span2 a b (f i)):Span2 a b (∑i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=> exact ⟨0,by simp⟩
 | @insert i s hi ih=>
  obtain ⟨u,hu⟩:=h i (by simp)
  obtain ⟨v,hv⟩:=ih (fun j hj=> h j (by simp[hj]))
  refine ⟨u+v,?_⟩
  rw[Finset.sum_insert hi,mul_add,add_sub_add_comm]
  exact dvd_add hu hv
theorem either (h:a∣p∨b∣p):Span2 a b p:=by
 rcases h with d|⟨u,h⟩
 ·exact ⟨0,by simpa using d⟩
 exact ⟨u,by rw[h,sub_self];exact dvd_zero _⟩
theorem power (r H J L W:A) (i s j:ℕ) (hi:i≤ s):
  Span2 (r^(4*s+j)) (H^(s+1-j)) (W*(r^4*(r*J+H*L))^i*(r^4*H)^(s-i)):=by
 rw[mul_pow,mul_pow,add_pow,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
 apply sum
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 rw[mul_pow r J,mul_pow H L,←pow_mul,←pow_mul]
 apply either
 by_cases e:j≤ k
 ·left
  have d:r^(4*s+j)∣r^(4*i)*r^k*r^(4*(s-i)):=by
   rw[←pow_add,←pow_add]
   exact pow_dvd_pow _ (by omega)
  apply d.trans
  exact ⟨W*J^k*H^(i-k)*L^(i-k)*(i.choose k:A)*H^(s-i),by ring⟩
 right
 have d:H^(s+1-j)∣H^(i-k)*H^(s-i):=by
  rw[←pow_add]
  exact pow_dvd_pow _ (by omega)
 apply d.trans
 exact ⟨W*r^(4*i)*r^k*J^k*L^(i-k)*(i.choose k:A)*r^(4*(s-i)),by ring⟩
end Span2
def pull (μ r:K[X]) (P:K[X][X]):=(taylor μ P).comp (C r*X)
structure Cone (s:ℕ) (μ r:K[X]) (H Q:K[X][X]):Prop where
 rn:r≠0
 cop:IsCoprime H.leadingCoeff r
 deg:H.natDegree=4
 base:C (r^(4*s))∣pull μ r Q
 all: ∀j:ℕ,Span2 (C (r^(4*s+j))) (H^(s+1-j)) (pull μ r Q)
theorem from_shape (s:ℕ) (μ r:K[X]) (H J L:K[X][X]) (F G:K[X][X][X])
  (rn:r≠0) (cop:IsCoprime H.leadingCoeff r) (deg:H.natDegree=4)
  (h:pull μ r (F.coeff 1)=C r^4*H)
  (f:pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)):
  Cone s μ r H (F.resultant G 1 s):=by
 have hom:pull μ r=fun P:K[X][X]=>compRingHom (C r*X) (compRingHom (X+C μ) P):=by
  funext P
  simp[pull,taylor_apply]
 refine ⟨rn,cop,deg,?_,fun j=> ?_⟩
 ·rw[resultant_deg1_char2,hom,map_pow]
  simp only[map_sum,map_mul,map_pow]
  apply Finset.dvd_sum
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  change C r^(4*s)∣pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i)
  rw[h,f,mul_pow,mul_pow,←pow_mul,←pow_mul]
  have eq:C r^(4*s)=C r^(4*i)*C r^(4*(s-i)):=by rw[←pow_add];congr 1;omega
  rw[eq]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
 rw[resultant_deg1_char2,hom,map_pow]
 simp only[map_sum,map_mul,map_pow]
 apply Span2.sum
 intro i hi
 change Span2 _ _ (pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i))
 rw[h,f]
 exact Span2.power _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
section
def free (s a k:ℕ):=min (5*a) ((5*(4*s-k)+3)/4)
namespace Cone
variable {s:ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c
theorem improve (j k p:ℕ) (cap:k<4*(s+1-j)) (room:4*s+j≤ p+k+1)
  (hi:∀i,k < i → r^p∣Q.coeff i) :
  C (r^(4*s+j))∣pull μ r Q:=by
 obtain ⟨U,hu⟩:=c.all j
 apply top_kill (H^(s+1-j)) _ U _ k _ _ hu
 ·intro i e
  unfold pull
  rw[comp_C_mul_X_coeff]
  have h:=tail_change Q μ (r^p) i (fun n hn=>hi n (by omega))
  have v:=(dvd_sub_left (hi i e)).mp h
  exact (pow_dvd_pow _ (by omega:4*s+j≤ p+i)).trans (by
   rw[pow_add]
   exact mul_dvd_mul v (dvd_refl _))
 ·rw[leadingCoeff_pow]
  exact c.cop.pow
 ·rw[natDegree_pow,c.deg,mul_comm]
  exact cap
theorem initial (a k:ℕ) (hi:∀i,k < i → r^(5*a)∣Q.coeff i) :
  r^(free s a k)∣Q.coeff k:=by
 by_cases hk:4*s≤ k
 ·simp[free,Nat.sub_eq_zero_of_le hk]
 let p:=free s a k
 let j:=p+k-4*s
 have cap:k<4*(s+1-j):=by unfold j p free;omega
 have big:C (r^(4*s+j))∣pull μ r Q:=by
  by_cases v:5*a+k<4*s
  ·have h:j=0:=by unfold j p free;omega
   rw[h,add_zero]
   exact c.base
  exact c.improve j k (5*a) cap (by unfold j p free;omega) hi
 have dvd:=(C_dvd_iff_dvd_coeff _ _).mp big k
 unfold pull at dvd
 rw[comp_C_mul_X_coeff] at dvd
 have e:r^p*r^k∣(taylor μ Q).coeff k*r^k:=by
  rw[←pow_add]
  exact (pow_dvd_pow _ (by unfold j;omega:p+k≤4*s+j)).trans dvd
 have t:=(mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp e
 have u:=tail_change Q μ (r^p) k (fun i h=> (pow_dvd_pow _
  (show p≤5*a from min_le_left _ _)).trans (hi i h))
 exact (dvd_sub_right t).mp u
theorem deep (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i) :
  C (r^(4*s+a))∣pull μ r Q :=
 c.improve a (4*(s-a)) (5*a) (by omega) (by omega) (fun i _=>all i)
end Cone
end
namespace Cone
variable {s:ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c
theorem clip_eval (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i)
  (P b:K[X]) (br:b∣r) (bp:b∣P-μ) :
  r^(5*a)*b^(4*(s-a))∣Q.eval P:=by
 have E:(taylor μ Q).eval (P-μ)=Q.eval P:=by
  rw[taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
 rw[←E,eval_eq_sum_range]
 refine Finset.dvd_sum fun i _=>?_
 by_cases hi:4*(s-a) ≤ i
 ·have t:=tail_change Q μ (r^(5*a)) i (fun j _=>all j)
  exact mul_dvd_mul ((dvd_sub_left (all i)).mp t)
   ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd bp i))
 have h:=(C_dvd_iff_dvd_coeff _ _).mp (c.deep a ha all) i
 unfold pull at h
 rw[comp_C_mul_X_coeff,
  show 4*s+a=(5*a+(4*(s-a)-i))+i by omega,pow_add _ _ i] at h
 have t:=(mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp h
 rw[pow_add] at t
 rw[show b^(4*(s-a))=b^(4*(s-a)-i)*b^i by rw[←pow_add,Nat.sub_add_cancel (by omega)],
  ←mul_assoc]
 exact mul_dvd_mul ((mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd br _)).trans t)
  (pow_dvd_pow_of_dvd bp _)
theorem boost (a:ℕ) (ha:a≤ s) (all:∀i,r^(5*a)∣Q.coeff i)
  (P b e h G:K[X]) (br:r=b*e) (bp:b∣P-μ)
  (ch:IsCoprime r h) (eq:Q.eval P=(b^4*h)^s*G) :
  r^a*e^(4*a)∣G:=by
 have rb:b∣r:=⟨e,br⟩
 have re:e∣r:=⟨b,by rw[br,mul_comm]⟩
 have t:=c.clip_eval a ha all P b rb bp
 have ee:r^(5*a)*b^(4*(s-a))=b^(4*s)*(r^a*e^(4*a)):=by
  rw[show 5*a=a+4*a by omega,pow_add r a,
   show 4*s=4*a+4*(s-a) by omega,pow_add b (4*a),
   show r^(4*a)=b^(4*a)*e^(4*a) by rw[←mul_pow,←br]]
  ring
 rw[ee,eq,mul_pow,←pow_mul,mul_assoc] at t
 have bn:b≠0:=ne_zero_of_dvd_ne_zero c.rn rb
 have cop:IsCoprime (r^a*e^(4*a)) (h^s) :=
  ch.pow.mul_left (ch.of_isCoprime_of_dvd_left re).pow
 exact cop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ bn)).mp t)
end Cone
section
open B6402MissedFibres
theorem head_dvd (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pd:P.natDegree≤ d)
  (hi:∀i,k < i → r∣Q.coeff i) :
  r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k:=by
 have mem:(d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k):=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
 rw[coeff_mul,←Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ => P.coeff i.1*Q.coeff i.2) mem]
 apply Finset.dvd_sum
 intro i e
 obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
 have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
 by_cases h:d < i.1
 ·rw[coeff_eq_zero_of_natDegree_lt (pd.trans_lt h),zero_mul]
  exact dvd_zero _
 apply dvd_mul_of_dvd_right
 apply hi
 by_contra! h2
 exact ne (Prod.ext (by omega) (by omega))
theorem euler_Y (Q:K[X][X]) (k:ℕ) :
  (X*Q.derivative).coeff k=Q.coeff k*k:=by
 cases k with
 | zero => simp
 | succ k => rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
theorem div_flow (f h Q:K[X][X]) (r:K[X]) (k:ℕ) (flow0:flow f h Q=0)
  (hd:h.natDegree≤4) (fd:f.natDegree≤5) (dr:r.derivative=0)
  (hi:∀i,k < i → r∣Q.coeff i) :
  r∣h.coeff 4*(Q.coeff k).derivative+f.coeff 5*(Q.coeff k*k):=by
 have hh:=head_dvd h (dXBi Q) 4 k r hd (fun i ei => by
  obtain ⟨U,eq⟩:=hi i ei
  rw[coeff_dXBi,eq,derivative_mul,dr,zero_mul,zero_add]
  exact dvd_mul_right _ _)
 have ff:=head_dvd f (X*Q.derivative) 5 k r fd (fun i ei => by
  rw[euler_Y]
  exact dvd_mul_of_dvd_left (hi i ei) _)
 rw[coeff_dXBi] at hh
 rw[show f*(X*Q.derivative)=X*(f*Q.derivative) by ring,
  show 5+k=4+k+1 by omega,coeff_X_mul,euler_Y] at ff
 have e:=dvd_add hh ff
 rw[sub_add_sub_comm,←coeff_add,show h*dXBi Q+f*Q.derivative=0 from flow0,
  coeff_zero,zero_sub,CharTwo.neg_eq] at e
 exact e
theorem transport_flat (A a V r:K[X]) (k:ℕ) (cp:IsCoprime r a)
  (da:(a*A).derivative=0)
  (div:r∣a*V.derivative+a.derivative*(V*k)) :
  r∣(A^(k%2)*V).derivative:=by
 rw[CharTwo.natCast_eq_mod k] at div
 rcases (show k%2=0∨k%2=1 by omega) with e|e
 ·rw[e,pow_zero,one_mul]
  rw[e,Nat.cast_zero,mul_zero,mul_zero,add_zero] at div
  exact cp.dvd_of_dvd_mul_left div
 rw[e,pow_one]
 rw[e,Nat.cast_one,mul_one] at div
 have h:=dvd_mul_of_dvd_left div A
 rw[derivative_mul] at da
 apply cp.dvd_of_dvd_mul_left
 rw[derivative_mul,show a*(A.derivative*V+A*V.derivative)=
  (a*V.derivative+a.derivative*V)*A by
   linear_combination V*da-(A*a.derivative*V)*(CharTwo.two_eq_zero (R:=K[X]))]
 exact h
theorem even_flow (F G:K[X][X][X]) (s:ℕ) (hF:F.natDegree≤1)
  (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0) :
  flow (F.coeff 0) (F.coeff 1) (F.resultant G 1 s)=0:=by
 rw[resultant_flow _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]
end
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem column [Fintype K] (D s a k m n:ℕ) (A L:K[X])
  (nz:A*L≠0) (room:(A*L).natDegree+n≤ Fintype.card K)
  (size:d+2*(A.natDegree+(m+D*d))< g.S.card*d) (hd:5*a≤ D)
  (capacity:m+D*d< L.natDegree+2*n):
  ∃T:K[X][X] →ₗ[K] (Fin (5*a-free s a k)×Fin q×Fin n→ K), ∀P:K[X][X],
   (∀i,(P.coeff i).natDegree≤ q*D)→P.natDegree≤ m →
   (∀z∈g.S,g.r z^(free s a k)∣P.map (evalRingHom z)) →
   (∀z∈g.S,g.r z^(5*a)∣(A*P.map (evalRingHom z)).derivative) →
   (∀j<5*a,∀u< q,L∣g.jet D j u P) →
   T P=0 → ∀z∈g.S,g.r z^(5*a)∣P.map (evalRingHom z):=by
 let f:=free s a k
 let len:=5*a-f
 have pos:f≤5*a:=min_le_left _ _
 have ltj (i:Fin len):f+i.val<5*a:=by unfold len at i;omega
 have plan:=fun i:Fin len=> g.horizontal D (f+i.val) m n A L nz room size
  ((ltj i).le.trans hd) (lt_of_le_of_lt (Nat.add_le_add (le_refl _)
   (Nat.mul_le_mul_right d (Nat.sub_le D (f+i.val)))) capacity)
 refine ⟨LinearMap.pi (fun i:Fin len×Fin q×Fin n=>
  (LinearMap.proj i.2).comp (plan i.1).choose),?_⟩
 intro P hP pm first ddiv clip zero
 have loop (j:ℕ) (hj:j≤ len): ∀z∈g.S,g.r z^(f+j)∣P.map (evalRingHom z):=by
  induction j with
  | zero=> simpa [f] using first
  | succ j ih=>
   let i:Fin len:=⟨j,hj⟩
   change ∀z∈g.S,g.r z^(f+i.val+1)∣P.map (evalRingHom z)
   refine (plan i).choose_spec P hP pm (ih (by omega))
    (fun z hz=>(pow_dvd_pow _ (ltj i)).trans (ddiv z hz)) (clip _ (ltj i)) ?_
   ext v
   exact congrFun zero (i,v)
 simpa only [len,Nat.add_sub_of_le pos] using loop len (le_refl _)
end Graph
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres
structure Frame (r A μ:K[X]) (F:ContactPoly K) where
 H:K[X][X]
 J:K[X][X]
 L:K[X][X]
 rn:r≠0
 dr:r.derivative=0
 hd:(F.coeff 1).natDegree≤4
 fd:(F.coeff 0).natDegree≤5
 cp:IsCoprime r ((F.coeff 1).coeff 4)
 flat:((F.coeff 1).coeff 4*A).derivative=0
 slope:(F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative
 cop:IsCoprime H.leadingCoeff r
 deg:H.natDegree=4
 h:pull μ r (F.coeff 1)=C r^4*H
 f:pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)
namespace Frame
variable {r A μ:K[X]} {F:ContactPoly K} (x:Frame r A μ F)
theorem cone (G:ContactPoly K) (s:ℕ) :
  Cone s μ r x.H (F.resultant G 1 s) :=
 from_shape _ _ _ _ _ _ _ _ x.rn x.cop x.deg x.h x.f
include x
theorem pay (Q:K[X][X]) (p k:ℕ)
  (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
  (hi:∀i,k < i → r^p∣Q.coeff i) :
  r^p∣(A^(k%2)*Q.coeff k).derivative:=by
 apply transport_flat _ _ _ _ _ x.cp.pow_left x.flat
 rw[←x.slope]
 exact div_flow _ _ _ _ _ fl x.hd x.fd (by rw[derivative_pow,x.dr,mul_zero]) hi
end Frame
def specialize (Q:BiPoly (Polynomial K)) (z:K):BiPoly K :=
 Q.map (Polynomial.mapRingHom (evalRingHom z))
theorem spec_coeff (Q:BiPoly (Polynomial K)) (z:K) (k:ℕ) :
  (specialize Q z).coeff k=(Q.coeff k).map (evalRingHom z):=by
 rw[specialize,coeff_map];rfl
theorem spec_res (F G:ContactPoly (Polynomial K)) (s:ℕ) (z:K) :
  specialize (F.resultant G 1 s) z =
   (evalZContact F z).resultant (evalZContact G z) 1 s:=by
 rw[resultant_deg1_char2,resultant_deg1_char2]
 unfold specialize evalZContact
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl
 intro i _
 simp only[Polynomial.map_mul,Polynomial.map_pow,coeff_map]
 rfl
theorem pole_down (Q:BiPoly (Polynomial K)) (J:ℕ) (Qd:Q.natDegree≤ J)
  (r:K→ K[X]) (S:Finset K) (p:ℕ)
  (step:∀k≤ J,(∀i,k < i → ∀z∈S,r z^p∣(specialize Q z).coeff i) →
   ∀z∈S,r z^p∣(specialize Q z).coeff k) :
  ∀z∈S,∀k,r z^p∣(specialize Q z).coeff k:=by
 have H (n k:ℕ) (hn:J+1≤ k+n):∀z∈S,r z^p∣(specialize Q z).coeff k:=by
  induction n generalizing k with
  | zero =>
   intro z _
   rw[spec_coeff,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),Polynomial.map_zero]
   exact dvd_zero _
  | succ n ih =>
   by_cases h:k≤ J
   ·exact step k h (fun i hi=>ih i (by omega))
   exact ih k (by omega)
 exact fun z hz k => H (J+1) k (by omega) z hz
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
open B6402MissedFibres
theorem spec_flow (F G:ContactPoly (Polynomial K)) (s:ℕ) (hF:F.natDegree≤1)
  (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0) (z:K):
  flow ((evalZContact F z).coeff 0) ((evalZContact F z).coeff 1)
   (specialize (F.resultant G 1 s) z)=0:=by
 let Q:=F.resultant G 1 s
 have E:flow (F.coeff 0) (F.coeff 1) Q=0:=by
  rw[resultant_flow _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]
 let φ:=Polynomial.mapRingHom (evalRingHom z)
 have D:Polynomial.map φ (dXBi Q)=dXBi (specialize Q z):=by
  apply Polynomial.ext;intro k
  rw[coeff_map,coeff_dXBi,coeff_dXBi,spec_coeff]
  exact (derivative_map _ (evalRingHom z)).symm
 have e:=congrArg (fun U:BiPoly (Polynomial K)=> Polynomial.map φ U) E
 simp only[flow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_zero,D,←derivative_map] at e
 unfold flow evalZContact
 rw[coeff_map,coeff_map]
 exact e
def rows (s a J q:ℕ) (n:ℕ→ℕ):=
 Σ k:Fin (J+1),Fin (5*a-free s a k) × Fin q × Fin (n k)
instance (s a J q:ℕ) (n:ℕ→ℕ):Fintype (rows s a J q n):=by unfold rows;infer_instance
def coeffAt (k:ℕ):BiPoly (Polynomial K) →ₗ[K] K[X][X] where
 toFun P:=P.coeff k
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=AddMonoidAlgebra.coeff_smul_apply _ _ _
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem mixed [Fintype K] (D s a J:ℕ) (A:K[X]) (L:ℕ→ K[X]) (m n:ℕ→ℕ)
  (nz:∀k≤ J,A^(k%2)*L k≠0)
  (room:∀k≤ J,(A^(k%2)*L k).natDegree+n k≤ Fintype.card K)
  (size:∀k≤ J,d+2*((A^(k%2)).natDegree+(m k+D*d))< g.S.card*d) (hd:5*a≤ D)
  (capacity:∀k≤ J,m k+D*d<(L k).natDegree+2*n k):
  ∃T:BiPoly (Polynomial K) →ₗ[K] (rows s a J q n→ K), ∀F G:ContactPoly (Polynomial K),
   F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0→s%2=0 →
   (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (evalZContact F z))) →
   ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
   Q.natDegree≤ J→(∀k≤ J,∀i,((Q.coeff k).coeff i).natDegree≤ q*D) →
   (∀k≤ J,(Q.coeff k).natDegree≤ m k) →
   (∀k≤ J,(∀i,k < i → ∀z∈g.S,g.r z^(5*a)∣(specialize Q z).coeff i) →
    ∀j<5*a,∀u< q,L k∣g.jet D j u (Q.coeff k)) →
   T Q=0 → ∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k:=by
 have plan:=fun k:Fin (J+1)=> g.column D s a k (m k) (n k) (A^(k.val%2)) (L k)
  (nz k (Nat.le_of_lt_succ k.isLt)) (room k (Nat.le_of_lt_succ k.isLt))
  (size k (Nat.le_of_lt_succ k.isLt)) hd (capacity k (Nat.le_of_lt_succ k.isLt))
 refine ⟨LinearMap.pi (fun i:rows s a J q n=>
  (LinearMap.proj i.2).comp ((plan i.1).choose.comp (coeffAt i.1))),?_⟩
 intro F G fdeg gdeg df dg even frame Q eq qd zm xm clip zero
 apply pole_down Q J qd
 intro k hk hi
 let i:Fin (J+1):=⟨k,Nat.lt_succ_of_le hk⟩
 have e:=(plan i).choose_spec (Q.coeff k) (zm k hk) (xm k hk)
 simp only[spec_coeff]
 refine e ?_ ?_ (clip k hk hi) ?_
 ·intro z hz
  obtain ⟨μ,⟨x⟩⟩:=frame z hz
  rw[←spec_coeff,eq,spec_res]
  apply (x.cone (evalZContact G z) s).initial
  intro m hm
  rw[←spec_res,←eq]
  exact hi m hm z hz
 ·intro z hz
  obtain ⟨μ,⟨x⟩⟩:=frame z hz
  rw[←spec_coeff]
  exact x.pay _ _ _ (by rw[eq];exact spec_flow F G s fdeg gdeg df dg even z)
   (fun l hl=>hi l hl z hz)
 ·ext v
  exact congrFun zero ⟨i,v⟩

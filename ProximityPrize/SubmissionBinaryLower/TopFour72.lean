import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51
set_option Elab.async false

set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {F:Type} [Field F]
private theorem loss72 {m n:ℕ} {d p:F[X]} (lo:¬ X^m∣d) (h:X^(m+n)∣d*p): X^n∣p:=by
 by_cases pn:p=0
 ·simp[pn]
 have dn:d≠0:=fun z=>lo (by simp[z])
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff dn] at lo
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff (mul_ne_zero dn pn),rootMultiplicity_mul (mul_ne_zero dn pn)] at h
 rw[←sub_zero (X:F[X]),←C_0,←le_rootMultiplicity_iff pn]
 omega

private theorem step72 (f:F[X][X]) (m n:ℕ) (a:F[X])
 (base:X^m∣a) (ha:X^(2*m+n)∣f.eval a) :
 ∃g:F[X][X],(∀b:F[X], (¬X^(2*m)∣b-a) → X^(2*m+n)∣f.eval b → X^n∣g.eval b) ∧
  (∀k:ℕ,k≤n → X^k∣g.eval 0 → X^(m+k)∣f.eval 0):=by
 obtain ⟨g,eq⟩:=X_sub_C_dvd_sub_C_eval (p:=f) (a:=a)
 have id (b:F[X]):f.eval b-f.eval a=(b-a)*g.eval b:=by
  simpa only[eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval b) eq
 refine ⟨g,fun b sep hb=>loss72 sep ((id b) ▸ dvd_sub hb ha),?_⟩
 intro k hk hg
 have dv:X^(m+k)∣f.eval 0-f.eval a:=by
  rw[id,pow_add]
  exact mul_dvd_mul (dvd_sub (dvd_zero _) base) hg
 exact (dvd_sub_left ((pow_dvd_pow _ (by omega:m+k≤2*m+n)).trans ha)).mp dv

private theorem four72 (f:F[X][X]) (m:ℕ) (a b c d:F[X])
 (ma:X^m∣a) (mb:X^m∣b) (mc:X^m∣c) (md:X^m∣d)
 (fa:X^(10*m)∣f.eval a) (fb:X^(10*m)∣f.eval b)
 (fc:X^(10*m)∣f.eval c) (fd:X^(10*m)∣f.eval d)
 (ab:¬X^(2*m)∣b-a) (ac:¬X^(2*m)∣c-a) (ad:¬X^(2*m)∣d-a)
 (bc:¬X^(2*m)∣c-b) (bd:¬X^(2*m)∣d-b) (cd:¬X^(2*m)∣d-c):
 X^(4*m)∣f.eval 0:=by
 rw[show 10*m=2*m+8*m by omega] at fa fb fc fd
 obtain ⟨g,gg,pg⟩:=step72 f m (8*m) a ma fa
 have gb:=gg b ab fb
 have gc:=gg c ac fc
 have gd:=gg d ad fd
 rw[show 8*m=2*m+6*m by omega] at gb gc gd
 obtain ⟨h,hh,ph⟩:=step72 g m (6*m) b mb gb
 have hc:=hh c bc gc
 have hd:=hh d bd gd
 rw[show 6*m=2*m+4*m by omega] at hc hd
 obtain ⟨j,jj,pj⟩:=step72 h m (4*m) c mc hc
 have jd:=jj d cd hd
 have j0:X^m∣j.eval 0:=by
  obtain ⟨k,e⟩:=X_sub_C_dvd_sub_C_eval (p:=j) (a:=d)
  have q:j.eval 0-j.eval d=(0-d)*k.eval 0:=by
   simpa only[eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval (0:F[X])) e
  refine (dvd_sub_left ((pow_dvd_pow _ (by omega:m≤4*m)).trans jd)).mp ?_
  rw[q]
  exact dvd_mul_of_dvd_left (dvd_sub (dvd_zero _) md) _
 rw[show 4*m=m+(m+(m+m)) by omega]
 exact pg _ (by omega) (ph _ (by omega) (pj _ (by omega) j0))

private def turn72 (B:F[X][X]) (e:ℕ) : F[X][X]:=
 ∑k∈Finset.range (e+1),C (B.coeff k)*X^(e-k)
private theorem turnZero72 (B:F[X][X]) (e:ℕ): (turn72 B e).eval 0=B.coeff e:=by
 rw[turn72,Finset.sum_range_succ,eval_add,eval_finsetSum,Finset.sum_eq_zero,zero_add,
  Nat.sub_self,pow_zero,mul_one,eval_C]
 intro k hk
 simp only[eval_mul,eval_C,eval_pow,eval_X,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hk)).ne',mul_zero]

private theorem normal72 {u v:F[X]} (B:F[X][X]) (m e:ℕ)
 (nu:u.eval 0≠0) (dv:X^m∣v) (h:X^(10*m)∣form B e u v):
 ∃y:F[X],X^m∣y ∧ X^(10*m)∣(turn72 B e).eval y ∧ X^(2*m)∣v-u*y:=by
 have cp:IsCoprime (X:F[X]) u:=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nu)
 obtain ⟨a,w,eq⟩:=cp.pow_left (m:=10*m)
 have d:X^(10*m)∣1-u*w:=⟨a,by linear_combination -eq⟩
 refine ⟨v*w,dvd_mul_of_dvd_left dv _,?_,?_⟩
 ·have dk (k:ℕ):X^(10*m)∣1-(u*w)^k:=by
   induction k with
   | zero=>simp
   | succ k ih=>
    rw[show 1-(u*w)^(k+1)=1-u*w+u*w*(1-(u*w)^k) by ring]
    exact dvd_add d (dvd_mul_of_dvd_right ih _)
  apply (dvd_sub_left (dvd_mul_of_dvd_left h (w^e))).mp
  rw[turn72,eval_finsetSum,form,Finset.sum_mul,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk=>?_
  have a:k≤e:=by simpa using Finset.mem_range.mp hk
  rw[eval_mul,eval_C,eval_pow,eval_X,
   show B.coeff k*(v*w)^(e-k)-B.coeff k*u^k*v^(e-k)*w^e=
    (B.coeff k*(v*w)^(e-k))*(1-(u*w)^k) by
     conv_lhs=>rhs;rhs;rw[←Nat.sub_add_cancel a,pow_add]
     rw[mul_pow,mul_pow];ring]
  exact dvd_mul_of_dvd_right (dk k) _
 ·rw[show v-u*(v*w)=v*(1-u*w) by ring]
  exact (pow_dvd_pow _ (by omega:2*m≤10*m)).trans (dvd_mul_of_dvd_right d _)

private theorem tall72 {m:ℕ} {u v s t a b:F[X]}
 (ia:X^(2*m)∣v-u*a) (ib:X^(2*m)∣t-s*b) (co:X^(2*m)∣b-a) : X^(2*m)∣u*t-v*s:=by
 rw[show u*t-v*s=u*(t-s*b)-s*(v-u*a)+(u*s)*(b-a) by ring]
 exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ib _) (dvd_mul_of_dvd_right ia _))
  (dvd_mul_of_dvd_right co _)
variable {I:Type} [Fintype I]
private theorem total72 (N:ℝ) (np:0<N) (ne:N=Fintype.card I) (k:I→I→ℝ) (m:ℝ)
 (h:∀a b c d:I,7*m≤k a b+k a c+k a d+k b c+k b d+k c d):
 7*N*N*m≤6*∑i,∑j,k i j:=by
 have g:=Finset.sum_le_sum (s:=Finset.univ) fun a _=>
  Finset.sum_le_sum (s:=Finset.univ) fun b _=>
  Finset.sum_le_sum (s:=Finset.univ) fun c _=>
  Finset.sum_le_sum (s:=Finset.univ) fun d _=>h a b c d
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
  ←ne,←Finset.mul_sum] at g
 apply le_of_mul_le_mul_left _ (mul_pos np np)
 linarith only[g]

/-- At a denominator of order m four distinct jets of depth 2m already
give four orders of vanishing of the top coefficient. In the opposite
case every quadruple contributes at least one additional pair charge. -/
theorem topFour72 (B:F[X][X]) (U V:I→F[X]) (M:I→ℕ) (m e:ℕ)
 (pos:0<Fintype.card I) (cap:∀i,2*m≤M i)
 (nu:∀i,(U i).eval 0≠0) (dv:∀i,X^m∣V i)
 (val:∀i,X^(10*m)∣form B e (U i) (V i))
 (kl:∀i j,(m:ℝ)≤kernel U V M i j):
 X^(4*m)∣B.coeff e ∨
 7*(Fintype.card I:ℝ)*Fintype.card I*m≤6*∑i,∑j,kernel U V M i j:=by
 classical
 choose y core hit eq using fun i=>normal72 B m e (nu i) (dv i) (val i)
 have sep (i j:I) (l:kernel U V M i j<2*(m:ℝ)):¬X^(2*m)∣y j-y i:=by
  intro same
  have h:=tall72 (eq i) (eq j) same
  have v:2*m≤min (M i) (M j):=le_min (cap i) (cap j)
  have t:2*(m:ℝ)≤kernel U V M i j:=by
   unfold kernel
   split
   ·exact_mod_cast v
   rename_i nz
   have r:2*m≤rootMultiplicity 0 (U i*V j-V i*U j):=by
    rw[le_rootMultiplicity_iff nz,C_0,sub_zero]
    exact h
   exact_mod_cast le_min v r
  exact (not_le.mpr l) t
 by_cases top:X^(4*m)∣B.coeff e
 ·exact Or.inl top
 right
 apply total72 _ (by exact_mod_cast pos) rfl
 intro a b c d
 by_contra! low
 apply top
 rw[←turnZero72]
 have ab:=kl a b
 have ac:=kl a c
 have ad:=kl a d
 have bc:=kl b c
 have bd:=kl b d
 have cd:=kl c d
 exact four72 _ _ _ _ _ _ (core a) (core b) (core c) (core d)
  (hit a) (hit b) (hit c) (hit d)
  (sep a b (by linarith)) (sep a c (by linarith)) (sep a d (by linarith))
  (sep b c (by linarith)) (sep b d (by linarith)) (sep c d (by linarith))
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

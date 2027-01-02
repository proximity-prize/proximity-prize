import ProximityPrize.SubmissionBinaryLower.Degree74
import ProximityPrize.SubmissionBinaryLower.NoSmall74
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.DE.H74
open Polynomial ukp u3V Fq A67
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]{l y:F[X]}
local notation "φ" => (iterateFrobenius F[X] 2 6)
local notation "ι" => (algebraMap F[X] (RatFunc F))
open uoI
private lemma wc(i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma we(i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma wf(i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=we i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma wd(p:F[X]):(∑i∈Finset.range 64,residue 64 i p)=p:=by
 ext k
 rw[finsetSum_coeff]
 simp only[coeff_residue]
 rw[Finset.sum_ite_eq]
 exact if_pos (Finset.mem_range.mpr (Nat.mod_lt _ oQ))
def assemble(n:ℕ)(a:ℕ->F[X]):F[X][X]:=∑j∈Finset.range (n+1),monomial j (a j)
lemma b0g(n:ℕ)(a:ℕ->F[X])(j:ℕ):
 (assemble n a).coeff j=if j<=n then a j else 0:=by
 unfold assemble
 rw[finsetSum_coeff]
 simp only[coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]
lemma erR{n m:ℕ}{a:ℕ->F[X]}(h:∀j,j<=n->(a j).natDegree<=m):
 (assemble n a).natDegree<=n/\agy 0 (assemble n a)<=m:=by
 constructor
 ·rw[natDegree_le_iff_coeff_eq_zero]
  intro j d;rw[b0g,if_neg oT]
 rw[urH]
 intro j i b
 rw[b0g] at b;split at b
 ·rename_i c;simpa using (le_natDegree_of_ne_zero b).trans (h j c)
 simp at b
def Slice(i:ℕ)(A P:F[X][X]):Prop:=
 ∀j:ℕ,residue 64 i (A.coeff j)=Polynomial.X^i*(P.coeff j)^64
lemma gbE{n m:ℕ}{A:F[X][X]}(i:ℕ)
 (e:A.natDegree<=n)(c:agy 0 A<=m):
 ∃P:F[X][X],P.natDegree<=n/\agy 0 P<=m/64/\Slice i A P:=by
 choose a ha hd using (fun j=>wf i (A.coeff j))
 have b (j:ℕ)(_:j<=n):(a j).natDegree<=m/64:=by
  have h:=(hd j).trans (bAS c j);omega
 obtain⟨d,w⟩:=erR b
 refine⟨_,d,w,?_⟩
 intro j;rw[b0g];split
 ·exact ha j
 rename_i u
 rw[coeff_eq_zero_of_natDegree_lt oT,zero_pow oQ,mul_zero]
 ext;simp[coeff_residue]
lemma jbF{ι':Type*}(i:ℕ)(s:Finset ι')(f:ι'->F[X]):
 residue 64 i (∑j∈s,f j)=∑j∈s,residue 64 i (f j):=by
 ext k
 rw[coeff_residue,finsetSum_coeff,finsetSum_coeff]
 split<;>rename_i h<;>simp[coeff_residue,h]
lemma iFO{n m:ℕ}{A:F[X][X]}{l:F[X]}(d:A.natDegree<=n)(g:agy 0 A<=m)
 (e:A.eval l≠0):
 ∃i:ℕ,∃P:F[X][X],P.natDegree<=n/\agy 0 P<=m/64/\Slice i A P/\eval₂ φ l P≠0:=by
 by_contra! c
 have b (i:ℕ):∃P:F[X][X],P.natDegree<=n/\Slice i A P/\eval₂ φ l P=0:=by
  obtain⟨P,hp,wp,sp⟩:=gbE i d g
  exact⟨P,hp,sp,c i P hp wp sp⟩
 choose P hp hsp hz using b
 have a:A=∑i∈Finset.range 64,C (Polynomial.X^i)*(P i).map φ:=by
  apply Polynomial.ext;intro j
  rw[finsetSum_coeff]
  have f (i:ℕ):residue 64 i (A.coeff j)=Polynomial.X^i*((P i).coeff j)^64:=hsp i j
  simp only[coeff_C_mul,coeff_map,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-f,wd]
 apply e
 rw[a,eval_finsetSum]
 apply Finset.sum_eq_zero
 intro i _
 rw[eval_mul,eval_map,hz,mul_zero]
def buA(A:F[X][X])(n:ℕ)(p e:F[X]):F[X]:=
 ∑j∈Finset.range (n+1),A.coeff j*p^j*e^(n-j)
lemma cuC{A:F[X][X]}{n:ℕ}{p e:F[X]}(f:A.natDegree<=n)(b:e≠0):
 ι (buA A n p e)=eval₂ ι (ι p/ι e) A*ι e^n:=by
 have a:ι e≠0:=fun z=>b ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 unfold buA
 rw[map_sum,eval₂_eq_sum_range' ι (show A.natDegree<n+1 by omega),Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j c
 have d:j<=n:=by simpa using Finset.mem_range.mp c
 rw[map_mul,map_mul,map_pow,map_pow,div_pow,div_eq_mul_inv,pow_sub₀ _ a d];ring
lemma hFk{A P:F[X][X]}{i:ℕ}(s:Slice i A P)(n:ℕ)(p e:F[X]):
 residue 64 i (buA A n (p^64) (e^64))=Polynomial.X^i*(buA P n p e)^64:=by
 unfold buA
 rw[jbF,show (64:ℕ)=2^6 by decide,sum_pow_char_pow,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[show (2:ℕ)^6=64 by decide,pow_right_comm p 64,pow_right_comm e 64,wc,wc,s,mul_pow,mul_pow]
 ring
lemma itg{A B P Q:F[X][X]}{n i:ℕ}{p e h:F[X]}(a:e≠0)
 (f:A.natDegree<=n)(db:B.natDegree<=n)(g:P.natDegree<=n)(j:Q.natDegree<=n)
 (sp:Slice i A P)(m:Slice i B Q)
 (l:eval₂ ι (ι (p^64)/ι (e^64)) A*ι (h^64)=eval₂ ι (ι (p^64)/ι (e^64)) B):
 eval₂ ι (ι p/ι e) P*ι h=eval₂ ι (ι p/ι e) Q:=by
 have k:buA A n (p^64) (e^64)*h^64=buA B n (p^64) (e^64):=by
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw[map_mul,cuC f (pow_ne_zero _ a),cuC db (pow_ne_zero _ a),mul_right_comm,l]
 have d:=congrArg (residue 64 i) k
 rw[wc,hFk sp,hFk m,mul_assoc,<-mul_pow] at d
 have b:buA P n p e*h=buA Q n p e:=by
  apply sub_eq_zero.mp;apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[sub_pow_char_pow,show (2:ℕ)^6=64 by decide,sub_eq_zero]
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
 have c:ι e≠0:=fun z=>a ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 apply mul_right_cancel₀ (pow_ne_zero n c)
 rw[mul_right_comm,<-cuC g a,<-cuC j a,<-map_mul,b]
lemma c1s{A B:F[X][X]}{m n:ℕ}(c:agy 0 A<=m)(d:agy 0 B<=n):
 agy 0 (A*B)<=m+n:=by
 by_cases a:A=0
 ·simp[a,agy]
 by_cases b:B=0
 ·simp[b,agy]
 rw[cMz 0 a b];exact Nat.add_le_add c d
lemma hWR{A:F[X][X]}{m:ℕ}(b:agy 0 A<=m/64):
 agy 0 (A.map φ)<=m:=by
 rw[urH];intro j i a
 rw[coeff_map,iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at a
 have u:=le_natDegree_of_ne_zero a;rw[natDegree_pow] at u
 have:=bAS b j;omega
lemma f2B(A:F[X][X])(p e:F[X]):
 eval₂ ι (ι (p^64)/ι (e^64)) (A.map φ)=(eval₂ ι (ι p/ι e) A)^64:=by
 rw[eval₂_eq_sum_range' ι (show (A.map φ).natDegree<A.natDegree+1 by have:=(natDegree_map_le (p:=A) (f:=φ));omega),
    eval₂_eq_sum_range,show (64:ℕ)=2^6 by decide,sum_pow_char_pow]
 apply Finset.sum_congr rfl
 intro j _
 rw[coeff_map,iterateFrobenius_def,map_pow,map_pow,map_pow,<-div_pow,mul_pow,pow_right_comm]
lemma l9I{A B P Q:F[X][X]}{p e h:F[X]}{m:ℕ}
 (j:e≠0)(c:IsCoprime e p)(a:2*m<64*max p.natDegree e.natDegree)
 (o:agy 0 A<=m)(q:agy 0 B<=m)
 (r:agy 0 P<=m/64)(s:agy 0 Q<=m/64)
 (k:eval₂ ι (ι (p^64)/ι (e^64)) A*ι (h^64)=eval₂ ι (ι (p^64)/ι (e^64)) B)
 (b:eval₂ ι (ι p/ι e) P*ι h=eval₂ ι (ι p/ι e) Q):
 A.eval l*eval₂ φ l Q=B.eval l*eval₂ φ l P:=by
 have f:A*Q.map φ-B*P.map φ=0:=by
  by_contra n
  have d:=m1C (c1s o (hWR s)) (c1s q (hWR r))
  have g:IsCoprime (e^64) (p^64):=c.pow
  apply akD (pow_ne_zero _ j) g (d.trans_lt (by rw[natDegree_pow,natDegree_pow];omega)) n
  rw[eval₂_sub,eval₂_mul,eval₂_mul,f2B,f2B,<-b,mul_pow,<-k,map_pow ι h]
  ring
 have u:=congrArg (eval l) (sub_eq_zero.mp f)
 rwa[eval_mul,eval_mul,eval_map,eval_map] at u
set_option maxHeartbeats 500000
lemma jW7{d:ℕ}{ι':Type*}(s:Finset ι')(b:ι'->F[X][X])
 (c:∀j∈s,agy 0 (b j)<=d):agy 0 (∑j∈s,b j)<=d:=by
 rw[urH]
 intro j i a
 rw[finsetSum_coeff,finsetSum_coeff] at a
 obtain⟨v,hv,w⟩:=Finset.exists_ne_zero_of_sum_ne_zero a
 exact(urH 0 d (b v)).mp (c v hv) j i w
lemma f4n{A:F[X][X]}{n k:ℕ}(b:l.natDegree=32)
 (g:A.natDegree<=n)(c:agy 0 A<=k):
 agy 0 (taylor l A)<=k+32*n:=by
 have e:agy 0 (Polynomial.X+C l)<=32:=
  hWO (by unfold agy;simp) (by rw[ehK,b])
 have f (j:ℕ):agy 0 ((Polynomial.X+C l)^j)<=32*j:=by
  induction j with
  | zero=>rw[pow_zero,<-map_one (C:F[X] →+* F[X][X]),ehK,natDegree_one]
  | succ j ih=>rw[pow_succ];exact(c1s ih e).trans oT
 have a:A=∑j∈Finset.range (n+1),C (A.coeff j)*Polynomial.X^j:=by
  exact A.as_sum_range_C_mul_X_pow' oT
 rw[a,map_sum]
 simp only[taylor_mul,taylor_C,taylor_X_pow]
 refine jW7 _ _ ?_
 intro j d
 have h:=Finset.mem_range.mp d
 exact(c1s (show agy 0 (C (A.coeff j))<=k by rw[ehK];exact bAS c j)
  (f j)).trans oT
def Step(η:BF64 →+* F)(p e:F[X])(n:ℕ):Prop:=
 ∀ {A B:F[X][X]},A.natDegree<=n->B.natDegree<=n->eval₂ ι (ι p/ι e) A≠0->
 eval₂ φ (linear η ueg) A≠0->
 eval₂ ι (ι p/ι e) A*ι (linear η aph)=eval₂ ι (ι p/ι e) B->
 p*eval₂ φ (linear η ueg) A=e*(linear η akR*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)->False
lemma iIe(η:BF64 →+* F){A B:F[X][X]}{n m:ℕ}{e p:F[X]}
 (c:Step η p e n)(d:e≠0)(h:IsCoprime e p)
 (a:2*m<64*max p.natDegree e.natDegree)
 (j:A.natDegree<=n)(db:B.natDegree<=n)(o:agy 0 A<=m)(q:agy 0 B<=m)
 (g:A.eval (linear η ueg)≠0)
 (k:eval₂ ι (ι (p^64)/ι (e^64)) A*ι ((linear η aph)^64)=eval₂ ι (ι (p^64)/ι (e^64)) B)
 (f:p*A.eval (linear η ueg)=e*(linear η akR*A.eval (linear η ueg)+B.eval (linear η ueg))):False:=by
 obtain⟨i,P,dp,wp,sp,pl⟩:=iFO j o g
 obtain⟨Q,dq,wq,sq⟩:=gbE i db q
 have b:=itg d j db dp dq sp sq k
 have s:P≠0:=by intro z;rw[z,eval₂_zero] at pl;exact pl rfl
 have r:=l9I (l:=linear η ueg) d h a o q wp wq k b
 apply c dp dq (akD d h (wp.trans_lt oT) s) pl b
 apply mul_left_cancel₀ g
 linear_combination (eval₂ φ (linear η ueg) P)*f-e*r
lemma mMv(η:BF64 →+* F){A B:F[X][X]}{n k:ℕ}{e p:F[X]}
 (b:Step η p e n)(g:e≠0)(o:IsCoprime e p)
 (a:2*(k+32*(n+1))<64*max p.natDegree e.natDegree)
 (f:A.natDegree<=n)(db:B.natDegree<=n)(u:agy 0 A<=k)(v:agy 0 B<=k)
 (x:A.coeff 0≠0)
 (h:ι (linear η ujv)*eval₂ ι (ι (linear η ueg*e^64+p^64)/ι (e^64)) A+
    eval₂ ι (ι (linear η ueg*e^64+p^64)/ι (e^64)) B=0)
 (c:p*A.coeff 0=e*B.coeff 0):False:=by
 let l:=linear η ueg
 let y:=linear η akR
 let P:=taylor l A
 let Q:=taylor l B+C y*P
 have d:P.eval l=A.coeff 0:=by
  unfold P;rw[taylor_eval,CharTwo.add_self_eq_zero,<-coeff_zero_eq_eval_zero]
 have m:(taylor l B).eval l=B.coeff 0:=by rw[taylor_eval,CharTwo.add_self_eq_zero,<-coeff_zero_eq_eval_zero]
 have q:P.natDegree<=n:=by unfold P;rw[natDegree_taylor];exact f
 have r:Q.natDegree<=n:=by
  apply(natDegree_add_le _ _).trans
  exact max_le (by rw[natDegree_taylor];exact db) (natDegree_mul_le.trans (by rw[natDegree_C];omega))
 have dl:l.natDegree=32:=(unt η).dl
 have dy:y.natDegree=32:=(unt η).dy
 have j:=f4n dl f u
 have w:agy 0 Q<=k+32*(n+1):=hWO ((f4n dl db v).trans oT)
    ((c1s (show agy 0 (C y)<=32 by rw[ehK,dy]) j).trans oT)
 apply iIe η b g o a q r (j.trans oT) w (by change P.eval l≠0;rwa[d])
 ·have s:ι (l*e^64+p^64)/ι (e^64)=ι (p^64)/ι (e^64)+ι l:=by
   have t:ι (e^64)≠0:=fun z=>pow_ne_zero 64 g ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
   rw[map_add,map_mul,add_div,mul_div_cancel_right₀ _ t,add_comm]
  unfold Q P
  simp only[taylor_apply,eval₂_comp,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,<-s]
  rw[bdT,map_add] at h
  apply eq_of_sub_eq_zero
  rw[CharTwo.sub_eq_add]
  unfold l y
  linear_combination h
 change p*P.eval l=e*(y*P.eval l+Q.eval l)
 unfold Q
 rw[eval_add,eval_mul,eval_C,d,m,add_comm _ (y*A.coeff 0),<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 exact c
set_option maxHeartbeats 900000
def bEI(n:ℕ)(w:ℕ->Bool->F[X])(h u v:F[X]):F[X]:=
 ∑j∈Finset.range (n+1),(w j true+h*w j false)*u^j*v^(n-j)
lemma jbC(n:ℕ)(w:ℕ->Bool->F[X])(h u v:F[X]):
 bEI n w h u v=h*buA (assemble n (fun j=>w j false)) n u v+buA (assemble n (fun j=>w j true)) n u v:=by
 unfold bEI buA
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j a
 have b:=Finset.mem_range.mp a
 rw[b0g,b0g,if_pos oT,if_pos oT]
 ring
lemma mjO(η:BF64 →+* F){w:ℕ->Bool->F[X]}{n m k:ℕ}{e p:F[X]}
 (b:Step η p e n)(c:e≠0)(r:IsCoprime e p)
 (a:2*(k+32*(n+1))<64*max p.natDegree e.natDegree)
 (o:m<=n)(h:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (q:w 0 false≠0)
 (l:bEI m w (linear η ujv) (linear η ueg*e^64+p^64) (e^64)=0)
 (g:p*w 0 false=e*w 0 true):False:=by
 obtain⟨da,wa⟩:=erR (fun j f=>h j f false)
 obtain⟨db,wb⟩:=erR (fun j f=>h j f true)
 apply mMv η b c r a (da.trans o) (db.trans o) wa wb
 ·rw[b0g,if_pos (Nat.zero_le _)];exact q
 ·rw[jbC] at l
  have d:ι (e^64)≠0:=fun z=>pow_ne_zero 64 c ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
  apply mul_right_cancel₀ (pow_ne_zero m d)
  rw[zero_mul,add_mul,mul_assoc,<-cuC da (pow_ne_zero _ c),<-cuC db (pow_ne_zero _ c),<-map_mul,<-map_add,l,map_zero]
 rw[b0g,b0g,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _)]
 exact g
set_option maxHeartbeats 1800000
end
end DE.H74
namespace DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{p:K[X]}
open Fq H74
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
local notation "ψ" => (Polynomial.mapRingHom jK)
local notation "μ" => (RingHom.comp jK ηK)
private lemma wh(f:Frame S 64 32768 hiK loK p)
 {n k m:ℕ}(b:Step μ (ψ p) (ψ S.e) n)
 (d:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (x:m<=n)(w:ℕ->Bool->K[X])(s:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (o:w 0 false≠0)
 (h:bEI m w hiK S.U (S.e^S.ℓ)=0)
 (g:p*w 0 false=S.e*w 0 true):False:=by
 have l {a:K[X]}(n:a≠0):ψ a≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n
 have c (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map jK
 have v (hs:List BF64):ψ (linear ηK hs)=linear μ hs:=by
  unfold linear
  rw[bsz]
  have q:(ψ).comp (C.comp ηK)=C.comp μ:=by ext t;simp
  rw[q];simp
 have r:IsCoprime S.e p:=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp a
 apply mjO μ (w:=fun j i=>ψ (w j i)) b (l f.en) (r.map ψ)
  (by rwa[c,c]) x (fun j u i=>by rw[c];exact s j u i) (l o)
 ·rw[f.eu,f.len] at h
  simpa only[bEI,map_sum,map_add,map_mul,map_pow,map_zero,v] using congrArg ψ h
 simpa only[map_mul] using congrArg ψ g
private lemma wg(f:Frame S 64 32768 hiK loK p)
 {n k c B:ℕ}(u:Step μ (ψ p) (ψ S.e) n)
 (l:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (D:max S.e.natDegree p.natDegree<=c)
 (g:c+k<=B)(V:¬Witness S B)
 (m:ℕ)(Q:m<=n)(w:ℕ->Bool->K[X])(C:∀j,j<=m->∀i,(w j i).natDegree<=k)
 (h:bEI m w hiK S.U (S.e^S.ℓ)=0):∀j,j<=m->∀i,w j i=0:=by
 induction m using Nat.strong_induction_on generalizing w with
 | ind m ih=>
  let v:=S.e^S.ℓ
  let A:ℕ->Bool->K[X]:=fun j i=>w (j+1) i
  let d:=∑j∈Finset.range m,(A j true+hiK*A j false)*S.U^j*v^(m-1-j)
  have split:(w 0 true+hiK*w 0 false)*v^m+S.U*d=0:=by
   unfold bEI at h
   rw[Finset.sum_range_succ'] at h
   simp only[pow_zero,mul_one,tsub_zero] at h
   rw[<-h,add_comm]
   apply congrArg (·+_)
   unfold d
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j I
   unfold A v
   rw[pow_succ,show m-1-j=m-(j+1) by omega]
   ring
  have s:S.U∣w 0 true+hiK*w 0 false:=by
   apply(f.redU.pow_right (n:=m)).dvd_of_dvd_mul_right
   refine⟨-d,?_⟩
   change _*v^m=_
   linear_combination split
  have o:p*w 0 false=S.e*w 0 true:=by
   let a:=w 0 true
   let b:=w 0 false
   have G:=C 0 (Nat.zero_le _) true
   have H:=C 0 (Nat.zero_le _) false
   change a.natDegree<=k at G
   change b.natDegree<=k at H
   change S.U∣a+hiK*b at s
   have h:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
   have q:S.e*a-p*b=0:=by
    by_contra T
    apply V
    apply f.witness
    refine⟨1,by decide,_,T,?_,?_⟩
    ·rw[Nat.mul_one]
     exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
       (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans D) G).trans g))
       (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans D) H).trans g))))
    intro R _ _ σ x y nil O P _
    rw[pow_one] at nil
    rw[nil,add_zero,h]
    obtain⟨z,hz⟩:=s
    rw[hz]
    change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
    rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,O,P,zero_mul,zero_mul,mul_zero,sub_zero]
   exact(sub_eq_zero.mp q).symm
  have z:w 0 false=0:=by
   by_contra N
   exact wh f u l Q w C N h o
  have M:w 0 true=0:=by
   rw[z,mul_zero] at o;exact(mul_eq_zero.mp o.symm).resolve_left f.en
  have t:d=0:=by
   rw[z,M,mul_zero,zero_add,zero_mul,zero_add] at split
   exact(mul_eq_zero.mp split).resolve_left f.un
  intro j I i
  cases j with
  | zero=>cases i;exact z;exact M
  | succ j=>
   have r:bEI (m-1) A hiK S.U (S.e^S.ℓ)=0:=by
    unfold bEI;rw[show m-1+1=m by omega];exact t
   exact ih (m-1) oT oT A (fun j I i=>C (j+1) oT i) r j oT i
lemma Frame.drZ(f:Frame S 64 32768 hiK loK p)
 (k n c r B:ℕ)(m:Step μ (ψ p) (ψ S.e) n)
 (l:2*(k+32*(n+1))<64*max p.natDegree S.e.natDegree)
 (o:max S.e.natDegree p.natDegree<=c)
 (b:c+k<=B)(D:0<r)(wa:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=Kt ηK ujv 15 oQ (by decide+kernel)
 by_contra G
 have Q:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans o),?_⟩
  intro R _ _ σ x y nil s hU he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have T:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ o
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil s hU he
  rw[f.ej,eval₂_add,eval₂_mul] at s
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination s
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have P:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact Q;exact T
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have N:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact hd.le
  have O:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add N (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (v^(n-z.1.val)).natDegree=(n-z.1.val)*v.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add O ((Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ P)).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have A (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have F (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have M:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[F] at M
  let a (j:ℕ)(i:Bool):=if h:j<n+1 then w ⟨j,h⟩ i else 0
  have J (j:Fin (n+1))(i:Bool):a j.val i=w j i:=dif_pos j.isLt
  have V:bEI n a hiK S.U v=0:=by
   unfold bEI
   rw[<-Fin.sum_univ_eq_sum_range]
   simpa only[J] using M
  have z:=wg f m l o b G n le_rfl a
   (by intro j hj i;unfold a;rw[dif_pos oT];exact arF _) V
  apply ne
  funext ⟨j,i,t⟩
  have q:=z j.val oT i
  rw[J] at q
  exact row_zero _ q t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top A (by rwa[f.len]) nc
 exact G (f.witness ⟨r,D,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
open H74
local notation "ψ" => (Polynomial.mapRingHom (algebraMap K L))
local notation "μ" => (RingHom.comp (algebraMap K L) emb)
def up8(n y:ℕ):ℕ:=(32768+(2*n+1)*(y/64)+n*y)/(2*n+1)
def a1G(y:ℕ):ℕ:=
 if y<4700 then y else if y<5200 then up8 7 y else if y<6500 then up8 6 y else
 if y<8300 then up8 5 y else if y<10900 then up8 4 y else up8 3 y
def cNO(y:ℕ):ℕ:=
 if y<4500 then (32768+15*(y/64)+7*y)/15 else (32768+19*(y/64)+33*y)/64
lemma hYE(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(I:J≠0)(en:e≠0)
  (H:A.tA B=J^(2^4))(D:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (g:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ)\/Sw (A.tA B) U g<=(cNO U.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e I en H D num g ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U g<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases hi:17248<=S.U.natDegree
 ·left;omega
 right
 let c:=S.U.natDegree/64
 have G:c=max a.natDegree S.e.natDegree:=by unfold c;omega
 have h:max S.e.natDegree a.natDegree<=c:=by omega
 have x:IsCoprime S.e a:=by
  have d:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at d
  exact(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp d
 have o (n:ℕ)(rg:Range c n):Step μ (ψ a) (ψ S.e) n:=by
  have j (a:K[X]):(ψ a).natDegree=a.natDegree:=natDegree_map _
  have N:Range (max (ψ a).natDegree (ψ S.e).natDegree) n:=by rwa[j,j,<-G]
  intro P Q y z w v r k
  exact cancelled μ (A74.hWd μ) N y z ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr f.en) (x.map ψ) w v r k
 rw[<-dy]
 apply bound
 unfold cNO
 split
 ·by_cases a4M:S.U.natDegree<4100
  ·exact f.witness (f.direct _ (by omega))
  change Witness S ((32768+15*c+7*S.U.natDegree)/15)
  apply f.drZ (15*c) 7 c 15 _ (o 7 (by unfold Range c;omega)) _ h _ oQ oQ
  all_goals unfold c
  all_goals omega
 have j:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 have b {M:ℕ}(init:Witness S M)(room:M+2*c<S.U.natDegree):
    Witness S ((32768+19*c+33*S.U.natDegree)/64):=by
  let B:=(32768+2*c+47*S.U.natDegree)/64
  have u:=f.ujm sep j init c (2*c) 47 64 B h room
    (by unfold B c;omega) oQ oQ (by unfold B;omega) oT
  let m:=(32768+8*c+35*S.U.natDegree)/64
  have l:=f.ujm sep j u c (8*c) 35 64 m h
   (by unfold B c;omega) (by unfold m c;omega) oQ oQ (by unfold m;omega) oT
  exact f.ujm sep j l c (19*c) 33 64 _ h
   (by unfold m c;omega) (by unfold c;omega) oQ oQ oT oT
 by_cases h7:S.U.natDegree<5200
 ·apply b (M:=(32768+15*c+7*S.U.natDegree)/15) _ (by unfold c;omega)
  apply f.drZ (15*c) 7 c 15 _ (o 7 (by unfold Range c;omega)) _ h _ oQ oQ
  all_goals unfold c
  all_goals omega
 by_cases F:S.U.natDegree<6500
 ·apply b (M:=(32768+13*c+6*S.U.natDegree)/13) _ (by unfold c;omega)
  apply f.drZ (13*c) 6 c 13 _ (o 6 (by unfold Range c;omega)) _ h _ oQ oQ
  all_goals unfold c
  all_goals omega
 by_cases i:S.U.natDegree<8300
 ·apply b (M:=(32768+11*c+5*S.U.natDegree)/11) _ (by unfold c;omega)
  apply f.drZ (11*c) 5 c 11 _ (o 5 (by unfold Range c;omega)) _ h _ oQ oQ
  all_goals unfold c
  all_goals omega
 by_cases W:S.U.natDegree<10900
 ·apply b (M:=(32768+9*c+4*S.U.natDegree)/9) _ (by unfold c;omega)
  apply f.drZ (9*c) 4 c 9 _ (o 4 (by unfold Range c;omega)) _ h _ oQ oQ
  all_goals unfold c
  all_goals omega
 by_cases V:S.U.natDegree<15232
 ·apply b (M:=(32768+7*c+3*S.U.natDegree)/7) _ (by unfold c;omega)
  apply f.hH9 oT oT (7*c) 3 c 7 _ (by unfold c;omega) rfl (by unfold c;omega) h _ oQ oQ
  all_goals unfold c
  all_goals omega
 by_cases O:S.U.natDegree<15776
 ·apply b (M:=(32768+5*c+2*S.U.natDegree)/5) _ (by unfold c;omega)
  apply f.u0e j c (5*c) 2 5 _ h _ _ oQ oQ
  all_goals unfold c
  all_goals omega
 apply b (M:=(32768+5*c+2*S.U.natDegree)/5) _ (by unfold c;omega)
 apply f.drT oT oT (5*c) 2 c 5 _ (by unfold c;omega) rfl (by unfold c;omega) h
   _ oQ oQ
 all_goals unfold c
 all_goals omega
lemma cqp(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(k:J≠0)(d:e≠0)
  (f:A.tA B=J^(2^j))(c:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (a:Finset L)(h:((2^j:ℕ):ℤ)=16):
  let U:=Kr (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<=4500 \/
   512*Sw (A.tA B) U a<=262144+281*(U.natDegree:ℤ):=by
 intro U
 have x:(2:ℕ)^j=2^4:=by exact_mod_cast h
 have l:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
 subst j
 rcases hYE A B J e k d f c num a with g|b
 ·exact .inl g
 right
 unfold U
 unfold cNO at b
 split at b<;>omega
lemma dHr(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(k:J≠0)(d:e≠0)
  (f:A.tA B=J^(2^j))(c:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (a:Finset L)(h:((2^j:ℕ):ℤ)=16):
  let U:=Kr (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ)\/(U.natDegree:ℤ)<4500 \/
   4096*Sw (A.tA B) U a<=2097152+2131*(U.natDegree:ℤ):=by
 intro U
 have x:(2:ℕ)^j=2^4:=by exact_mod_cast h
 have l:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
 subst j
 rcases hYE A B J e k d f c num a with g|b
 ·exact .inl g
 right
 unfold U
 unfold cNO at b
 split at b<;>omega

lemma pair81(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(k:J≠0)(d:e≠0)
  (f:A.tA B=J^(2^j))(c:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (a:Finset L)(h:((2^j:ℕ):ℤ)=16):
  let U:=Kr (C A.eta) B.num B.den
  17248<=(U.natDegree:ℤ)\/
   960*Sw (A.tA B) U a<=2097152+463*(U.natDegree:ℤ):=by
 intro U
 have x:(2:ℕ)^j=2^4:=by exact_mod_cast h
 have l:=Nat.pow_right_injective (by decide:2>(1:ℕ)) x
 subst j
 rcases hYE A B J e k d f c num a with g|b
 ·exact .inl g
 unfold U
 unfold cNO at b
 split at b<;>omega

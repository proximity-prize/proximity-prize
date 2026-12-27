import ProximityPrize.SubmissionBinaryLower.P64GSGeneric
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.Affine60
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L]
section
def Order (Q:L[X][X]) (p:L[X]) (h m:ℕ):Prop:=
 ∀ j:ℕ,(X:L[X])^(m-h*j)∣(taylor p Q).coeff j
def Rows (Q:L[X][X]) (p:L[X]) (h m s:ℕ):Prop:=
 ∀ j b:ℕ,b+j<s → ((taylor p Q).coeff j*X^(h*j)).coeff (m+b)=0
variable {Q:L[X][X]} {p r:L[X]} {h m s:ℕ}
theorem Order.change (o:Order Q p h m) (c:(X:L[X])^h∣r-p):Order Q r h m:=by
 intro j
 conv_rhs =>
  rw[←sub_add_cancel r p,←taylor_taylor,taylor_coeff,hasseDeriv_apply,Polynomial.sum_def,eval_finsetSum]
 apply Finset.dvd_sum
 intro k _
 rw[eval_monomial]
 have d: (X:L[X])^(h*(k-j))∣(r-p)^(k-j):=by rw[pow_mul];exact pow_dvd_pow_of_dvd c _
 have a:m-h*j≤m-h*k+h*(k-j):=by
  have h0:=Nat.mul_le_mul_left h (show k≤j+(k-j) by omega)
  rw[Nat.mul_add] at h0
  omega
 refine (pow_dvd_pow (X:L[X]) a).trans ?_
 rw[pow_add]
 exact mul_dvd_mul (dvd_mul_of_dvd_right (o k) _) d
theorem Order.raise (o:Order Q p h m) (a:Rows Q p h m s):Order Q p (h+1) (m+s):=by
 intro j
 rw[X_pow_dvd_iff]
 intro u hu
 rw[add_mul,one_mul] at hu
 by_cases e:u+h*j<m
 ·exact X_pow_dvd_iff.mp (o j) u (by omega)
 have z:=a j (u+h*j-m) (by omega)
 rw[show m+(u+h*j-m)=u+h*j by omega,coeff_mul_X_pow] at z
 exact z
theorem Order.eval (o:Order Q p h m):(X:L[X])^m∣Q.eval p:=by
 simpa only [taylor_coeff_zero,mul_zero,Nat.sub_zero] using o 0
theorem Order.step (o:Order Q p h m) (a:Rows Q r h m s)
 (c:(X:L[X])^(h+1)∣p-r):Order Q p (h+1) (m+s):=by
 have j:(X:L[X])^h∣r-p:=by
  rw[←neg_sub p r]
  exact dvd_neg.mpr ((pow_dvd_pow _ (Nat.le_succ h)).trans c)
 exact ((o.change j).raise a).change c
end
section
theorem path {I:Type} (w rank:I→ℕ) (r:I→ L[X]) (P:L[X]) (Q:L[X][X])
 (S:Finset I) (uniq:Set.InjOn rank S)
 (steps:∀ k∈S,let A:=S.filter fun i=>rank i<rank k;    Rows Q (r k) A.card (∑ i∈A,w i) (w k)∧(X:L[X])^(A.card+1)∣P-r k):
 Order Q P S.card (∑k∈S,w k):=by
 classical
 induction S using Finset.strongInductionOn
 ·rename_i S ih
  rcases S.eq_empty_or_nonempty with e|ne
  ·subst S
   intro j
   simp
  obtain ⟨k,hk,top⟩:=Finset.exists_max_image S rank ne
  have le (i:I) (hi:i∈S.erase k):rank i<rank k:=by
   obtain ⟨a,b⟩:=Finset.mem_erase.mp hi
   exact lt_of_le_of_ne (top i b) (fun e=>a (uniq b hk e))
  have eq:S.filter (fun i=>rank i<rank k)=S.erase k:=by
   ext i
   exact ⟨fun h=>by
    obtain ⟨a,b⟩:=Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨by rintro rfl;omega,a⟩,
    fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp h).2,le i h⟩⟩
  have u:=ih (S.erase k) (Finset.erase_ssubset hk)
    (uniq.mono (Finset.erase_subset k S)) (fun i hi=>by
     have eqi:(S.erase k).filter (fun j=>rank j<rank i)=S.filter (fun j=>rank j<rank i):=by
      ext j
      simp only[Finset.mem_filter,Finset.mem_erase]
      have:=le i hi
      constructor
      ·exact fun t=>⟨t.1.2,t.2⟩
      exact fun t=>⟨⟨by rintro rfl;omega,t.1⟩,t.2⟩
     dsimp only
     rw[eqi]
     exact steps i (Finset.mem_erase.mp hi).2)
  have h:=steps k hk
  dsimp only at h
  rw[eq] at h
  have z:=u.step h.1 h.2
  rw[Finset.sum_erase_add _ _ hk,Finset.card_erase_add_one hk] at z
  exact z
end
section
structure Box where
 w:ℕ
 W:ℕ
 d:ℕ
 T:ℕ
 h:d≤T
abbrev Col (b:Box):=Σ j:Fin (b.d+1),Fin (b.W+1-b.w*j.val) × Fin (b.T+1-j.val)
variable {b:Box}
namespace Col
def j (v:Col b):ℕ:=v.1.val
def i (v:Col b):ℕ:=v.2.1.val
def l (v:Col b):ℕ:=v.2.2.val
theorem jb (v:Col b):v.j≤b.d:=Nat.le_of_lt_succ v.1.isLt
theorem ib (v:Col b):v.i+b.w*v.j≤b.W:=by
 have h:=v.2.1.isLt
 unfold i j
 omega
theorem lb (v:Col b):v.l+v.j≤b.T:=by
 have h:=v.2.2.isLt
 unfold l j
 omega
def coord (v:Col b) (x:Option L):L[X]:=
 match x with
 |some a=>(X+C a)^v.i
 |none=>X^(b.W-(v.i+b.w*v.j))
end Col
def fiber (c:Col b→ L) (x:Option L) (z:L):L[X][X]:=
 ∑v,monomial v.j (C (c v*z^v.l)*v.coord x)
structure Center (L:Type) [Field L] where
 x:Option L
 f:L[X]
 g:L[X]
 h:ℕ
 a:ℕ
 m:ℕ
namespace Center
def atZ (r:Center L) (z:L):L[X]:=r.f+C z*r.g
def line (r:Center L):L[X][X]:=C r.f+X*C r.g
theorem line_at (r:Center L) (z:L):r.line.eval (C z)=r.atZ z:=by simp only[line,atZ,eval_add,eval_C,eval_mul,eval_X]
theorem small (r:Center L):r.line.natDegree≤1:=by
 apply natDegree_add_le_of_degree_le
 ·simp
 exact (natDegree_mul_le.trans (by simp))
def term (r:Center L) (v:Col b) (t:ℕ):L[X][X]:=
 C (v.coord r.x*(v.j.choose t:L[X])*X^(r.h*t))*(X^v.l*r.line^(v.j-t))
theorem bound (r:Center L) (v:Col b) (t:ℕ):(r.term v t).natDegree≤b.T-t:=by
 unfold term
 by_cases ht:v.j<t
 ·rw[Nat.choose_eq_zero_of_lt ht];simp
 refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
 rw[natDegree_X_pow,natDegree_pow]
 have:=Nat.mul_le_mul_left (v.j-t) r.small
 have:=v.lb
 omega
def poly (r:Center L) (c:Col b→ L) (t:ℕ):L[X][X]:=
 ∑v,C (C (c v))*r.term v t
theorem deg (r:Center L) (c:Col b→ L) (t:ℕ):(r.poly c t).natDegree≤b.T-t:=
 natDegree_sum_le_of_forall_le _ _ fun v _=>(natDegree_C_mul_le _ _).trans (r.bound v t)
theorem specialize (r:Center L) (c:Col b→ L) (t:ℕ) (z:L):
 (r.poly c t).eval (C z)=(taylor (r.atZ z) (fiber c r.x z)).coeff t*X^(r.h*t):=by
 simp only[poly,term,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,line_at,
  fiber,map_sum,taylor_monomial,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro v _
 rw[map_mul,map_pow]
 ring
end Center
end
section
abbrev Triangle (m n:ℕ):=Σ j:Fin m,Fin (m-j.val) × Fin (n+1)
abbrev TriangleT (m n:ℕ):=Σ j:Fin m,Fin (m-j.val) × Fin (n+1-j.val)
abbrev TriangleW (m n w:ℕ):=Σ j:Fin m,Fin (m-j.val) × Fin (n+1-w*j.val)
def tests {V:Type} [Fintype V] (c:V→ L) {I:Type} (A:I→V→ L):Prop:=
 ∀k:I,∑v:V,c v*A k v=0
namespace Center
variable {b:Box}
def matrix (r:Center L) (k:TriangleT r.m b.T) (v:Col b):L:=
 (((r.term v k.1.val).coeff k.2.2.val).coeff (r.a+k.2.1.val))
theorem rows (r:Center L) (c:Col b→ L) (a:tests c r.matrix) (z:L):
 Rows (fiber c r.x z) (r.atZ z) r.h r.a r.m:=by
 intro j t h
 by_cases hj:j≤b.T
 case neg=>
  rw[←r.specialize]
  have h0:r.poly c j=0:=by
   unfold poly term
   apply Finset.sum_eq_zero
   intro v _
   have hjv:v.j<j:=by have:=v.lb;omega
   rw[Nat.choose_eq_zero_of_lt hjv];simp
  simp[h0]
 rw[←r.specialize,eval_eq_sum_range' (Nat.lt_succ_of_le (r.deg c j)) (C z),finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro i hi
 rw[←map_pow,coeff_mul_C]
 have hi':i<b.T+1-j:=by
  have:=Finset.mem_range.mp hi
  omega
 have aux:=a ⟨⟨j,by omega⟩,⟨t,show t<r.m-j by omega⟩,⟨i,hi'⟩⟩
 simp only[poly,finsetSum_coeff,coeff_C_mul]
 exact mul_eq_zero_of_left aux _
end Center
theorem kernel {I V:Type} [Fintype I] [Fintype V] (A:I→V→ L) (room:Fintype.card I<Fintype.card V):
 ∃c:V→ L,c≠0∧tests c A:=by
 let T:(V→ L)→ₗ[L](I→ L):=
  { toFun:=fun c k=>∑v,c v*A k v
    map_add':=by intro x y;ext k;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=by intro x y;ext k;simp[mul_assoc,Finset.mul_sum] }
 have ht:¬ Function.Injective T:=by
  intro inj
  have le:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at le
  exact room.not_ge le
 rw[Function.Injective] at ht
 push Not at ht
 obtain ⟨x,y,e,n⟩:=ht
 refine ⟨x-y,sub_ne_zero.mpr n,?_⟩
 have z:T (x-y)=0:=by rw[map_sub,e,sub_self]
 exact fun k=>congrFun z k
end
section
def XBound (Q:L[X][X]) (d:ℕ):Prop:=∀n,(Q.coeff n).natDegree≤d
namespace XBound
variable {Q R:L[X][X]} {i j:ℕ}
theorem ofC {P:L[X]} (p:P.natDegree≤ i):XBound (C P) i:=by
 intro n
 rw[coeff_C]
 split<;>simp[p]
theorem ofX (i:ℕ):XBound (X:L[X][X]) i:=by
 intro n
 rw[coeff_X]
 split<;>simp
theorem add (a:XBound Q i) (b:XBound R i):XBound (Q+R) i:=by
 intro k
 rw[coeff_add]
 exact natDegree_add_le_of_degree_le (a k) (b k)
theorem sub (a:XBound Q i) (b:XBound R i):XBound (Q-R) i:=by
 intro k
 rw[coeff_sub]
 exact natDegree_sub_le _ _ |>.trans (max_le (a k) (b k))
theorem mul (a:XBound Q i) (b:XBound R j):XBound (Q*R) (i+j):=by
 intro k
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 exact fun e _=>natDegree_mul_le.trans (Nat.add_le_add (a e.1) (b e.2))
theorem pow (a:XBound Q i) (k:ℕ):XBound (Q^k) (i*k):=by
 induction k with
 | zero=>simpa using (ofC (natDegree_one (R:=L)).le)
 | succ k ih=>rw[pow_succ,Nat.mul_succ];exact ih.mul a
end XBound
structure Motion (L:Type) [Field L] (b:Box) where
 a:L[X]
 u:L[X]
 v:L[X]
 f:L[X]
 g:L[X]
 m:ℕ
 e:ℕ
 k:ℕ
 da:a.natDegree≤e
 du:u.natDegree≤e
 dv:v.natDegree≤k
 df:f.natDegree≤b.w+k
 dg:g.natDegree≤b.w+k
namespace Motion
variable {b:Box} (M:Motion L b)
def cut (z:L):L[X]:=M.a+C z*M.u
def num (z:L):L[X]:=M.f+C z*M.g
def base:L[X][X]:=X-C M.a
def top:L[X][X]:=C (M.f*M.u)+M.base*C M.g
def cap:ℕ:=b.W+b.T*M.e+b.d*M.k
def term (v:Col b) (j:ℕ):L[X][X]:=
 C ((X:L[X])^v.i*(v.j.choose j:L[X])*M.v^(b.d-v.j)*M.u^(b.T-(v.l+(v.j-j))))*
  (M.base^v.l*M.top^(v.j-j))
theorem bound (v:Col b) (j:ℕ):XBound (M.term v j) (M.cap-b.w*j):=by
 by_cases hj:v.j<j
 ·intro r;unfold term;rw[Nat.choose_eq_zero_of_lt hj];simp
 have a:XBound M.base M.e:=(XBound.ofX _).sub (XBound.ofC M.da)
 have t:XBound M.top (M.e+(b.w+M.k)):=by
  refine XBound.add (XBound.ofC (natDegree_mul_le.trans ?_)) (a.mul (XBound.ofC M.dg))
  have:=M.df;have:=M.du;omega
 have d:((X:L[X])^v.i*(v.j.choose j:L[X])*M.v^(b.d-v.j)*M.u^(b.T-(v.l+(v.j-j)))).natDegree ≤
   v.i+M.k*(b.d-v.j)+M.e*(b.T-(v.l+(v.j-j))):=by
  have n:((X:L[X])^v.i*(v.j.choose j:L[X])).natDegree≤v.i:=natDegree_mul_le.trans (by simp)
  refine natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add n ?_)) ?_)
  ·rw[natDegree_pow,Nat.mul_comm];exact Nat.mul_le_mul_right _ M.dv
  ·rw[natDegree_pow,Nat.mul_comm];exact Nat.mul_le_mul_right _ M.du
 have q:=(XBound.ofC d).mul ((a.pow v.l).mul (t.pow (v.j-j)))
 intro r
 apply (q r).trans
 have ed:M.e*(b.T-(v.l+(v.j-j)))+M.e*(v.l+(v.j-j))=M.e*b.T:=by
  rw[←Nat.mul_add,Nat.sub_add_cancel (by have:=v.lb;omega)]
 have kd:M.k*(b.d-v.j)+M.k*v.j=M.k*b.d:=by rw[←Nat.mul_add,Nat.sub_add_cancel v.jb]
 have wd:b.w*(v.j-j)+b.w*j=b.w*v.j:=by rw[←Nat.mul_add,Nat.sub_add_cancel (by omega)]
 have kw:M.k*(v.j-j)≤M.k*v.j:=Nat.mul_le_mul_left M.k (Nat.sub_le v.j j)
 unfold cap
 have h1:(M.e+(b.w+M.k))*(v.j-j)=M.e*(v.j-j)+b.w*(v.j-j)+M.k*(v.j-j):=by ring
 rw[Nat.mul_add] at ed
 rw[h1]
 have ib:=v.ib
 rw[Nat.mul_comm b.d,Nat.mul_comm b.T]
 omega
end Motion
end
section
variable {b:Box}
def sectionValue (c:Col b→ L) (z:L) (P:L[X]):L[X]:=(fiber c (some 0) z).eval P
theorem sectionDeg (c:Col b→ L) (z:L) (P:L[X]) (h:P.natDegree≤b.w):
 (sectionValue c z P).natDegree≤b.W:=by
 simp only[sectionValue,fiber,Col.coord,eval_finsetSum,eval_monomial,map_zero,add_zero]
 apply natDegree_sum_le_of_forall_le
 intro v _
 apply natDegree_mul_le.trans
 refine (Nat.add_le_add (natDegree_C_mul_le _ _ |>.trans (natDegree_X_pow _).le) ?_).trans v.ib
 rw[natDegree_pow,Nat.mul_comm]
 exact Nat.mul_le_mul_right _ h
theorem sectionAt (c:Col b→ L) (z x:L) (P:L[X]):
 (fiber c (some x) z).eval (taylor x P)=taylor x (sectionValue c z P):=by
 simp only[sectionValue,fiber,Col.coord,eval_finsetSum,eval_monomial,map_zero,add_zero,
  map_sum,taylor_mul,taylor_pow,taylor_X,taylor_C]
theorem flipPower (P:L[X]) {w:ℕ} (h:P.natDegree≤w) (j:ℕ):
 reflect (w*j) (P^j)=(reflect w P)^j:=by
 induction j with
 | zero=>simp[reflect_one]
 | succ j ih=>
  rw[Nat.mul_succ,pow_succ,pow_succ,reflect_mul _ _ _ h,ih]
  rw[natDegree_pow,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ h
theorem sectionTop (c:Col b→ L) (z:L) (P:L[X]) (h:P.natDegree≤b.w):
 (fiber c none z).eval (reflect b.w P)=reflect b.W (sectionValue c z P):=by
 simp only[sectionValue,fiber,Col.coord,eval_finsetSum,eval_monomial,map_zero,add_zero]
 have sum (f:Col b→ L[X]):reflect b.W (∑v,f v)=∑v,reflect b.W (f v):=by
  ext i
  simp only[coeff_reflect,finsetSum_coeff]
 rw[sum]
 apply Finset.sum_congr rfl
 intro v _
 have ib:=v.ib
 have pd:(P^v.j).natDegree≤b.w*v.j:=by
  rw[natDegree_pow,Nat.mul_comm];exact Nat.mul_le_mul_right _ h
 have xd:(C (c v*z^v.l)*X^v.i).natDegree≤b.W-b.w*v.j:=
  (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
 have k:=reflect_mul _ _ xd pd
 rw[Nat.sub_add_cancel (by omega),reflect_C_mul_X_pow,revAt_le (by omega),flipPower _ h] at k
 rw[k,show b.W-b.w*v.j-v.i=b.W-(v.i+b.w*v.j) by omega]
theorem topBound {p:L[X]} (n:p≠0) {m W:ℕ} (d:p.natDegree≤W)
 (dv:(X:L[X])^m∣reflect W p):m+p.natDegree≤W:=by
 by_contra! h
 have l:=X_pow_dvd_iff.mp dv (W-p.natDegree) (by omega)
 rw[coeff_reflect,revAt_le (by omega),Nat.sub_sub_self d] at l
 exact leadingCoeff_ne_zero.mpr n l
end
section
open Module
variable {K:Type} [Field K] [Algebra K L] {b:Box}
local notation "ι" => algebraMap K L
theorem nonzero (K:Type) [Field K] [Algebra K L] {V:Type} {c:V→ L} (hc:c≠0):
 ∃f:L →ₗ[K] K, f ∘ c≠0:=by
 obtain ⟨I,⟨B⟩⟩:=Basis.exists_basis K L
 by_contra! h
 apply hc
 ext v
 apply B.repr.injective
 rw[Pi.zero_apply,map_zero]
 ext i
 exact congrFun (h (B.coord i)) v
theorem project {V:Type} [Fintype V] (c:V→ L) (f:L →ₗ[K] K)
 (P:V→ K[X]) (n:ℕ) (h:(∑v,C (c v)*(P v).map ι).coeff n=0):
 (∑v,C ((f ∘ c) v)*P v).coeff n=0:=by
 simp only[finsetSum_coeff,coeff_C_mul,coeff_map,Function.comp_apply] at h ⊢
 have u:=congrArg f h
 rw[map_sum,map_zero] at u
 refine Eq.trans ?_ u
 apply Finset.sum_congr rfl
 intro i _
 rw[mul_comm (c i),←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
theorem section_ext {F:Type} [Field F] (c:Col b→ F) (z:F) (P:F[X]):
 sectionValue c z P=∑v,C (c v)*(C (z^v.l)*X^v.i*P^v.j):=by
 simp only[sectionValue,fiber,Col.coord,eval_finsetSum,eval_monomial,map_zero,add_zero,map_mul,mul_assoc]
theorem project_section (c:Col b→ L) (f:L →ₗ[K] K) (z:K) (P:K[X])
 (h:sectionValue c (ι z) (P.map ι)=0):sectionValue (f ∘ c) z P=0:=by
 rw[section_ext] at h ⊢
 ext n
 rw[coeff_zero]
 apply project
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,map_C,map_pow]
 simp only[map_pow] at h
 rw[h,coeff_zero]
theorem root_ext {F:Type} [Field F] (c:Col b→ F) (z x y:F) (j:ℕ):
 (taylor (C y) (fiber c (some x) z)).coeff j =
 ∑v,C (c v)*(C (z^v.l)*(X+C x)^v.i*(C y^(v.j-j)*(v.j.choose j:F[X]))):=by
 simp only[fiber,Col.coord,map_sum,taylor_monomial,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,
  map_mul,mul_assoc]
theorem project_mark (c:Col b→ L) (f:L →ₗ[K] K) (z x y:K) {m:ℕ}
 (h:Rows (fiber c (some (ι x)) (ι z)) (C (ι y)) 0 0 m):
 Rows (fiber (f ∘ c) (some x) z) (C y) 0 0 m:=by
 intro j i hi
 have a:=h j i hi
 simp only[zero_mul,pow_zero,mul_one,zero_add,root_ext] at a ⊢
 apply project
 simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_add,Polynomial.map_natCast,map_C,map_pow]
 simp only[map_pow] at a
 exact a
end
namespace Motion
variable {b:Box} (M:Motion L b)
def jet (c:Col b→ L) (j:ℕ):L[X][X]:=∑v,C (C (c v))*M.term v j
def moved (c:Col b→ L) (z:L):L[X][X]:=
 ∑v,monomial v.j (C (c v*z^v.l)*X^v.i*M.v^(b.d-v.j))
theorem pull (c:Col b→ L) (j:ℕ) (z:L):
 (M.jet c j).eval (M.cut z)=M.u^b.T*(taylor (M.num z) (M.moved c z)).coeff j:=by
 have f:M.base.eval (M.cut z)=C z*M.u:=by
  simp only[base,cut,eval_sub,eval_X,eval_C,add_sub_cancel_left]
 have g:M.top.eval (M.cut z)=M.num z*M.u:=by
  rw[top,eval_add,eval_mul,eval_C,eval_C,f,num];ring
 simp only[jet,term,eval_finsetSum,eval_mul,eval_C,eval_pow,f,g,
  moved,map_sum,taylor_monomial,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 have pu:M.u^b.T=M.u^(b.T-(v.l+(v.j-j)))*(M.u^v.l*M.u^(v.j-j)):=by
  rw[←pow_add,←pow_add,Nat.sub_add_cancel (by have:=v.lb;omega)]
 rw[pu,map_mul,map_pow,mul_pow,mul_pow]
 ring
theorem scale (c:Col b→ L) (z:L) (P:L[X]):
 (M.moved c z).eval (M.v*P)=M.v^b.d*(fiber c (some 0) z).eval P:=by
 simp only[moved,eval_finsetSum,eval_monomial,fiber,Col.coord,map_zero,add_zero,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 have pv:M.v^b.d=M.v^(b.d-v.j)*M.v^v.j:=by rw[←pow_add,Nat.sub_add_cancel v.jb]
 rw[pv,mul_pow]
 ring
def matrix (k:TriangleW M.m M.cap b.w) (v:Col b):L:=
 ((M.term v k.1.val).coeff k.2.1.val).coeff k.2.2.val
theorem valid (c:Col b→ L) (a:tests c M.matrix) (j:ℕ):X^(M.m-j)∣M.jet c j:=by
 rw[X_pow_dvd_iff]
 intro u hu
 ext i
 rw[coeff_zero]
 by_cases p:i<M.cap+1-b.w*j
 ·have aux:=a ⟨⟨j,by omega⟩,⟨u,show u<M.m-j from hu⟩,⟨i,p⟩⟩
  simp only[jet,finsetSum_coeff,coeff_C_mul]
  exact aux
 have t:(M.jet c j).coeff u=∑v,C (c v)*((M.term v j).coeff u):=by
  simp only[jet,finsetSum_coeff,coeff_C_mul]
 rw[t]
 by_cases hcap:b.w*j≤M.cap
 ·apply coeff_eq_zero_of_natDegree_lt
  exact (natDegree_sum_le_of_forall_le _ _ (fun v _=>
   (natDegree_C_mul_le _ _).trans (M.bound v j u))).trans_lt (by omega)
 ·have hz:∀v:Col b,M.term v j=0:=by
   intro v
   have hj:v.j<j:=by
    have ib:=v.ib;unfold cap at hcap
    by_contra! hle
    have:=Nat.mul_le_mul_left b.w hle
    omega
   unfold term;rw[Nat.choose_eq_zero_of_lt hj];simp
  simp[hz]
theorem divide (c:Col b→ L) (a:tests c M.matrix) (z:L) (D P:L[X])
 (d:D∣M.cut z) (du:IsCoprime D M.u) (dv:IsCoprime D M.v) (n:D∣M.v*P-M.num z):
 D^M.m∣(fiber c (some 0) z).eval P:=by
 apply ((dv.pow_left (m:=M.m)).pow_right (n:=b.d)).dvd_of_dvd_mul_left
 rw[←M.scale,←sub_add_cancel (M.v*P) (M.num z),←taylor_eval,eval_eq_sum_range]
 apply Finset.dvd_sum
 intro j _
 have f:D^(M.m-j)∣(taylor (M.num z) (M.moved c z)).coeff j:=by
  apply ((du.pow_left (m:=M.m-j)).pow_right (n:=b.T)).dvd_of_dvd_mul_left
  rw[←M.pull]
  have z1:=map_dvd (evalRingHom (M.cut z)) (M.valid c a j)
  simp only[map_pow,coe_evalRingHom,eval_X] at z1
  exact (pow_dvd_pow_of_dvd d _).trans z1
 exact (pow_dvd_pow D (show M.m≤M.m-j+j by omega)).trans (by rw[pow_add];exact mul_dvd_mul f (pow_dvd_pow_of_dvd n j))
end Motion
section
theorem root_sum (p D:L[X]) (n:p≠0) (S:Finset L) (w:L→ℕ) (m:ℕ)
 (dp:D^m∣p) (ex:∀x∈S,0<w x→IsCoprime (X-C x) D)
 (atx:∀x∈S,(X:L[X])^(w x)∣taylor x p):
 (∑x∈S,w x)+m*D.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=dp
 have nn:D^m*q≠0:=e ▸ n
 have qn:=right_ne_zero_of_mul nn
 have allx:∏x∈S,(X-C x)^(w x)∣q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro x _ y _ xy
   exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr xy))).pow_left.pow_right
  intro x hx
  rcases Nat.eq_zero_or_pos (w x) with z|z
  ·rw[z,pow_zero];exact one_dvd _
  apply ((ex x hx z).pow_left.pow_right (n:=m)).dvd_of_dvd_mul_left
  rw[←e]
  obtain ⟨r,hr⟩:=atx x hx
  use taylor (-x) r
  have a:=congrArg (taylor (-x)) hr
  rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,map_neg,←sub_eq_add_neg] at a
  exact a
 have f:=natDegree_le_of_dvd allx qn
 rw[natDegree_prod _ _ (fun x _=>pow_ne_zero _ (X_sub_C_ne_zero x))] at f
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at f
 rw[e,natDegree_mul (left_ne_zero_of_mul nn) qn,natDegree_pow]
 omega
theorem vanish {b:Box} (M:Motion L b) (c:Col b→ L) (ok:tests c M.matrix)
 (z:L) (P D:L[X]) (pd:P.natDegree≤b.w) (cut:D∣M.cut z)
 (cu:IsCoprime D M.u) (cv:IsCoprime D M.v) (gap:D∣M.v*P-M.num z)
 (S:Finset L) (w:Option L→ℕ) (ex:∀x∈S,0<w (some x)→IsCoprime (X-C x) D)
 (hit:∀x∈S,(X:L[X])^(w (some x))∣(fiber c (some x) z).eval (taylor x P))
 (top:(X:L[X])^(w none)∣(fiber c none z).eval (reflect b.w P))
 (many:b.W<w none+(∑x∈S,w (some x))+M.m*D.natDegree):sectionValue c z P=0:=by
 by_contra n
 rw[sectionTop _ _ _ pd] at top
 have ht:=topBound n (sectionDeg c z P pd) top
 have h:=root_sum _ _ n S (fun x=>w (some x)) M.m (M.divide c ok z D P cut cu cv gap) ex
  (fun x h=>by rw[←sectionAt];exact hit x h)
 omega
end
section
open P64Found BCHKSSubstitutionVanish P64LineOrder P64C6Weights
variable {b:Box} (q:ℕ) (c:Col b→ L)
def fieldPoly:L[X][X][X]:=∑v,monomial v.j (monomial v.i (monomial (q*v.l) (c v)))
theorem fieldCoeff (i j l:ℕ):c3 (fieldPoly q c) i j l=
 ∑v,if v.i=i∧v.j=j∧q*v.l=l then c v else 0:=by
 simp only[fieldPoly,c3,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro v _
 by_cases hj:v.j=j<;>by_cases hi:v.i=i<;>simp[coeff_monomial,Finsupp.single_apply,hj,hi]
theorem fieldNe (hq:0<q) (hc:c≠0):fieldPoly q c≠0:=by
 intro h
 apply hc
 ext v
 have t:=fieldCoeff q c v.i v.j (q*v.l)
 rw[Finset.sum_eq_single v] at t
 ·simpa [h,c3] using t.symm
 ·intro r _ he
  refine if_neg fun g=>he ?_
  obtain ⟨i,j,l⟩:=g
  have e:=Nat.eq_of_mul_eq_mul_left hq l
  rcases v with ⟨v,x,y⟩
  rcases r with ⟨r,u,w⟩
  change r.val=v.val at j
  obtain rfl:=Fin.ext j
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext i) (Fin.ext e)))
 ·simp
theorem fieldMem (i j l:ℕ) (h:c3 (fieldPoly q c) i j l≠0):
 i+b.w*j≤b.W∧q*j+l≤q*b.T∧j≤b.d:=by
 rw[fieldCoeff] at h
 obtain ⟨v,_,hv⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
 split_ifs at hv with hh
 ·rcases hh with ⟨rfl,rfl,rfl⟩
  rw[←mul_add,add_comm v.j]
  exact ⟨v.ib,Nat.mul_le_mul_left _ v.lb,v.jb⟩
 ·contradiction
theorem fieldHt:WtLE 0 q 1 (q*b.T) (fieldPoly q c):=by
 intro i j l h
 simpa using (fieldMem q c i j l h).2.1
theorem fieldWt:P64Caps.Weighted.weightedSupportDegree (fieldPoly q c) b.w≤b.W:=by
 apply spatial_weight
 intro i j l h
 simpa using (fieldMem q c i j l h).1
theorem fieldY:(fieldPoly q c).natDegree≤b.d:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 ext i l
 rw[coeff_zero,coeff_zero]
 by_contra h
 exact Nat.not_le_of_gt hj (fieldMem q c i j l h).2.2
theorem fieldSpec (z:L):
 specializeZ (fieldPoly q c) z=fiber c (some 0) (z^q):=by
 simp only[fieldPoly,specializeZ,Polynomial.map_sum,map_monomial,coe_mapRingHom,coe_evalRingHom,
  eval_monomial,fiber,Col.coord,map_zero,add_zero,pow_mul]
 simp only[←C_mul_X_pow_eq_monomial]
theorem fieldShift (z x:L) (y:L[X]):
 specializeZ (lineShift (fieldPoly q c) x y) z=
  taylor (C (y.eval z)) (fiber c (some x) (z^q)):=by
 rw[lineShift,specializeZ_shift,eval_C,fieldSpec]
 change (taylor (C _) _).map (compRingHom (X+C x))=_
 rw[map_taylor]
 simp only[fiber,Polynomial.map_sum,map_monomial,coe_compRingHom_apply,C_comp,Col.coord,
  map_zero,add_zero,mul_comp,pow_comp,X_comp]
theorem fieldOrd [Fintype L] (size:q*b.T<Fintype.card L) (x:L) (y:L[X])
 (hy:y.natDegree≤q) {m:ℕ}
 (h:∀z:L,Rows (fiber c (some x) (z^q)) (C (y.eval z)) 0 0 m):
 OrdGE (fieldPoly q c) x y m:=by
 intro i j hij
 apply eq_zero_of_forall_eval_zero_of_natDegree_lt_card
 ·intro z
  have o:=h z j i hij
  simp only[zero_mul,pow_zero,mul_one,zero_add,←fieldShift q c z x y,
   specializeZ,coeff_map,coe_mapRingHom,coe_evalRingHom] at o
  exact o
 ·have e:(((lineShift (fieldPoly q c) x y).coeff j).coeff i).natDegree≤q*b.T:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro l hl
   by_contra hh
   have g:=lineShift_weight _ x y q _ (fieldHt q c) hy i j l hh
   omega
  rw[Cardinal.mk_fintype]
  exact_mod_cast e.trans_lt size
end
section
open P64Found P64LineOrder BCHKSSubstitutionVanish
variable {b:Box} {I:Type} [Fintype I] (p:I→Center L) (M:Motion L b)
section
def bill (p:I→Center L):ℕ:=∑i,(p i).m*((p i).m+1)
def billT (t:ℕ) (p:I→Center L):ℕ:=∑i,Fintype.card (TriangleT (p i).m t)
abbrev Stack (p:I→Center L) (M:Motion L b):=(Σi:I,TriangleT (p i).m b.T) ⊕ TriangleW M.m M.cap b.w
theorem rows_size (m t:ℕ):2*Fintype.card (Triangle m t)=m*(m+1)*(t+1):=by
 simp only[Triangle,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[←Finset.sum_mul,←mul_assoc,Fin.sum_univ_eq_sum_range (fun j=>m-j)]
 congr 1
 have e:(∑i∈Finset.range m,(m-i))+(∑i∈Finset.range m,i)=m*m:=by
  rw[←Finset.sum_add_distrib]
  calc
   _=∑_∈Finset.range m,m:=Finset.sum_congr rfl (fun i hi=>Nat.sub_add_cancel (Finset.mem_range.mp hi).le)
   _=m*m:=by simp
 have h:=Finset.sum_range_id_mul_two m
 cases m with
 | zero=>simp
 | succ m=>rw[Nat.add_sub_cancel] at h;nlinarith
private theorem sum_step_tri (m:ℕ):6*(∑j∈Finset.range m,j*(m-j))=(m-1)*m*(m+1):=by
 induction m with
 | zero=>simp
 | succ m ih=>
  have h1:(∑j∈Finset.range (m+1),j*(m+1-j))=(∑j∈Finset.range m,j*(m-j))+(∑j∈Finset.range (m+1),j):=by
   rw[Finset.sum_range_succ,Finset.sum_range_succ (fun j=>j),show m+1-m=1 by omega,mul_one,←add_assoc]
   congr 1
   rw[←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j hj=>?_
   have:=Finset.mem_range.mp hj
   rw[show m+1-j=(m-j)+1 by omega,mul_add,mul_one]
  have h2:=Finset.sum_range_id_mul_two (m+1)
  cases m with
  | zero=>simp
  | succ m=>
   rw[Nat.add_sub_cancel] at h2 ih ⊢
   have h3:6*(∑j∈Finset.range (m+1+1),j)=3*(m+1+1)*(m+1):=by linarith only[h2]
   rw[h1,mul_add,ih,h3]
   ring
theorem rows_sizeT_le (m t:ℕ):2*Fintype.card (TriangleT m t)≤m*(m+1)*(t+1):=by
 rw[←rows_size]
 apply Nat.mul_le_mul_left
 simp only[TriangleT,Triangle,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 exact Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (Nat.sub_le _ _)
theorem rows_sizeW_eq (m t w:ℕ) (h:w*m≤t+1):
 6*Fintype.card (TriangleW m t w)+w*(m-1)*m*(m+1)=3*m*(m+1)*(t+1):=by
 simp only[TriangleW,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun j=>(m-j)*(t+1-w*j))]
 have hsum:(∑j∈Finset.range m,(m-j)*(t+1-w*j))+w*(∑j∈Finset.range m,j*(m-j))=(∑j∈Finset.range m,(m-j)*(t+1)):=by
  rw[Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hj':=Finset.mem_range.mp hj
  have hw:w*j≤t+1:=(Nat.mul_le_mul_left w hj'.le).trans h
  have e:(m-j)*(t+1-w*j)+(m-j)*(w*j)=(m-j)*(t+1):=by rw[←Nat.mul_add,Nat.sub_add_cancel hw]
  linarith only[e,show w*(j*(m-j))=(m-j)*(w*j) by ring]
 have hr:2*(∑j∈Finset.range m,(m-j)*(t+1))=m*(m+1)*(t+1):=by
  have:=rows_size m t
  simp only[Triangle,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] at this
  rwa [Fin.sum_univ_eq_sum_range (fun j=>(m-j)*(t+1))] at this
 have ht:=sum_step_tri m
 have h6:=congrArg (6*·) hsum
 rw[mul_add,show 6*(w*∑j∈Finset.range m,j*(m-j))=w*(6*∑j∈Finset.range m,j*(m-j)) by ring,ht] at h6
 linarith only[h6,hr]
theorem rows_sizeT_eq (m t:ℕ) (h:m≤t+1):
 6*Fintype.card (TriangleT m t)+(m-1)*m*(m+1)=3*m*(m+1)*(t+1):=by
 have:=rows_sizeW_eq m t 1 (by simpa using h)
 simpa only[TriangleW,TriangleT,one_mul] using this
theorem stack_size:
 Fintype.card (Stack p M)=billT b.T p+Fintype.card (TriangleW M.m M.cap b.w):=by
 unfold Stack billT
 rw[Fintype.card_sum,Fintype.card_sigma]
def Meets (c:Col b→L):Prop:=∀i:I,∀z:L,
 Rows (fiber c (p i).x z) ((p i).atZ z) (p i).h (p i).a (p i).m
theorem solve (sz:billT b.T p+Fintype.card (TriangleW M.m M.cap b.w)<Fintype.card (Col b)):
 ∃c:Col b→ L,c≠0∧Meets p c∧tests c M.matrix:=by
 rw[←stack_size] at sz
 let A:Stack p M→Col b→ L:=Sum.elim (fun s=>(p s.1).matrix s.2) M.matrix
 obtain ⟨c,hc,t⟩:=kernel A sz
 exact ⟨c,hc,fun i z=>(p i).rows c (fun k=>t (.inl ⟨i,k⟩)) z,fun k=>t (.inr k)⟩
variable {K:Type} [Field K] [Algebra K L]
local notation "ι" => algebraMap K L
def Mark (x a u:L) (m:ℕ):Center L:=⟨some x,C a,C u,0,0,m⟩
omit [Fintype I] in
theorem marked {c:Col b→ L} (ok:Meets p c) (f:L →ₗ[K] K) {x a u:K} {m:ℕ}
 (e:∃i,p i=Mark (ι x) (ι a) (ι u) m) (z:K):
 Rows (fiber (f ∘ c) (some x) z) (C (a+z*u)) 0 0 m:=by
 obtain ⟨i,eq⟩:=e
 apply project_mark
 have h:=ok i (ι z)
 rw[eq] at h
 simp only[Mark,Center.atZ,map_add,map_mul] at h ⊢
 exact h
end
section
variable {K:Type} [Field K] [Algebra K L]
local notation "ι" => algebraMap K L
theorem fieldCap {L:Type} [Field L] {Q:L[X][X][X]} {q t:ℕ} (ht:WtLE 0 q 1 t Q) (j i:ℕ):
 ((Q.coeff j).coeff i).natDegree≤t:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hh
 have g:=ht i j l hh
 omega
theorem gate [Fintype K] (q:ℕ) (hq:0<q)
 (sz:billT b.T p+Fintype.card (TriangleW M.m M.cap b.w)<Fintype.card (Col b))
 (size:q*b.T<Fintype.card K) (S:Finset K) (P:K→K[X])
 (hit:∀c:Col b→ L,Meets p c→tests c M.matrix→∀z∈S,
   sectionValue c (ι (z^q)) ((P z).map ι)=0):
 ∃Q:K[X][X][X],Q≠0∧Q.natDegree≤b.d ∧
   (∀ j i,((Q.coeff j).coeff i).natDegree≤q*b.T) ∧
   P64Caps.Weighted.weightedSupportDegree Q b.w≤b.W ∧
   (∀z∈S,triEval Q z (P z)=0) ∧
   (∀x a u:K,∀m:ℕ,(∃i,p i=Mark (ι x) (ι a) (ι u) m)→
     m≤lineOrd Q x (C a+X^q*C u)):=by
 obtain ⟨c,hc,ok,mo⟩:=solve p M sz
 obtain ⟨f,n⟩:=nonzero K hc
 have qn:=fieldNe q _ hq n
 refine ⟨_,qn,fieldY _ _,fieldCap (fieldHt _ _),fieldWt _ _,?_,?_⟩
 ·intro z hz
  rw[triEval,fieldSpec]
  exact project_section _ _ _ _ (hit c ok mo z hz)
 intro x a u m e
 apply (ordGE_iff qn _ _ _).mp
 apply fieldOrd _ _ size
 ·apply natDegree_add_le_of_degree_le (by simp)
  exact natDegree_mul_le.trans (by simp)
 intro z
 rw[eval_add,eval_mul,eval_C,eval_C,eval_pow,eval_X]
 exact marked p ok f e _

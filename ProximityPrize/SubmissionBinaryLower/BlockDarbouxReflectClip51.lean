import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
set_option Elab.async false
set_option linter.all false
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
namespace ufD
open SV Module
namespace agW
local notation "V("y")" => eval₂RingHom φ y

/-- Unused denominator orders in the first two rows of the layout. -/
private def uzQ (j:Fin 3) (k:Fin 2):ℕ:=
 if j=0 then 8 else if j=1 then (if k=0 then 4 else 3) else 0
private def u7R (j:Fin 3) (k:Fin 2):ℕ:=
 if j=2 then (if k=0 then 7 else 4) else if j=1 then (if k=0 then 35 else 33) else 60

/-- Extend the summation by zero coefficients before using the existing
    clearing lemma. The extra orders in the denominator pay for these
    positions without imposing additional vanishing on the source. -/
def u3f (q:agW) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2),
 q.n j k+uzQ j k+3*k.val+8*(4*j.val)≤q.M ∧
 ∀l≤q.n j k,t^(2*(68-(q.n j k+uzQ j k-l)))∣(q.base j k a).coeff (2*l)

lemma gyX (q:agW) {t:K[X]} (x:t≠0)
   (z:q.M=70) (o:q.bdw≤124) (mc:q.col 1≤69) (v:q.col 2≤14):
   azi K (7643*t.natDegree) (q.u3f t):=by
 let b (j:Fin 3) (k:Fin 2) (l:ℕ):=68-(l+uzQ j k)
 let d (j:Fin 3) (k:Fin 2) (l:ℕ) (a:q.space K):Prop:=
    t^(2*b j k l)∣(q.base j k a).coeff (2*(q.n j k-l))
 have f (j:Fin 3) (k:Fin 2) (l:ℕ):azi K (b j k l*t.natDegree) (d j k l):=by
  let A:q.space K→ₗ[K] K[X]:={
   toFun:=fun a=>(q.base j k a).coeff (2*(q.n j k-l))
   map_add':=by intros;rw[map_add,coeff_add]
   map_smul':=by intros;rw[RingHom.id_apply,map_smul,AddMonoidAlgebra.coeff_smul_apply]}
  refine ler A ?_ x (b j k l)
  intro u
  change ((q.base j k u).coeff _).derivative=0
  rw[←coeff_dXBi,q.f0l,coeff_zero]
 let c (j:Fin 3) (k:Fin 2):=∑l∈Finset.range (u7R j k),b j k l
 have m (j:Fin 3) (k:Fin 2):azi K (c j k*t.natDegree)
    (fun a=>∀l∈Finset.range (u7R j k),d j k l a):=by
   unfold c
   rw[Finset.sum_mul]
   exact azi.all _ fun l _=>f j k l
 have all:=azi.all (n:=fun j=>∑k:Fin 2,c j k*t.natDegree)
   (p:=fun j a=>∀k∈(Finset.univ:Finset (Fin 2)),∀l∈Finset.range (u7R j k),d j k l a)
   Finset.univ fun j _=>azi.all _ fun k _=>m j k
 simp only[←Finset.sum_mul] at all
 have g:(∑j:Fin 3,∑k:Fin 2,c j k)=7643:=by
   simp only[Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
   decide
 rw[g] at all
 refine all.map ?_
 intro a r j k
 have h:q.n j k+uzQ j k+3*k.val+8*(4*j.val)≤q.M ∧
    (q.n j k<u7R j k\/68≤u7R j k+uzQ j k):=by
   have den:=q.den j k
   unfold bdw col at o
   unfold col at mc v
   fin_cases j<;>fin_cases k<;>norm_num[u7R,uzQ] at den ⊢<;>omega
 refine⟨h.1,?_⟩
 intro l s
 by_cases w:q.n j k-l<u7R j k
 ·have e:=r j (Finset.mem_univ _) k (Finset.mem_univ _) _ (Finset.mem_range.mpr w)
  unfold d b at e
  rw[Nat.sub_sub_self s,show q.n j k-l+uzQ j k=q.n j k+uzQ j k-l by omega] at e
  exact e
 rw[Nat.sub_eq_zero_of_le (show 68≤q.n j k+uzQ j k-l by omega),mul_zero,pow_zero]
 exact one_dvd _

variable {q:agW} {r b t:K[X]} {i:ℕ}
variable {h f:BiPoly K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:aQ6 d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K) (tb:t∣b) (pd:q.u3f t a)
include u tb pd in
private lemma gan (j:Fin 3) (k:Fin 2) (o:i≤ j.val):
  q.Bounded r b t i (V(y) (q.Bk r μ j k a)*V(y) (R51 h f)^k.val*(uiC h f d y)^(4*(j.val-i))):=by
 have zero (l:ℕ) (c:q.n j k<l):(q.base j k a).coeff (2*l)=0:=
   coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q.fSx j k a) (by omega))
 have ext (w:ℕ):bgG r μ (q.n j k+uzQ j k) w (q.base j k a)=
     bgG r μ (q.n j k) w (q.base j k a):=by
   simp only[bgG,LinearMap.coe_mk,AddHom.coe_mk]
   symm
   refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
   intro l _ c
   rw[zero l (by rw[Finset.mem_range] at c;omega),map_zero,zero_mul,zero_mul]
 have m:MS q.D q.ws q.R q.W (q.n j k+uzQ j k) q.M (4*j.val) k.val q.L (q.base j k a):=by
   refine⟨(pd j k).1,?_⟩
   intro l _ g
   exact(q.fNH j k a).2 _ (le_of_not_gt fun h=>g (zero l h)) g
 have e:=u.clear _ _ (4*j.val) k.val _ (4*i) _ (by omega) tb (by
   intro l _
   by_cases c:l≤q.n j k
   ·exact(pd j k).2 _ c
   rw[zero l (by omega)]
   exact dvd_zero _) m
 rw[ext,show 6*(4*j.val)=24*j.val by ring,show 6*(4*i)=24*i by ring,show 8*(4*i)=32*i by ring,
    show 4*j.val-4*i=4*(j.val-i) by omega] at e
 simpa only[Bounded,Bk,LinearMap.comp_apply,mul_assoc] using e
include u tb pd in
private lemma gaA (j:Fin 3) (c:i≤ j.val):
  q.Bounded r b t i (V(y) (q.bcb h f r μ j a)*(uiC h f d y)^(4*(j.val-i))):=by
  have e:=(gan u a tb pd j 0 c).add (gan u a tb pd j 1 c)
  change q.Bounded r b t i
   (V(y) (q.Bk r μ j 0 a+R51 h f*q.Bk r μ j 1 a)*(uiC h f d y)^(4*(j.val-i)))
  rw[map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only[Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e
private lemma jRW (q:agW) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:aQ6 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (k:t∣b) (g:q.u3f t a):
  q.Bounded r b t 0 ((q.family h f r μ).out y (uiC h f d y) a):=by
 have c (j:Fin 3):=gaA (q:=q) u a k g j (Nat.zero_le _)
 have e:=((c 1).add (c 0)).add (c 2)
 simpa only[uoK.out,agW.family,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,
   Nat.sub_zero,mul_zero,mul_one,pow_zero,mul_one] using e
private lemma i8v (q:agW) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:aQ6 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (g:t∣b) (c:q.u3f t a):
  q.Bounded r b t 1 ((q.family h f r μ).four y a):=by
 have e:=gaA (q:=q) u a g c 1 (i:=1) le_rfl
 simpa only[uoK.four,agW.family,Fin.val_one,Nat.sub_self,mul_zero,pow_zero,mul_one] using e
variable {m T₀ T₁:K[X]}
lemma lrJ [IsAlgClosed K] (s:aQ6 d h f r m b y q.D q.ws q.R q.W)
  {t:K[X]} (o:t∣b) (H:r≠0)
  (n₀:T₀≠0) (n₁:T₁≠0)
  (j:IsCoprime T₀ (r*t)) (k:IsCoprime T₁ (r*t))
  (a:q.space K) (n:q.u3f t a)
  (l:q.eB4 h f r m T₀ T₁ y (uiC h f d y) a):
  q.constraints h f r m b (T₀*t^68) (T₁*t^68) y (uiC h f d y) a:=by
  have c {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (XA:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*68)∣G) (hh:cxz T v):
    b0w r b (T*t^68) mr mb v:=by
   obtain⟨F,u,w⟩:=hHI tn XA.of_mul_right_left eq hh
   have B:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=w.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr H)) B)
   subst F
   refine⟨G,?_,eq⟩
   rw[mul_pow,←pow_mul,show 68*2=2*68 by decide]
   exact(show IsCoprime (T^2) (t^(2*68)) from XA.of_mul_right_right.pow).mul_dvd u g
  obtain⟨G,A,x⟩:=q.jRW s a o n
  obtain⟨J,C,z⟩:=q.i8v s a o n
  exact⟨c n₀ j x A l.1,c n₁ k z C l.2⟩
end agW
end ufD
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end EarlierProof

section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
section
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open Ew SV
local notation (priority:= high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
section
open ufD
variable {q:agW} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
lemma esC (g:m.natDegree≤ w) (l:r.natDegree≤ b)
  (u:q.space K) (j:Fin 3) (y:E):
  (ξ^jWt w H δ)^(4*j.val)*row (core q w H z δ r m) u (aul w y)
   (V(aul w y) (R51 h' f')) j=
  ξ^full q z*ρ (V(y) (q.bcb h f r m j u)):=by
  have e (k:Fin 2):
   ξ^(OZ q w H z δ j k)*(ξ^jWt w H δ)^(4*j.val)*(ξ^(H+δ+w))^k.val=ξ^full q z:=by
   rw[←pow_mul',←pow_mul',←pow_add,←pow_add]
   exact congrArg (fun n=>ξ^n) (a.aKA j k).1
  have c:=e 0;have d:=e 1
  simp only[Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at c d
  simp only[row,a.read g l,v.hyv N,agW.bcb,LinearMap.coe_mk,AddHom.coe_mk,
   map_add,map_mul]
  linear_combination ρ (V(y) (q.Bk r m j 0 u))*c+
   ρ (V(y) (q.Bk r m j 1 u))*ρ (V(y) (R51 h f))*d
def tri (F:uoK K M) (y z:E) (u:M):Fin 2->E:=
 ![F.out y z u,F.four y u]
include N a v in
lemma iOC (g:m.natDegree≤ w) (j:r.natDegree≤ b)
  (u:q.space K) (y:E) (Z₀:E) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*awT (core q w H z δ r m) u (aul w y)
   (V(aul w y) (R51 h' f')) (ξ^jWt w H δ*ρ Z₀) i=
  ξ^full q z*ρ (tri (q.family h f r m) y Z₀ u i):=by
  have d:=esC N a v g j u 0 y
  have c:=esC N a v g j u 1 y
  have e:=esC N a v g j u 2 y
  simp only[Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl] at d c e
  fin_cases i<;>simp[awT,tri,uoK.out,uoK.four,agW.family,-Polynomial.coe_eval₂RingHom]
  ·linear_combination d+(ρ Z₀)^4*c+(ρ Z₀)^8*e
  ·exact c
end
section
open ufD
variable {q:agW} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
lemma transfer (c:m.natDegree≤ w) (g:r.natDegree≤ b)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*awT (upper q w H z δ r m h' f') u (aul w y)
   (V(aul w y) (R51 h' f')) (uiC h' f' d (aul w y)) i=
  ξ^(full q z+8*i.val)*ρ (tri (q.family h f r m) y (uiC h f d y) u i):=by
  have e:=v.m1v N y dy
  rw[←map_mul,←eq_sub_iff_add_eq,CharTwo.sub_eq_add] at e
  rw[upper,lhG,e,fUA]
  rw[←show jWt w H δ=3*(H+δ)+w-2 from rfl]
  rw[mul_left_comm,iOC N a v c g]
  rw[pow_add];ring
end
section
omit [CharP K 2] in
lemma basic (P:K[X]) {m:ℕ} (e:P.natDegree≤ m):
  high 0 (ξ^m*ρ (φ P)):=by
  rw[ceQ,←cvE P e];exact high.basic _
omit [CharP K 2] in
lemma aW6 (P:K[X]) (n:P≠0):(reflect P.natDegree P).eval 0≠0:=by
  rw[←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr n
omit [CharP K 2] in
lemma bound {p:K[X]} (f:p.eval 0≠0) {i j:ℕ} (a:high i (ξ^j*φ p)):i≤ j:=by
  obtain⟨A,B,b,k⟩:=a
  rw[←map_pow,←map_mul,←map_mul] at k
  have e:=IsFractionRing.injective K[X] E k
  have c:IsCoprime X (B*p):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul];exact mul_ne_zero b f)
  have d:(X:K[X])^i∣X^j:=c.pow_left.dvd_of_dvd_mul_left
   ⟨A,by rw[mul_right_comm B,mul_assoc B];exact e⟩
  have s:=natDegree_le_of_dvd d (pow_ne_zero _ X_ne_zero)
  simpa using s
omit [CharP K 2] in
lemma exP {v:E} {i:ℕ} (a:high i v) (j:ℕ):high (j+i) (ξ^j*v):=by
  rw[←map_pow];exact(high.auu j).mul a
omit [CharP K 2] in
lemma fQe {p:K[X]} (b:p≠0) {i j:ℕ}
  (a:high i (ξ^j*ρ (φ p))):i+p.natDegree≤ j:=by
  have h:=exP a p.natDegree
  rw[mul_left_comm,ceQ,←cvE p le_rfl] at h
  exact(Nat.add_comm i _).trans_le (bound (aW6 _ b) h)
end
section
open ufD
variable {q:agW} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
omit [CharP K 2] in
lemma raw {P r B:K[X]} {u v:E} {m n i j k:ℕ}
  (c:P≠0) (d:r≠0)
  (e:φ P*φ r^m=φ B^n*v) (x:ξ^i*u=ξ^j*ρ v)
  (h:high k u):P.natDegree+m*r.natDegree+i+k≤j+n*B.natDegree:=by
  have b:=basic (B^n) le_rfl
  have h:=b.mul (exP h i)
  rw[zero_add,x,mul_mul_mul_comm,←pow_add,←map_mul,map_pow,←e,←map_pow φ r m,←map_mul φ P] at h
  have t:=fQe (mul_ne_zero c (pow_ne_zero _ d)) h
  rw[natDegree_mul c (pow_ne_zero _ d),natDegree_pow,natDegree_pow] at t
  omega
include a in
/-- The two coordinates lose different powers of the denominator upon cancellation. -/
lemma bbW {i:Fin 2} {d g t c:ℕ}
  (m:d+c=q.D)
  (e:g+2*(q.M-24*i.val)*b+4*i.val*jWt w H δ+t ≤
   full q z+8*i.val+2*(q.M-32*i.val)*d):
  g+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+t≤
    2*q.L+12*q.D+4*z+8:=by
  have h:=(a.aKA 0 0).2.2.1
  obtain⟨u,f,n,s,r,x,l,o⟩:=a
  rw[f] at h
  rw[f,jWt] at e
  have j:=i.isLt
  generalize i.val=k at e j ⊢
  interval_cases k<;>norm_num at e ⊢<;> omega
include N a v in
lemma Di {P B:K[X]} {c n:ℕ} (l:m.natDegree≤ w)
  (t:r≠0) (g:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2)
  (j:φ P*φ r^(2*(q.M-24*i.val))=φ B^(2*(q.M-32*i.val))*
     tri (q.family h f r m) y (uiC h f d y) u i)
  (k:high n (awT (upper q w H z δ r m h' f') u (aul w y)
   (V(aul w y) (R51 h' f')) (uiC h' f' d (aul w y)) i))
  (s:P≠0):
  P.natDegree+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+n≤
    2*q.L+12*q.D+4*z+8:=by
  have e:=transfer N a v l g.le u y dy i
  rw[←pow_mul'] at e
  have o:=raw s t j e k
  rw[g] at o
  exact bbW a (i:=i) bd o
end
section
omit [CharP K 2] in
lemma eDi {P B:K[X]} {z:E} {m:ℕ} (e:φ P=φ B^m*z) (k:ℕ):
  φ ((reflect B.natDegree B)^m)*(ξ^k*ρ z)=ξ^(k+m*B.natDegree)*ρ (φ P):=by
  rw[map_pow,cvE B le_rfl,←ceQ,mul_pow,←pow_mul',pow_add,e,map_mul,map_pow]
  ring
omit [CharP K 2] in
lemma hUc {P B:K[X]} {z:E} {k:ℕ}
  (e:φ P=φ B*z) (a:B≠0) (cap:P.natDegree≤ k+B.natDegree):
  high 0 (aul k z):=by
  have b:=eDi (m:=1) (by rw[pow_one];exact e:φ P=φ B^1*z) k
  rw[one_mul,pow_one] at b
  unfold aul
  apply high.cancel (aW6 _ a)
  rw[b]
  exact basic _ cap
omit [CharP K 2] in
lemma hJJ {P B:K[X]} {z u:E} {m k:ℕ}
  (e:φ P=φ B^m*z) (f:B≠0) (g:P≠0)
  (x:u=ξ^k*ρ z) (a:high 0 u):
  P.natDegree≤ k+m*B.natDegree ∧
  high (k+m*B.natDegree-P.natDegree) u ∧
  ¬high (k+m*B.natDegree-P.natDegree+1) u:=by
  have b:=eDi e k
  rw[←x] at b
  have d (i:ℕ) (h:high i u):i+P.natDegree≤ k+m*B.natDegree:=by
   have t:=(high.basic ((reflect B.natDegree B)^m)).mul h
   rw[zero_add,b] at t
   exact fQe g t
  have c:=d 0 a
  rw[zero_add] at c
  refine⟨c,?_,fun h=>by have:=d _ h;omega⟩
  apply high.cancel (b:=(reflect B.natDegree B)^m)
   (by rw[eval_pow];exact pow_ne_zero m (aW6 B f))
  rw[b]
  have n:=exP (basic P le_rfl) (k+m*B.natDegree-P.natDegree)
  rw[Nat.add_zero,←mul_assoc,←pow_add,Nat.sub_add_cancel c] at n
  exact n
end
section
open ufD
variable {q:agW} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def bH1 (q:agW) (z:ℕ):=2*q.L+12*q.D+4*z+8
def bI0 (q:agW) (c S T:ℕ) (i:Fin 2):=4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+2*(S-4*i.val*T)
def djm (F:Box K M) (c b:BiPoly K) (d:Om E) (u:M) (x:E) (S T:ℕ):=
  ∀i:Fin 2,high (2*(S-4*i.val*T))
   (awT F u x (V(x) (R51 c b)) (uiC c b d x) i)
include N a v in
lemma iY1 {B g j:K[X]} {c S T:ℕ} (x:m.natDegree≤ w)
  (C:r≠0) (A:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (l:q.constraints h f r m B g j y (uiC h f d y) u)
  (t:djm (upper q w H z δ r m h' f') h' f' d u (aul w y) S T):
  q.bNT (bH1 q z) (bI0 q c S T) h f r m B g j y (uiC h f d y) u:=by
  have k (i:Fin 2) (T':K[X])
   (ic:b0w r B T' (q.M-24*i.val) (q.M-32*i.val)
      (tri (q.family h f r m) y (uiC h f d y) u i)):
   awv r B T' (q.M-24*i.val) (q.M-32*i.val) (bH1 q z) (bI0 q c S T i)
      (tri (q.family h f r m) y (uiC h f d y) u i):=by
   obtain⟨G,o,n⟩:=ic
   refine⟨G,?_,o,n⟩
   intro s
   have e:=Di N a v x C A bd u y dy i n (t i) s
   simpa only[bI0,bH1,add_assoc] using e
  exact⟨k 0 g l.1,k 1 j l.2⟩
end
end ug1
end
section
local notation (priority:= high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace ug1
open ufD
open SV
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => awl K L
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:agW} {w H b z δ:ℕ} {r m B:K[X]} {h f:BiPoly K} {h' f':BiPoly L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def u7E (h f:BiPoly K) (y:E) (b:Om EL):=
  eval₂RingHom ψ (σ y) (f.map μ)=eval₂RingHom ψ (σ y) (h.map μ)*b.d1 (σ y)
include N NL a v in
lemma fSS {T₀ e:K[X]} {c S T k:ℕ} (P:0< k)
  {t:K[X]} (tb:t∣B) (tn:t≠0) (M:t.natDegree=z)
  (tt:aQ6 d h f r m B y q.D q.ws q.R q.W)
  (Q:m.natDegree≤ w) (x:r≠0) (G:B≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (dy:u7E h f y dL)
  (n₀:T₀≠0) (n₁:e≠0)
  (g:IsCoprime T₀ (r*t)) (j:IsCoprime e (r*t))
  (I:bH1 q z<2*T₀.natDegree+bI0 q c S T 0+136*z)
  (J:bH1 q z<2*(k+e.natDegree)+bI0 q c S T 1+136*z)
  (U:Submodule L (q.space L))
  (C:∀u∈U,q.u3f (μ t) u)
  (i:∀a∈U,q.eB4 (h.map μ) (f.map μ) (μ r) (μ m) (μ T₀) (μ e)
    (σ y) (uiC (h.map μ) (f.map μ) dL (σ y)) a)
  (O:∀u∈U,djm (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u (aul w (σ y)) S T):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.bPR (K:=K) U
  (∀a:V,F.out y z a.val=0)/\paid k (fun a:V=>F.four y a.val):=by
  have o: ∀u∈q.bPR U,q.bNT (bH1 q z) (bI0 q c S T)
    h f r m B (T₀*t^68) (e*t^68) y (uiC h f d y) u:=by
   apply agW.mgJ _ _ _ _ _ _ _ _ _ _ _ _ x U
   obtain⟨tl⟩:=tt.lMV N NL
   intro u A
   rw[hyT N NL]
   refine iY1 NL a v (natDegree_map_le.trans Q) (Polynomial.map_ne_zero x) ?_ ?_ u _ dy ?_ (O u A)
   ·change (r.map ι).natDegree=b
    rw[natDegree_map,rd]
   ·change (B.map ι).natDegree+c=q.D
    rw[natDegree_map,bd]
   simp only[map_mul,map_pow]
   have l:μ r≠0:=Polynomial.map_ne_zero x
   have s:μ t∣μ B:=map_dvd μ tb
   exact agW.lrJ tl s l (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero n₁)
    (by rw[←map_mul];exact g.map μ) (by rw[←map_mul];exact j.map μ)
    u (C u A) (i u A)
  have n:=pow_ne_zero 68 tn
  refine⟨fun u=>(o _ u.property).1.vanish G ?_,
    awv.pay x G (mul_ne_zero n₁ n) P ?_ (fun u=>(o _ u.property).2)⟩
  ·rw[natDegree_mul n₀ n,natDegree_pow,M];omega
  ·rw[natDegree_mul n₁ n,natDegree_pow,M];omega

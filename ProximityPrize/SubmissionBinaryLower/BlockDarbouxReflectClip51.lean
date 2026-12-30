import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
set_option Elab.async false
set_option linter.all false
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
namespace ufD
open Grove Module
section
local notation "V("y")" => eval₂RingHom φ y
omit [CharP K 2] in
private theorem GSC {E':Type*} [CommRing E'] (f:K[X]→+*E') (y:E')
    (r μ:K[X]) (n w:ℕ) (A:Nd K):
    eval₂RingHom f y (CUM r μ n w A)=
    ∑ l∈Finset.range (n+1),f (A.coeff (2*l))*(f r)^(2*(w-l))*(y+f μ)^(2*l):=by
  simp only [CUM,LinearMap.coe_mk,AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _=>?_
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_add]
  simp only [Polynomial.coe_eval₂RingHom,eval₂_C,eval₂_X]
variable {h f:Nd K} {r μ b:K[X]} {y:FractionRing K[X]} {D ws R W:ℕ}
variable (u:B4x d h f r μ b y D ws R W)
include u in
theorem B4x.clear78 (n M j k L i:ℕ) (A:Nd K) (hi:i≤j)
  {t:K[X]} (tb:t∣b)
  (ec:t^4∣u.e) (gc:t^12∣u.g) (extra:ℕ) (eb:extra≤2*k+6*(j-i))
  (pd:∀l≤n,t^(2*(68-(n-l+extra)))∣A.coeff (2*l))
  (KX:X7 D ws R W n M j k L A):
  ∃ G:K[X],t^(2*68)∣G∧
   φ G*(φ r)^(2*(M-6*i))=(φ b)^(2*(M-8*i))*V(y) (CUM r μ n (M-6*j-2*k) A)*
    V(y) (R51 h f)^k*(uiC h f d y)^(j-i):=by
 let T:=fun l:ℕ=>A.coeff (2*l)*u.a^(2*l)*b^(2*(M-l-3*k-8*j))*u.e^k*u.g^(j-i)
 refine ⟨∑ l∈Finset.range (n+1),T l,?_,?_⟩
 ·refine Finset.dvd_sum ?_
  intro l hl
  have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have m:=KX.1
  have o:2*68≤2*(68-(n-l+extra))+2*(M-l-3*k-8*j)+4*k+12*(j-i):=by omega
  apply (pow_dvd_pow t o).trans
  rw[pow_add,pow_add,pow_add]
  have ek:t^(4*k)∣u.e^k:=by rw[pow_mul];exact pow_dvd_pow_of_dvd ec _
  have gk:t^(12*(j-i))∣u.g^(j-i):=by rw[pow_mul];exact pow_dvd_pow_of_dvd gc _
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
   (dvd_mul_of_dvd_left (pd l le) _) (pow_dvd_pow_of_dvd tb _)) ek) gk
 ·rw [map_sum,Finset.sum_mul,GSC,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  dsimp only [T]
  rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
  have m:=KX.1
  have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have JgN:2*(M-6*i)=2*l+4*k+12*(j-i)+2*(M-6*j-2*k-l):=by omega
  have I6l:2*(M-8*i)=2*l+6*k+16*(j-i)+2*(M-l-3*k-8*j):=by omega
  rw[JgN,I6l]
  simp only[pow_add]
  calc
   _=φ (A.coeff (2*l))*(φ r)^(2*(M-6*j-2*k-l))*(φ b)^(2*(M-l-3*k-8*j))*
      (φ r*φ u.a)^(2*l)*((φ r)^4*φ u.e)^k*((φ r)^12*φ u.g)^(j-i):=by
     simp only[mul_pow,←pow_mul];ring
   _=_:=by
    have eee:=B4x.er u
    have eww:=B4x.gw u
    have eqq:=u.ae
    rw[eqq,eee,eww]
    simp only[mul_pow,←pow_mul]
    ring
end
namespace AkP
local notation "V("y")" => eval₂RingHom φ y
private def K2 (j:Fin 3) (k:Fin 2):ℕ:=
 if j=0 then 8 else if j=1 then (if k=0 then 4 else 3) else 0
private def CWl (j:Fin 3) (k:Fin 2):ℕ:=(if j=2 then 48 else 0)+2*k.val
private def K3 (j:Fin 3) (k:Fin 2):ℕ:=
 if j=2 then (if k=0 then 7 else 4) else if j=1 then (if k=0 then 35 else 33) else 60
def u3f (q:AkP) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2),
 q.n j k+K2 j k+3*k.val+8*(4*j.val)<=q.M/\
 ∀l≤q.n j k,t^(2*(68-(q.n j k+K2 j k-l+CWl j k)))∣(q.base j k a).coeff (2*l)
theorem Lp8 (q:AkP) {t:K[X]} (tn:t≠0)
   (mm:q.M=70) (ce:q.B43<=124) (mc:q.col 1<=69) (pc:q.col 2<=14):
   Bc2 K (6922*t.natDegree) (q.u3f t):=by
 let cost (j:Fin 3) (k:Fin 2) (l:ℕ):=68-(l+K2 j k+CWl j k)
 let test (j:Fin 3) (k:Fin 2) (l:ℕ) (a:q.space K):Prop:=
    t^(2*cost j k l)∣(q.base j k a).coeff (2*(q.n j k-l))
 have coltest (j:Fin 3) (k:Fin 2) (l:ℕ):Bc2 K (cost j k l*t.natDegree) (test j k l):=by
  let A:q.space K→ₗ[K] K[X]:={
   toFun:=fun a=>(q.base j k a).coeff (2*(q.n j k-l))
   map_add':=by intros;rw[map_add,coeff_add]
   map_smul':=by intros;rw[RingHom.id_apply,map_smul,AddMonoidAlgebra.coeff_smul_apply]}
  refine RfU A ?_ tn (cost j k l)
  intro u
  change ((q.base j k u).coeff _).derivative=0
  rw[<-ATa,q.LPv,coeff_zero]
 let AAO (j:Fin 3) (k:Fin 2):=∑l∈Finset.range (K3 j k),cost j k l
 have per (j:Fin 3) (k:Fin 2):Bc2 K (AAO j k*t.natDegree)
    (fun a=>∀l∈Finset.range (K3 j k),test j k l a):=by
   unfold AAO
   rw[Finset.sum_mul]
   exact Bc2.all _ fun l _=>coltest j k l
 have all:=Bc2.all (n:=fun j=>∑k:Fin 2,AAO j k*t.natDegree)
   (p:=fun j a=>∀k∈(Finset.univ:Finset (Fin 2)),∀l∈Finset.range (K3 j k),test j k l a)
   Finset.univ fun j _=>Bc2.all _ fun k _=>per j k
 simp only [<-Finset.sum_mul] at all
 have total:(∑j:Fin 3,∑k:Fin 2,AAO j k)=6922:=by
   simp only[Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
   decide
 rw[total] at all
 refine all.map ?_
 intro a ha j k
 have tail:q.n j k+K2 j k+3*k.val+8*(4*j.val)<=q.M/\
    (q.n j k<K3 j k \/68<=K3 j k+K2 j k):=by
   have den:=q.den j k
   unfold B43 col at ce
   unfold col at mc pc
   fin_cases j<;>fin_cases k<;>norm_num[K3,K2] at den ⊢<;>omega
 refine ⟨tail.1,?_⟩
 intro l hl
 by_cases sm:q.n j k-l<K3 j k
 .have e:=ha j (Finset.mem_univ _) k (Finset.mem_univ _) _ (Finset.mem_range.mpr sm)
  unfold test cost at e
  rw[Nat.sub_sub_self hl,show q.n j k-l+K2 j k=q.n j k+K2 j k-l by omega] at e
  exact e
 rw[Nat.sub_eq_zero_of_le (show 68<=q.n j k+K2 j k-l+CWl j k by omega),mul_zero,pow_zero]
 exact one_dvd _
variable {q:AkP} {r b t:K[X]} {i:ℕ}
variable {h f:Nd K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:B4x d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K) (tb:t∣b) (ec:t^4∣u.e) (gc:t^12∣u.g) (pd:q.u3f t a)
include u tb ec gc pd in
private theorem K4 (j:Fin 3) (k:Fin 2) (hi:i<=j.val) (ok:i=0∨j=1):
  q.Bounded r b t i (V(y) (q.OJ r μ j k a)*V(y) (R51 h f)^k.val*(uiC h f d y)^(4*(j.val-i))):=by
 have zero (l:ℕ) (hl:q.n j k<l):(q.base j k a).coeff (2*l)=0:=
   coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q.LJk j k a) (by omega))
 have ext (w:ℕ):CUM r μ (q.n j k+K2 j k) w (q.base j k a)=
     CUM r μ (q.n j k) w (q.base j k a):=by
   simp only[CUM,LinearMap.coe_mk,AddHom.coe_mk]
   symm
   refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
   intro l _ hl
   rw[zero l (by rw[Finset.mem_range] at hl;omega),map_zero,zero_mul,zero_mul]
 have pr:X7 q.D q.ws q.R q.W (q.n j k+K2 j k) q.M (4*j.val) k.val q.L (q.base j k a):=by
   refine ⟨(pd j k).1,?_⟩
   intro l _ nz
   exact (q.LG6 j k a).2 _ (le_of_not_gt fun h=>nz (zero l h)) nz
 have eb:CWl j k≤2*k.val+6*(4*j.val-4*i):=by
   unfold CWl;split<;>omega
 have hh:=u.clear78 _ _ (4*j.val) k.val _ (4*i) _ (by omega) tb ec gc _ eb (by
   intro l _
   by_cases hl:l<=q.n j k
   .exact (pd j k).2 _ hl
   rw[zero l (by omega)]
   exact dvd_zero _) pr
 rw[ext,show 6*(4*j.val)=24*j.val by ring,show 6*(4*i)=24*i by ring,show 8*(4*i)=32*i by ring,
    show 4*j.val-4*i=4*(j.val-i) by omega] at hh
 simpa only [Bounded,OJ,LinearMap.comp_apply,mul_assoc] using hh
include u tb ec gc pd in
private theorem K5 (j:Fin 3) (hi:i<=j.val) (ok:i=0∨j=1):
  q.Bounded r b t i (V(y) (q.DEF h f r μ j a)*(uiC h f d y)^(4*(j.val-i))):=by
  have e:=(K4 u a tb ec gc pd j 0 hi ok).add (K4 u a tb ec gc pd j 1 hi ok)
  change q.Bounded r b t i
   (V(y) (q.OJ r μ j 0 a+R51 h f*q.OJ r μ j 1 a)*(uiC h f d y)^(4*(j.val-i)))
  rw[map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e
private theorem K8 (q:AkP) {h f:Nd K} {r μ b:K[X]} {y:E}
  (u:B4x d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (ec:t^4∣u.e) (gc:t^12∣u.g) (pd:q.u3f t a):
  q.Bounded r b t 0 ((q.family h f r μ).out y (uiC h f d y) a):=by
 have ha68 (j:Fin 3):=K5 (q:=q) u a tb ec gc pd j (Nat.zero_le _) (.inl rfl)
 have e:=((ha68 1).add (ha68 0)).add (ha68 2)
 simpa only [uoK.out,AkP.family,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,
   Nat.sub_zero,mul_zero,mul_one,pow_zero,mul_one] using e
private theorem K7 (q:AkP) {h f:Nd K} {r μ b:K[X]} {y:E}
  (u:B4x d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (ec:t^4∣u.e) (gc:t^12∣u.g) (pd:q.u3f t a):
  q.Bounded r b t 1 ((q.family h f r μ).four y a):=by
 have e:=K5 (q:=q) u a tb ec gc pd 1 (i:=1) le_rfl (.inr rfl)
 simpa only [uoK.four,AkP.family,Fin.val_one,Nat.sub_self,mul_zero,pow_zero,mul_one] using e
variable {m tP At8:K[X]}
theorem Rqa [IsAlgClosed K] (tt:B4x d h f r m b y q.D q.ws q.R q.W)
  {t:K[X]} (tb:t∣b) (ec:t^4∣tt.e) (gc:t^12∣tt.g) (rn:r≠0)
  (n₀:tP≠0) (LG:At8≠0)
  (AF5:IsCoprime tP (r*t)) (c₁:IsCoprime At8 (r*t))
  (a:q.space K) (pd:q.u3f t a)
  (K6:q.LXY h f r m tP At8 y (uiC h f d y) a):
  q.constraints h f r m b (tP*t^68) (At8*t^68) y (uiC h f d y) a:=by
  have combine {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (WU:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*68)∣G) (hh:Err T v):
    FF9 r b (T*t^68) mr mb v:=by
   obtain ⟨F,dF,eF⟩:=RWH tn WU.of_mul_right_left eq hh
   have gr:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=eF.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn)) gr)
   subst F
   refine ⟨G,?_,eq⟩
   rw[mul_pow,<-pow_mul,show 68*2=2*68 by decide]
   exact (show IsCoprime (T^2) (t^(2*68)) from WU.of_mul_right_right.pow).mul_dvd dF g
  obtain ⟨G,gd,eg⟩:=q.K8 tt a tb ec gc pd
  obtain ⟨J,jd,ej⟩:=q.K7 tt a tb ec gc pd
  exact ⟨combine n₀ AF5 eg gd K6.1,combine LG c₁ ej jd K6.2⟩
end AkP
end ufD
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
section
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open ucD Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
section
open ufD
variable {q:AkP} {w H b z δ:ℕ} {r m:K[X]} {h' f':Nd K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
theorem IfR (md:m.natDegree<=w) (rd:r.natDegree<=b)
  (u:q.space K) (j:Fin 3) (y:E):
  (ξ^jWt w H δ)^(4*j.val)*row (core q w H z δ r m) u (BO8 w y)
   (V(BO8 w y) (R51 h' f')) j=
  ξ^full q z*ρ (V(y) (q.DEF h f r m j u)):=by
  have e (k:Fin 2):
   ξ^(AAO q w H z δ j k)*(ξ^jWt w H δ)^(4*j.val)*(ξ^(H+δ+w))^k.val=ξ^full q z:=by
   rw[<-pow_mul',<-pow_mul',<-pow_add,<-pow_add]
   exact congrArg (fun n=>ξ^n) (a.Aa9 j k).1
  have z0:=e 0;have z1:=e 1
  simp only[Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at z0 z1
  simp only[row,a.read md rd,v.BtL N,AkP.DEF,LinearMap.coe_mk,AddHom.coe_mk,
   map_add,map_mul]
  linear_combination ρ (V(y) (q.OJ r m j 0 u))*z0+
   ρ (V(y) (q.OJ r m j 1 u))*ρ (V(y) (R51 h f))*z1
def tri (F:uoK K M) (y z:E) (u:M):Fin 2->E:=
 ![F.out y z u,F.four y u]
include N a v in
theorem Oop (md:m.natDegree<=w) (rd:r.natDegree<=b)
  (u:q.space K) (y:E) (ABn:E) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*A4W (core q w H z δ r m) u (BO8 w y)
   (V(BO8 w y) (R51 h' f')) (ξ^jWt w H δ*ρ ABn) i=
  ξ^full q z*ρ (tri (q.family h f r m) y ABn u i):=by
  have AVr:=IfR N a v md rd u 0 y
  have AZK:=IfR N a v md rd u 1 y
  have Ahd:=IfR N a v md rd u 2 y
  simp only[Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl] at AVr AZK Ahd
  fin_cases i<;>simp[A4W,tri,uoK.out,uoK.four,AkP.family,-Polynomial.coe_eval₂RingHom]
  .linear_combination AVr+(ρ ABn)^4*AZK+(ρ ABn)^8*Ahd
  .exact AZK
end
section
open ufD
variable {q:AkP} {w H b z δ:ℕ} {r m:K[X]} {h' f':Nd K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
theorem transfer (md:m.natDegree<=w) (rd:r.natDegree<=b)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*A4W (upper q w H z δ r m h' f') u (BO8 w y)
   (V(BO8 w y) (R51 h' f')) (uiC h' f' d (BO8 w y)) i=
  ξ^(full q z+8*i.val)*ρ (tri (q.family h f r m) y (uiC h f d y) u i):=by
  have e:=v.Egg N y dy
  rw[<-map_mul,<-eq_sub_iff_add_eq,CharTwo.sub_eq_add] at e
  rw[upper,RiQ,e,LLG]
  rw[<-show jWt w H δ=3*(H+δ)+w-2 from rfl]
  rw[mul_left_comm,Oop N a v md rd]
  rw[pow_add];ring
end
section
omit [CharP K 2] in
theorem basic (P:K[X]) {m:ℕ} (e:P.natDegree<=m):
  high 0 (ξ^m*ρ (φ P)):=by
  rw[FID,<-FnO P e];exact high.basic _
omit [CharP K 2] in
theorem CWt (P:K[X]) (n:P≠0):(reflect P.natDegree P).eval 0≠0:=by
  rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr n
omit [CharP K 2] in
theorem bound {p:K[X]} (pn:p.eval 0≠0) {i j:ℕ} (a:high i (ξ^j*φ p)):i<=j:=by
  obtain ⟨A,B,Bn,k⟩:=a
  rw[<-map_pow,<-map_mul,<-map_mul] at k
  have e:=IsFractionRing.injective K[X] E k
  have c:IsCoprime X (B*p):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul];exact mul_ne_zero Bn pn)
  have d:(X:K[X])^i∣X^j:=c.pow_left.dvd_of_dvd_mul_left
   ⟨A,by rw[mul_right_comm B,mul_assoc B];exact e⟩
  have s:=natDegree_le_of_dvd d (pow_ne_zero _ X_ne_zero)
  simpa using s
omit [CharP K 2] in
theorem Ihv {v:E} {i:ℕ} (a:high i v) (j:ℕ):high (j+i) (ξ^j*v):=by
  rw[<-map_pow];exact (high.ApB j).mul a
omit [CharP K 2] in
theorem LIG {p:K[X]} (pn:p≠0) {i j:ℕ}
  (a:high i (ξ^j*ρ (φ p))):i+p.natDegree<=j:=by
  have h:=Ihv a p.natDegree
  rw[mul_left_comm,FID,<-FnO p le_rfl] at h
  exact (Nat.add_comm i _).trans_le (bound (CWt _ pn) h)
end
section
open ufD
variable {q:AkP} {w H b z δ:ℕ} {r m:K[X]} {h' f':Nd K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
omit [CharP K 2] in
theorem raw {P r B:K[X]} {u v:E} {m n i j k:ℕ}
  (pn:P≠0) (rn:r≠0)
  (e:φ P*φ r^m=φ B^n*v) (x:ξ^i*u=ξ^j*ρ v)
  (h:high k u):P.natDegree+m*r.natDegree+i+k<=j+n*B.natDegree:=by
  have b:=basic (B^n) le_rfl
  have h:=b.mul (Ihv h i)
  rw[zero_add,x,mul_mul_mul_comm,<-pow_add,<-map_mul,map_pow,<-e,<-map_pow φ r m,<-map_mul φ P] at h
  have t:=LIG (mul_ne_zero pn (pow_ne_zero _ rn)) h
  rw[natDegree_mul pn (pow_ne_zero _ rn),natDegree_pow,natDegree_pow] at t
  omega
include a in
theorem B3F {i:Fin 2} {d g t c:ℕ}
  (cd:d+c=q.D)
  (e:g+2*(q.M-24*i.val)*b+4*i.val*jWt w H δ+t<=
   full q z+8*i.val+2*(q.M-32*i.val)*d):
  g+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+t<=
    2*q.L+12*q.D+4*z+8:=by
  have eq:=(a.Aa9 0 0).2.2.1
  obtain ⟨wt,me,de,ws,wr,wv,bw,ev⟩:=a
  rw[me] at eq
  rw[me,jWt] at e
  have hi:=i.isLt
  generalize i.val=k at e hi ⊢
  interval_cases k<;>norm_num at e ⊢<;>omega
include N a v in
theorem XC {P B:K[X]} {c n:ℕ} (md:m.natDegree<=w)
  (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2)
  (eq:φ P*φ r^(2*(q.M-24*i.val))=φ B^(2*(q.M-32*i.val))*
     tri (q.family h f r m) y (uiC h f d y) u i)
  (hi:high n (A4W (upper q w H z δ r m h' f') u (BO8 w y)
   (V(BO8 w y) (R51 h' f')) (uiC h' f' d (BO8 w y)) i))
  (pn:P≠0):
  P.natDegree+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+n<=
    2*q.L+12*q.D+4*z+8:=by
  have e:=transfer N a v md rd.le u y dy i
  rw[<-pow_mul'] at e
  have o:=raw pn rn eq e hi
  rw[rd] at o
  exact B3F a (i:=i) bd o
end
section
omit [CharP K 2] in
theorem Im3 {P B:K[X]} {z:E} {m:ℕ} (e:φ P=φ B^m*z) (k:ℕ):
  φ ((reflect B.natDegree B)^m)*(ξ^k*ρ z)=ξ^(k+m*B.natDegree)*ρ (φ P):=by
  rw[map_pow,FnO B le_rfl,<-FID,mul_pow,<-pow_mul',pow_add,e,map_mul,map_pow]
  ring
omit [CharP K 2] in
theorem M6m {P B:K[X]} {z:E} {k:ℕ}
  (e:φ P=φ B*z) (bn:B≠0) (Kw:P.natDegree<=k+B.natDegree):
  high 0 (BO8 k z):=by
  have b:=Im3 (m:=1) (by rw[pow_one];exact e:φ P=φ B^1*z) k
  rw[one_mul,pow_one] at b
  unfold BO8
  apply high.cancel (CWt _ bn)
  rw[b]
  exact basic _ Kw
omit [CharP K 2] in
theorem Mxr {P B:K[X]} {z u:E} {m k:ℕ}
  (e:φ P=φ B^m*z) (bn:B≠0) (pn:P≠0)
  (x:u=ξ^k*ρ z) (reg:high 0 u):
  P.natDegree<=k+m*B.natDegree/\
  high (k+m*B.natDegree-P.natDegree) u/\
  ¬high (k+m*B.natDegree-P.natDegree+1) u:=by
  have b:=Im3 e k
  rw[<-x] at b
  have d (i:ℕ) (h:high i u):i+P.natDegree<=k+m*B.natDegree:=by
   have t:=(high.basic ((reflect B.natDegree B)^m)).mul h
   rw[zero_add,b] at t
   exact LIG pn t
  have c:=d 0 reg
  rw[zero_add] at c
  refine ⟨c,?_,fun h=>by have:=d _ h;omega⟩
  apply high.cancel (b:=(reflect B.natDegree B)^m)
   (by rw[eval_pow];exact pow_ne_zero m (CWt B bn))
  rw[b]
  have n:=Ihv (basic P le_rfl) (k+m*B.natDegree-P.natDegree)
  rw[Nat.add_zero,<-mul_assoc,<-pow_add,Nat.sub_add_cancel c] at n
  exact n
end
section
open ufD
variable {q:AkP} {w H b z δ:ℕ} {r m:K[X]} {h' f':Nd K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def EIC (q:AkP) (z:ℕ):=2*q.L+12*q.D+4*z+8
def D2p (q:AkP) (c S T:ℕ) (i:Fin 2):=4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+2*(S-4*i.val*T)
def G3U (F:Box K M) (h' f':Nd K) (d:AEP E) (u:M) (x:E) (S T:ℕ):=
  ∀i:Fin 2,high (2*(S-4*i.val*T))
   (A4W F u x (V(x) (R51 h' f')) (uiC h' f' d x) i)
include N a v in
theorem OuM {B AmG BXT:K[X]} {c S T:ℕ} (md:m.natDegree<=w)
  (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (fc:q.constraints h f r m B AmG BXT y (uiC h f d y) u)
  (hi:G3U (upper q w H z δ r m h' f') h' f' d u (BO8 w y) S T):
  q.EVl (EIC q z) (D2p q c S T) h f r m B AmG BXT y (uiC h f d y) u:=by
  have step (i:Fin 2) (T':K[X])
   (ic:FF9 r B T' (q.M-24*i.val) (q.M-32*i.val)
      (tri (q.family h f r m) y (uiC h f d y) u i)):
   BVJ r B T' (q.M-24*i.val) (q.M-32*i.val) (EIC q z) (D2p q c S T i)
      (tri (q.family h f r m) y (uiC h f d y) u i):=by
   obtain ⟨G,gd,ge⟩:=ic
   refine ⟨G,?_,gd,ge⟩
   intro gn
   have e:=XC N a v md rn rd bd u y dy i ge (hi i) gn
   simpa only [D2p,EIC,add_assoc] using e
  exact ⟨step 0 AmG fc.1,step 1 BXT fc.2⟩
end
end ug1
end
section
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace ug1
open ufD
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => BU8 K L
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:AkP} {w H b z δ:ℕ} {r m B:K[X]} {h f:Nd K} {h' f':Nd L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def u7E (h f:Nd K) (y:E) (dL:AEP EL):=
  eval₂RingHom ψ (σ y) (f.map μ)=eval₂RingHom ψ (σ y) (h.map μ)*dL.d1 (σ y)
include N NL a v in
theorem LJu {tP At8:K[X]} {c S T k:ℕ} (kp:0<k)
  {t:K[X]} (tb:t∣B) (tn:t≠0) (tz:t.natDegree=z)
  (tt:B4x d h f r m B y q.D q.ws q.R q.W) (ec:t^4∣tt.e) (gc:t^12∣tt.g)
  (md:m.natDegree<=w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (dy:u7E h f y dL)
  (n₀:tP≠0) (LG:At8≠0)
  (AF5:IsCoprime tP (r*t)) (c₁:IsCoprime At8 (r*t))
  (p₀:EIC q z<2*tP.natDegree+D2p q c S T 0+136*z)
  (AlY:EIC q z<2*(k+At8.natDegree)+D2p q c S T 1+136*z)
  (U:Submodule L (q.space L))
  (pad:∀u∈U,q.u3f (μ t) u)
  (ok:∀a∈U,q.LXY (h.map μ) (f.map μ) (μ r) (μ m) (μ tP) (μ At8)
    (σ y) (uiC (h.map μ) (f.map μ) dL (σ y)) a)
  (hi:∀u∈U,G3U (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u (BO8 w (σ y)) S T):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.EXm (K:=K) U
  (∀a:V,F.out y z a.val=0)/\RA k (fun a:V=>F.four y a.val):=by
  have sub:∀u∈q.EXm U,q.EVl (EIC q z) (D2p q c S T)
    h f r m B (tP*t^68) (At8*t^68) y (uiC h f d y) u:=by
   apply AkP.Sfi _ _ _ _ _ _ _ _ _ _ _ _ rn U
   obtain ⟨tl,ec₁,gc₁⟩:=tt.uCB7 N NL ec gc
   intro u hu
   rw[MpY N NL]
   refine OuM NL a v (natDegree_map_le.trans md) (Polynomial.map_ne_zero rn) ?_ ?_ u _ dy ?_ (hi u hu)
   .change (r.map ι).natDegree=b
    rw[natDegree_map,rd]
   .change (B.map ι).natDegree+c=q.D
    rw[natDegree_map,bd]
   simp only[map_mul,map_pow]
   have AE9:μ r≠0:=Polynomial.map_ne_zero rn
   have BCK:μ t∣μ B:=map_dvd μ tb
   exact AkP.Rqa tl BCK ec₁ gc₁ AE9 (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero LG)
    (by rw[<-map_mul];exact AF5.map μ) (by rw[<-map_mul];exact c₁.map μ)
    u (pad u hu) (ok u hu)
  have n:=pow_ne_zero 68 tn
  refine ⟨fun u=>(sub _ u.property).1.Adi bn ?_,
    BVJ.KX rn bn (mul_ne_zero LG n) kp ?_ (fun u=>(sub _ u.property).2)⟩
  .rw[natDegree_mul n₀ n,natDegree_pow,tz];omega
  .rw[natDegree_mul LG n,natDegree_pow,tz];omega

import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
set_option Elab.async false

set_option linter.all false

section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
namespace Move51
open Grove Module
namespace Layout
local notation "V("y")" => eval₂RingHom φ y

/-- Unused denominator orders in the first two rows of the layout. -/
private def spare68 (j:Fin 3) (k:Fin 2):ℕ:=
 if j=0 then 8 else if j=1 then (if k=0 then 4 else 3) else 0
private def height68 (j:Fin 3) (k:Fin 2):ℕ:=
 if j=2 then (if k=0 then 7 else 4) else if j=1 then (if k=0 then 35 else 33) else 42

/-- Extend the summation by zero coefficients before using the existing
    clearing lemma. The extra orders in the denominator pay for these
    positions without imposing additional vanishing on the source. -/
def Padded68 (q:Layout) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2),
 q.n j k+spare68 j k+3*k.val+8*(4*j.val)≤q.M ∧
 ∀l≤q.n j k,t^(2*(50-(q.n j k+spare68 j k-l)))∣(q.base j k a).coeff (2*l)

theorem pad68 (q:Layout) {t:K[X]} (tn:t≠0)
   (mm:q.M=70) (ce:q.ceiling≤124) (mc:q.col 1≤69) (pc:q.col 2≤14):
   Budget K (4367*t.natDegree) (q.Padded68 t):=by
 let cost (j:Fin 3) (k:Fin 2) (l:ℕ):=50-(l+spare68 j k)
 let test (j:Fin 3) (k:Fin 2) (l:ℕ) (a:q.space K):Prop:=
    t^(2*cost j k l)∣(q.base j k a).coeff (2*(q.n j k-l))
 have coltest (j:Fin 3) (k:Fin 2) (l:ℕ):Budget K (cost j k l*t.natDegree) (test j k l):=by
  let A:q.space K→ₗ[K] K[X]:={
   toFun:=fun a=>(q.base j k a).coeff (2*(q.n j k-l))
   map_add':=by intros;rw[map_add,coeff_add]
   map_smul':=by intros;rw[RingHom.id_apply,map_smul,AddMonoidAlgebra.coeff_smul_apply]}
  refine paidEven60 A ?_ tn (cost j k l)
  intro u
  change ((q.base j k u).coeff _).derivative=0
  rw[←coeff_dXBi,q.base_dx,coeff_zero]
 let bill (j:Fin 3) (k:Fin 2):=∑l∈Finset.range (height68 j k),cost j k l
 have per (j:Fin 3) (k:Fin 2):Budget K (bill j k*t.natDegree)
    (fun a=>∀l∈Finset.range (height68 j k),test j k l a):=by
   unfold bill
   rw[Finset.sum_mul]
   exact Budget.all _ fun l _=>coltest j k l
 have all:=Budget.all (n:=fun j=>∑k:Fin 2,bill j k*t.natDegree)
   (p:=fun j a=>∀k∈(Finset.univ:Finset (Fin 2)),∀l∈Finset.range (height68 j k),test j k l a)
   Finset.univ fun j _=>Budget.all _ fun k _=>per j k
 simp only [←Finset.sum_mul] at all
 have total:(∑j:Fin 3,∑k:Fin 2,bill j k)=4367:=by
   simp only[Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
   decide
 rw[total] at all
 refine all.map ?_
 intro a ha j k
 have tail:q.n j k+spare68 j k+3*k.val+8*(4*j.val)≤q.M ∧
    (q.n j k<height68 j k ∨ 50≤height68 j k+spare68 j k):=by
   have den:=q.den j k
   unfold ceiling col at ce
   unfold col at mc pc
   fin_cases j<;>fin_cases k<;>norm_num[height68,spare68] at den ⊢<;>omega
 refine ⟨tail.1,?_⟩
 intro l hl
 by_cases sm:q.n j k-l<height68 j k
 ·have e:=ha j (Finset.mem_univ _) k (Finset.mem_univ _) _ (Finset.mem_range.mpr sm)
  unfold test cost at e
  rw[Nat.sub_sub_self hl,show q.n j k-l+spare68 j k=q.n j k+spare68 j k-l by omega] at e
  exact e
 rw[Nat.sub_eq_zero_of_le (show 50≤q.n j k+spare68 j k-l by omega),mul_zero,pow_zero]
 exact one_dvd _

variable {q:Layout} {r b t:K[X]} {i:ℕ}
variable {h f:BiPoly K} {μ:K[X]} {y:FractionRing K[X]}
variable (u:Travel51 d h f r μ b y q.D q.ws q.R q.W)
variable (a:q.space K) (tb:t∣b) (pd:q.Padded68 t a)
include u tb pd in
private theorem mono68 (j:Fin 3) (k:Fin 2) (hi:i≤ j.val):
  q.Bounded r b t i (V(y) (q.pol r μ j k a)*V(y) (R51 h f)^k.val*(value51 h f d y)^(4*(j.val-i))):=by
 have zero (l:ℕ) (hl:q.n j k<l):(q.base j k a).coeff (2*l)=0:=
   coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q.base_deg j k a) (by omega))
 have ext (w:ℕ):turn r μ (q.n j k+spare68 j k) w (q.base j k a)=
     turn r μ (q.n j k) w (q.base j k a):=by
   simp only[turn,LinearMap.coe_mk,AddHom.coe_mk]
   symm
   refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
   intro l _ hl
   rw[zero l (by rw[Finset.mem_range] at hl;omega),map_zero,zero_mul,zero_mul]
 have pr:price q.D q.ws q.R q.W (q.n j k+spare68 j k) q.M (4*j.val) k.val q.L (q.base j k a):=by
   refine ⟨(pd j k).1,?_⟩
   intro l _ nz
   exact (q.base_price j k a).2 _ (le_of_not_gt fun h=>nz (zero l h)) nz
 have hh:=u.clear _ _ (4*j.val) k.val _ (4*i) _ (by omega) tb (by
   intro l _
   by_cases hl:l≤q.n j k
   ·exact (pd j k).2 _ hl
   rw[zero l (by omega)]
   exact dvd_zero _) pr
 rw[ext,show 6*(4*j.val)=24*j.val by ring,show 6*(4*i)=24*i by ring,show 8*(4*i)=32*i by ring,
    show 4*j.val-4*i=4*(j.val-i) by omega] at hh
 simpa only [Bounded,pol,LinearMap.comp_apply,mul_assoc] using hh
include u tb pd in
private theorem part68 (j:Fin 3) (hi:i≤ j.val):
  q.Bounded r b t i (V(y) (q.combined h f r μ j a)*(value51 h f d y)^(4*(j.val-i))):=by
  have e:=(mono68 u a tb pd j 0 hi).add (mono68 u a tb pd j 1 hi)
  change q.Bounded r b t i
   (V(y) (q.pol r μ j 0 a+R51 h f*q.pol r μ j 1 a)*(value51 h f d y)^(4*(j.val-i)))
  rw[map_add,map_mul,add_mul,mul_comm (V(y) (R51 h f))]
  simpa only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] using e
private theorem out68 (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (pd:q.Padded68 t a):
  q.Bounded r b t 0 ((q.family h f r μ).out y (value51 h f d y) a):=by
 have ha68 (j:Fin 3):=part68 (q:=q) u a tb pd j (Nat.zero_le _)
 have e:=((ha68 1).add (ha68 0)).add (ha68 2)
 simpa only [Five60.out,Layout.family,Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,
   Nat.sub_zero,mul_zero,mul_one,pow_zero,mul_one] using e
private theorem four68 (q:Layout) {h f:BiPoly K} {r μ b:K[X]} {y:E}
  (u:Travel51 d h f r μ b y q.D q.ws q.R q.W) (a:q.space K) (tb:t∣b) (pd:q.Padded68 t a):
  q.Bounded r b t 1 ((q.family h f r μ).four y a):=by
 have e:=part68 (q:=q) u a tb pd 1 (i:=1) le_rfl
 simpa only [Five60.four,Layout.family,Fin.val_one,Nat.sub_self,mul_zero,pow_zero,mul_one] using e
variable {m T₀ T₁:K[X]}
theorem constrain68 [IsAlgClosed K] (tt:Travel51 d h f r m b y q.D q.ws q.R q.W)
  {t:K[X]} (tb:t∣b) (rn:r≠0)
  (n₀:T₀≠0) (n₁:T₁≠0)
  (c₀:IsCoprime T₀ (r*t)) (c₁:IsCoprime T₁ (r*t))
  (a:q.space K) (pd:q.Padded68 t a)
  (hig:q.impact h f r m T₀ T₁ y (value51 h f d y) a):
  q.constraints h f r m b (T₀*t^50) (T₁*t^50) y (value51 h f d y) a:=by
  have combine {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (cop:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*50)∣G) (hh:highAt T v):
    Contact r b (T*t^50) mr mb v:=by
   obtain ⟨F,dF,eF⟩:=contact_of_high tn cop.of_mul_right_left eq hh
   have gr:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=eF.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn)) gr)
   subst F
   refine ⟨G,?_,eq⟩
   rw[mul_pow,←pow_mul,show 50*2=2*50 by decide]
   exact (show IsCoprime (T^2) (t^(2*50)) from cop.of_mul_right_right.pow).mul_dvd dF g
  obtain ⟨G,gd,eg⟩:=q.out68 tt a tb pd
  obtain ⟨J,jd,ej⟩:=q.four68 tt a tb pd
  exact ⟨combine n₀ c₀ eg gd hig.1,combine n₁ c₁ ej jd hig.2⟩
end Layout
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end EarlierProof

section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
section
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
theorem readRows (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
  (u:q.space K) (j:Fin 3) (y:E):
  (ξ^jWt w H δ)^(4*j.val)*row (core q w H z δ r m) u (revTag w y)
   (V(revTag w y) (R51 h' f')) j=
  ξ^full q z*ρ (V(y) (q.combined h f r m j u)):=by
  have e (k:Fin 2):
   ξ^(bill q w H z δ j k)*(ξ^jWt w H δ)^(4*j.val)*(ξ^(H+δ+w))^k.val=ξ^full q z:=by
   rw[←pow_mul',←pow_mul',←pow_add,←pow_add]
   exact congrArg (fun n=>ξ^n) (a.caps j k).1
  have z0:=e 0;have z1:=e 1
  simp only[Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at z0 z1
  simp only[row,a.read md rd,v.rVal N,Layout.combined,LinearMap.coe_mk,AddHom.coe_mk,
   map_add,map_mul]
  linear_combination ρ (V(y) (q.pol r m j 0 u))*z0+
   ρ (V(y) (q.pol r m j 1 u))*ρ (V(y) (R51 h f))*z1
def tri (F:Five60 K M) (y z:E) (u:M):Fin 2→ E:=
 ![F.out y z u,F.four y u]
include N a v in
theorem readVals (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
  (u:q.space K) (y:E) (Z₀:E) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*vals (core q w H z δ r m) u (revTag w y)
   (V(revTag w y) (R51 h' f')) (ξ^jWt w H δ*ρ Z₀) i=
  ξ^full q z*ρ (tri (q.family h f r m) y Z₀ u i):=by
  have b₀:=readRows N a v md rd u 0 y
  have b₁:=readRows N a v md rd u 1 y
  have b₂:=readRows N a v md rd u 2 y
  simp only[Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl] at b₀ b₁ b₂
  fin_cases i<;>simp[vals,tri,Five60.out,Five60.four,Layout.family,-Polynomial.coe_eval₂RingHom]
  ·linear_combination b₀+(ρ Z₀)^4*b₁+(ρ Z₀)^8*b₂
  ·exact b₁
end
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
include N a v in
theorem transfer (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2):
  (ξ^jWt w H δ)^(4*i.val)*vals (upper q w H z δ r m h' f') u (revTag w y)
   (V(revTag w y) (R51 h' f')) (value51 h' f' d (revTag w y)) i=
  ξ^(full q z+8*i.val)*ρ (tri (q.family h f r m) y (value51 h f d y) u i):=by
  have e:=v.vVal N y dy
  rw[←map_mul,←eq_sub_iff_add_eq,CharTwo.sub_eq_add] at e
  rw[upper,amplify_val,e,valsTilt]
  rw[←show jWt w H δ=3*(H+δ)+w-2 from rfl]
  rw[mul_left_comm,readVals N a v md rd]
  rw[pow_add];ring
end
section
omit [CharP K 2] in
theorem basic (P:K[X]) {m:ℕ} (e:P.natDegree≤ m):
  high 0 (ξ^m*ρ (φ P)):=by
  rw[revMap,←invRefl P e];exact high.basic _
omit [CharP K 2] in
theorem atZero (P:K[X]) (n:P≠0):(reflect P.natDegree P).eval 0≠0:=by
  rw[←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr n
omit [CharP K 2] in
theorem bound {p:K[X]} (pn:p.eval 0≠0) {i j:ℕ} (a:high i (ξ^j*φ p)):i≤ j:=by
  obtain ⟨A,B,Bn,k⟩:=a
  rw[←map_pow,←map_mul,←map_mul] at k
  have e:=IsFractionRing.injective K[X] E k
  have c:IsCoprime X (B*p):=irreducible_X.coprime_iff_not_dvd.mpr (by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul];exact mul_ne_zero Bn pn)
  have d:(X:K[X])^i∣X^j:=c.pow_left.dvd_of_dvd_mul_left
   ⟨A,by rw[mul_right_comm B,mul_assoc B];exact e⟩
  have s:=natDegree_le_of_dvd d (pow_ne_zero _ X_ne_zero)
  simpa using s
omit [CharP K 2] in
theorem addAxis {v:E} {i:ℕ} (a:high i v) (j:ℕ):high (j+i) (ξ^j*v):=by
  rw[←map_pow];exact (high.axis j).mul a
omit [CharP K 2] in
theorem boundPoly {p:K[X]} (pn:p≠0) {i j:ℕ}
  (a:high i (ξ^j*ρ (φ p))):i+p.natDegree≤ j:=by
  have h:=addAxis a p.natDegree
  rw[mul_left_comm,revMap,←invRefl p le_rfl] at h
  exact (Nat.add_comm i _).trans_le (bound (atZero _ pn) h)
end
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
omit [CharP K 2] in
theorem raw {P r B:K[X]} {u v:E} {m n i j k:ℕ}
  (pn:P≠0) (rn:r≠0)
  (e:φ P*φ r^m=φ B^n*v) (x:ξ^i*u=ξ^j*ρ v)
  (h:high k u):P.natDegree+m*r.natDegree+i+k≤j+n*B.natDegree:=by
  have b:=basic (B^n) le_rfl
  have h:=b.mul (addAxis h i)
  rw[zero_add,x,mul_mul_mul_comm,←pow_add,←map_mul,map_pow,←e,←map_pow φ r m,←map_mul φ P] at h
  have t:=boundPoly (mul_ne_zero pn (pow_ne_zero _ rn)) h
  rw[natDegree_mul pn (pow_ne_zero _ rn),natDegree_pow,natDegree_pow] at t
  omega
include a in
/-- The two coordinates lose different powers of the denominator upon cancellation. -/
theorem toll {i:Fin 2} {d g t c:ℕ}
  (cd:d+c=q.D)
  (e:g+2*(q.M-24*i.val)*b+4*i.val*jWt w H δ+t ≤
   full q z+8*i.val+2*(q.M-32*i.val)*d):
  g+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+t≤
    2*q.L+12*q.D+4*z+8:=by
  have eq:=(a.caps 0 0).2.2.1
  obtain ⟨wt,me,de,ws,wr,wv,bw,ev⟩:=a
  rw[me] at eq
  rw[me,jWt] at e
  have hi:=i.isLt
  generalize i.val=k at e hi ⊢
  interval_cases k<;>norm_num at e ⊢<;> omega
include N a v in
theorem loss {P B:K[X]} {c n:ℕ} (md:m.natDegree≤ w)
  (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 2)
  (eq:φ P*φ r^(2*(q.M-24*i.val))=φ B^(2*(q.M-32*i.val))*
     tri (q.family h f r m) y (value51 h f d y) u i)
  (hi:high n (vals (upper q w H z δ r m h' f') u (revTag w y)
   (V(revTag w y) (R51 h' f')) (value51 h' f' d (revTag w y)) i))
  (pn:P≠0):
  P.natDegree+4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+n≤
    2*q.L+12*q.D+4*z+8:=by
  have e:=transfer N a v md rd.le u y dy i
  rw[←pow_mul'] at e
  have o:=raw pn rn eq e hi
  rw[rd] at o
  exact toll a (i:=i) bd o
end
section
omit [CharP K 2] in
theorem turn44 {P B:K[X]} {z:E} {m:ℕ} (e:φ P=φ B^m*z) (k:ℕ):
  φ ((reflect B.natDegree B)^m)*(ξ^k*ρ z)=ξ^(k+m*B.natDegree)*ρ (φ P):=by
  rw[map_pow,invRefl B le_rfl,←revMap,mul_pow,←pow_mul',pow_add,e,map_mul,map_pow]
  ring
omit [CharP K 2] in
theorem uniform44 {P B:K[X]} {z:E} {k:ℕ}
  (e:φ P=φ B*z) (bn:B≠0) (cap:P.natDegree≤ k+B.natDegree):
  high 0 (revTag k z):=by
  have b:=turn44 (m:=1) (by rw[pow_one];exact e:φ P=φ B^1*z) k
  rw[one_mul,pow_one] at b
  unfold revTag
  apply high.cancel (atZero _ bn)
  rw[b]
  exact basic _ cap
omit [CharP K 2] in
theorem exact44 {P B:K[X]} {z u:E} {m k:ℕ}
  (e:φ P=φ B^m*z) (bn:B≠0) (pn:P≠0)
  (x:u=ξ^k*ρ z) (reg:high 0 u):
  P.natDegree≤ k+m*B.natDegree ∧
  high (k+m*B.natDegree-P.natDegree) u ∧
  ¬high (k+m*B.natDegree-P.natDegree+1) u:=by
  have b:=turn44 e k
  rw[←x] at b
  have d (i:ℕ) (h:high i u):i+P.natDegree≤ k+m*B.natDegree:=by
   have t:=(high.basic ((reflect B.natDegree B)^m)).mul h
   rw[zero_add,b] at t
   exact boundPoly pn t
  have c:=d 0 reg
  rw[zero_add] at c
  refine ⟨c,?_,fun h=>by have:=d _ h;omega⟩
  apply high.cancel (b:=(reflect B.natDegree B)^m)
   (by rw[eval_pow];exact pow_ne_zero m (atZero B bn))
  rw[b]
  have n:=addAxis (basic P le_rfl) (k+m*B.natDegree-P.natDegree)
  rw[Nat.add_zero,←mul_assoc,←pow_add,Nat.sub_add_cancel c] at n
  exact n
end
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def tilt44 (q:Layout) (z:ℕ):=2*q.L+12*q.D+4*z+8
def cut44 (q:Layout) (c S T:ℕ) (i:Fin 2):=4*i.val*(q.W+3*q.D)+(140-64*i.val)*c+2*(S-4*i.val*T)
def orders44 (F:Box K M) (h' f':BiPoly K) (d:Hasse E) (u:M) (x:E) (S T:ℕ):=
  ∀i:Fin 2,high (2*(S-4*i.val*T))
   (vals F u x (V(x) (R51 h' f')) (value51 h' f' d x) i)
include N a v in
theorem stretch {B A₀ A₁:K[X]} {c S T:ℕ} (md:m.natDegree≤ w)
  (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (fc:q.constraints h f r m B A₀ A₁ y (value51 h f d y) u)
  (hi:orders44 (upper q w H z δ r m h' f') h' f' d u (revTag w y) S T):
  q.tallConstraints (tilt44 q z) (cut44 q c S T) h f r m B A₀ A₁ y (value51 h f d y) u:=by
  have step (i:Fin 2) (T':K[X])
   (ic:Contact r B T' (q.M-24*i.val) (q.M-32*i.val)
      (tri (q.family h f r m) y (value51 h f d y) u i)):
   Tall r B T' (q.M-24*i.val) (q.M-32*i.val) (tilt44 q z) (cut44 q c S T i)
      (tri (q.family h f r m) y (value51 h f d y) u i):=by
   obtain ⟨G,gd,ge⟩:=ic
   refine ⟨G,?_,gd,ge⟩
   intro gn
   have e:=loss N a v md rn rd bd u y dy i ge (hi i) gn
   simpa only [cut44,tilt44,add_assoc] using e
  exact ⟨step 0 A₀ fc.1,step 1 A₁ fc.2⟩
end
end Mirror51
end
section
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace Mirror51
open Move51
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => liftRat K L
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:Layout} {w H b z δ:ℕ} {r m B:K[X]} {h f:BiPoly K} {h' f':BiPoly L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def equiv44 (h f:BiPoly K) (y:E) (dL:Hasse EL):=
  eval₂RingHom ψ (σ y) (f.map μ) =eval₂RingHom ψ (σ y) (h.map μ)*dL.d1 (σ y)
include N NL a v in
theorem clipTall {T₀ T₁:K[X]} {c S T k:ℕ} (kp:0< k)
  {t:K[X]} (tb:t∣B) (tn:t≠0) (tz:t.natDegree=z)
  (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
  (dy:equiv44 h f y dL)
  (n₀:T₀≠0) (n₁:T₁≠0)
  (c₀:IsCoprime T₀ (r*t)) (c₁:IsCoprime T₁ (r*t))
  (p₀:tilt44 q z<2*T₀.natDegree+cut44 q c S T 0+100*z)
  (p₁:tilt44 q z<2*(k+T₁.natDegree)+cut44 q c S T 1+100*z)
  (U:Submodule L (q.space L))
  (pad:∀u∈U,q.Padded68 (μ t) u)
  (ok:∀a∈U,q.impact (h.map μ) (f.map μ) (μ r) (μ m) (μ T₀) (μ T₁)
    (σ y) (value51 (h.map μ) (f.map μ) dL (σ y)) a)
  (hi:∀u∈U,orders44 (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u (revTag w (σ y)) S T):
  let F:=q.family h f r m
  let z:=value51 h f d y
  let V:=q.projSub (K:=K) U
  (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.four y a.val):=by
  have sub: ∀u∈q.projSub U,q.tallConstraints (tilt44 q z) (cut44 q c S T)
    h f r m B (T₀*t^50) (T₁*t^50) y (value51 h f d y) u:=by
   apply Layout.projSub_tall _ _ _ _ _ _ _ _ _ _ _ _ rn U
   obtain ⟨tl⟩:=tt.extend51 N NL
   intro u hu
   rw[liftRat_value N NL]
   refine stretch NL a v (natDegree_map_le.trans md) (Polynomial.map_ne_zero rn) ?_ ?_ u _ dy ?_ (hi u hu)
   ·change (r.map ι).natDegree=b
    rw[natDegree_map,rd]
   ·change (B.map ι).natDegree+c=q.D
    rw[natDegree_map,bd]
   simp only[map_mul,map_pow]
   have r₀:μ r≠0:=Polynomial.map_ne_zero rn
   have t₀:μ t∣μ B:=map_dvd μ tb
   exact Layout.constrain68 tl t₀ r₀ (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero n₁)
    (by rw[←map_mul];exact c₀.map μ) (by rw[←map_mul];exact c₁.map μ)
    u (pad u hu) (ok u hu)
  have n:=pow_ne_zero 50 tn
  refine ⟨fun u=>(sub _ u.property).1.vanish bn ?_,
    Tall.pay rn bn (mul_ne_zero n₁ n) kp ?_ (fun u=>(sub _ u.property).2)⟩
  ·rw[natDegree_mul n₀ n,natDegree_pow,tz];omega
  ·rw[natDegree_mul n₁ n,natDegree_pow,tz];omega

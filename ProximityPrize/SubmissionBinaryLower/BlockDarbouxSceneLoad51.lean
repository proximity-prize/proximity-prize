import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionPrice44
import ProximityPrize.SubmissionBinaryLower.FourthJetMint49

section Batch68BlockDarbouxReflectClip51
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
private def spare68 (j:Fin 3):ℕ:=if j=0 then 8 else if j=1 then 3 else 0
private def height68 (j:Fin 3) (k:Fin 2):ℕ:=
 if j=2 then (if k=0 then 7 else 4) else 30-spare68 j

/-- Extend the summation by zero coefficients before using the existing
    clearing lemma. The extra orders in the denominator pay for these
    positions without imposing additional vanishing on the source. -/
def Padded68 (q:Layout) (t:K[X]) (a:q.space K):Prop:=
 ∀(j:Fin 3) (k:Fin 2),
 q.n j k+spare68 j+3*k.val+8*(4*j.val)≤q.M ∧
 ∀l≤q.n j k,t^(2*(30-(q.n j k+spare68 j-l)))∣(q.base j k a).coeff (2*l)

theorem pad68 (q:Layout) {t:K[X]} (tn:t≠0)
   (mm:q.M=70) (ce:q.ceiling≤124) (mc:q.col 1≤69) (pc:q.col 2≤14):
   Budget K (1565*t.natDegree) (q.Padded68 t):=by
 let cost (j:Fin 3) (l:ℕ):=30-(l+spare68 j)
 let test (j:Fin 3) (k:Fin 2) (l:ℕ) (a:q.space K):Prop:=
    t^(2*cost j l)∣(q.base j k a).coeff (2*(q.n j k-l))
 have coltest (j:Fin 3) (k:Fin 2) (l:ℕ):Budget K (cost j l*t.natDegree) (test j k l):=by
  let A:q.space K→ₗ[K] K[X]:={
   toFun:=fun a=>(q.base j k a).coeff (2*(q.n j k-l))
   map_add':=by intros;rw[map_add,coeff_add]
   map_smul':=by intros;rw[RingHom.id_apply,map_smul,AddMonoidAlgebra.coeff_smul_apply]}
  refine paidEven60 A ?_ tn (cost j l)
  intro u
  change ((q.base j k u).coeff _).derivative=0
  rw[←coeff_dXBi,q.base_dx,coeff_zero]
 let bill (j:Fin 3) (k:Fin 2):=∑l∈Finset.range (height68 j k),cost j l
 have per (j:Fin 3) (k:Fin 2):Budget K (bill j k*t.natDegree)
    (fun a=>∀l∈Finset.range (height68 j k),test j k l a):=by
   unfold bill
   rw[Finset.sum_mul]
   exact Budget.all _ fun l _=>coltest j k l
 have all:=Budget.all (n:=fun j=>∑k:Fin 2,bill j k*t.natDegree)
   (p:=fun j a=>∀k∈(Finset.univ:Finset (Fin 2)),∀l∈Finset.range (height68 j k),test j k l a)
   Finset.univ fun j _=>Budget.all _ fun k _=>per j k
 simp only [←Finset.sum_mul] at all
 have total:(∑j:Fin 3,∑k:Fin 2,bill j k)=1565:=by
   simp only[Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
   decide
 rw[total] at all
 refine all.map ?_
 intro a ha j k
 have tail:q.n j k+spare68 j+3*k.val+8*(4*j.val)≤q.M ∧
    (q.n j k<height68 j k ∨ 30≤height68 j k+spare68 j):=by
   have den:=q.den j k
   unfold ceiling col at ce
   unfold col at mc pc
   fin_cases j<;>fin_cases k<;>norm_num[height68,spare68] at den ⊢<;>omega
 refine ⟨tail.1,?_⟩
 intro l hl
 by_cases sm:q.n j k-l<height68 j k
 ·have e:=ha j (Finset.mem_univ _) k (Finset.mem_univ _) _ (Finset.mem_range.mpr sm)
  unfold test cost at e
  rw[Nat.sub_sub_self hl,show q.n j k-l+spare68 j=q.n j k+spare68 j-l by omega] at e
  exact e
 rw[Nat.sub_eq_zero_of_le (show 30≤q.n j k+spare68 j-l by omega),mul_zero,pow_zero]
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
 have ext (w:ℕ):turn r μ (q.n j k+spare68 j) w (q.base j k a)=
     turn r μ (q.n j k) w (q.base j k a):=by
   simp only[turn,LinearMap.coe_mk,AddHom.coe_mk]
   symm
   refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
   intro l _ hl
   rw[zero l (by rw[Finset.mem_range] at hl;omega),map_zero,zero_mul,zero_mul]
 have pr:price q.D q.ws q.R q.W (q.n j k+spare68 j) q.M (4*j.val) k.val q.L (q.base j k a):=by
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
  q.constraints h f r m b (T₀*t^30) (T₁*t^30) y (value51 h f d y) a:=by
  have combine {T G:K[X]} {mr mb:ℕ} {v:E} (tn:T≠0) (cop:IsCoprime T (r*t))
    (eq:φ G*φ r^(2*mr)=φ b^(2*mb)*v) (g:t^(2*30)∣G) (hh:highAt T v):
    Contact r b (T*t^30) mr mb v:=by
   obtain ⟨F,dF,eF⟩:=contact_of_high tn cop.of_mul_right_left eq hh
   have gr:φ F*φ r^(2*mr)=φ G*φ r^(2*mr):=eF.trans eq.symm
   have e:F=G:=IsFractionRing.injective K[X] E (mul_right_cancel₀
    (pow_ne_zero _ ((_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr rn)) gr)
   subst F
   refine ⟨G,?_,eq⟩
   rw[mul_pow,←pow_mul,show 30*2=2*30 by decide]
   exact (show IsCoprime (T^2) (t^(2*30)) from cop.of_mul_right_right.pow).mul_dvd dF g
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
  (p₀:tilt44 q z<2*T₀.natDegree+cut44 q c S T 0+60*z)
  (p₁:tilt44 q z<2*(k+T₁.natDegree)+cut44 q c S T 1+60*z)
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
    h f r m B (T₀*t^30) (T₁*t^30) y (value51 h f d y) u:=by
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
  have n:=pow_ne_zero 30 tn
  refine ⟨fun u=>(sub _ u.property).1.vanish bn ?_,
    Tall.pay rn bn (mul_ne_zero n₁ n) kp ?_ (fun u=>(sub _ u.property).2)⟩
  ·rw[natDegree_mul n₀ n,natDegree_pow,tz];omega
  ·rw[natDegree_mul n₁ n,natDegree_pow,tz];omega
end Mirror51
end
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end Batch68BlockDarbouxReflectClip51

section Batch68BlockDarbouxSceneLoad51
set_option linter.all false

section UnitBlockDarbouxBrightAll51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
section
theorem roof51 (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)≤1):
  (s.M 1:ℝ)*m.dist s.P (f.θ i)≤ f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0≤ t:=a.le
 have tt:t≤1:=b
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.shift_eval s i z rfl]
 have scale (u:ℕ) (k:ℕ) (h:s.M 1≤ u+k):
   (s.M 1:ℝ)*t≤(u:ℝ)+k*t:=by
  have e:(s.M 1:ℝ)≤ u+(k:ℝ):=by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right e tn,mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg (α:=ℝ) u)]
 change m.low _ ((s.M 1:ℝ)*t)
 apply Measure.low.plus
 ·apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·exact ((m.low_poly s.cutR.deriv).mul zt).weaken (by
      have:=scale (s.r-1) 1 (by have:=s.leR 1;omega)
      norm_num at this;exact this)
    ·have d:cut (g.D s.P) s.d:=cutB _ _
     exact ((m.low_poly d).mul (zt.pow 2)).weaken (scale _ _ (by have:=s.cd 1;omega))
   ·have d:cut g.b (Curve.Sect.b g B):=cutB _ _
    exact ((m.low_poly d.deriv).mul (zt.pow 3)).weaken (scale _ _ (by have:=s.cb 1;omega))
  ·have d:cut (g.E s.P) s.e:=cutB _ _
   exact ((m.low_poly d).mul (zt.pow 4)).weaken (scale _ _ (s.ce 1))
 ·have d:cut g.a (Curve.Sect.a g B):=cutB _ _
  exact ((m.low_poly d.deriv).mul (zt.pow 5)).weaken (scale _ _ (by have:=s.ca 1;omega))
end
section
theorem high51 {j:ℕ} (jp:0< j) (pos:0< f.gap s j) (z:L[X]) (low:cut z j):
  cut (g.h.eval (s.P+z)) (s.M j+1):=by
 let p:=s.P+z
 by_cases pn:g.h.eval p=0
 ·rw[show g.h.eval (s.P+z)=0 from pn];exact dvd_zero _
 have hn (i:Fin 4):emb L p+f.θ i≠0:=by
  intro w
  have e:=eq_neg_of_add_eq_zero_left w
  rw[CharTwo.neg_eq] at e
  have q:emb L (g.h.eval p)=0:=by rw[←eval_map_apply,e,f.root]
  exact pn (Measure.injective (by rwa [map_zero]))
 have h:cut (p+s.P) j:=by simpa [p,add_comm,add_assoc,add_left_comm,CharTwo.add_self_eq_zero] using low
 have bal:f.H s j≤((g.h.eval p).rootMultiplicity 0:ℝ):=by
  rw[H,ite_eq_right jp.ne',f.val p pn]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _=>m.dist_symm h _ (hn i)))
 have lt:(s.M j:ℝ)<((g.h.eval p).rootMultiplicity 0:ℝ):=(sub_pos.mp pos).trans_le bal
 exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast lt:s.M j<(g.h.eval p).rootMultiplicity 0))
theorem slack51 [Infinite L] {j:ℕ} (jp:0< j) (pos:0< f.gap s j):
  s.M j< s.r∧s.M j< Curve.Sect.a g B+4*j∧s.M j< Curve.Sect.b g B+2*j:=by
 have first:=f.high51 s jp pos 0 (dvd_zero _)
 rw[add_zero] at first
 have u:s.M j+1≤ s.r:=(cut_ord s.good).mp first
 have sq (z:L[X]) (low:cut z j):cut (g.a*z^4+g.b*z^2) (s.M j+1):=by
  have d:=f.high51 s jp pos z low
  rw[g.h_add,add_assoc] at d
  exact d.flip.mp first
 have ex (c:L) (w:c≠0):Exact (C c*X^j) j:=by
  refine ⟨dvd_mul_left _ _,fun h=>?_⟩
  have n:C c*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr w) (pow_ne_zero _ X_ne_zero)
  have l:=(m.low_poly h).bound (fun z=>n (Measure.injective (by rwa [map_zero])))
  rw[m.test w j,Nat.cast_succ] at l
  linarith
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[←CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add,add_mul] at e
 have lim:=s.rc
 have a:=z.branch v e (B:=B) (by omega) (sq _ z.low) (sq _ v.low)
 have eq:=(sq _ z.low).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 exact ⟨u,a,eq.mp a⟩
end
end Factors
namespace Curve
namespace Sect
def bridge51 (s:g.Sect B) (j:ℕ):Prop:=
 (s.M (j+1)=s.d+(j+1)+1→2≤ s.m j)∧(s.M (j+1)=s.e+3*(j+1)+1→4≤ s.m j)
theorem early51 (s:g.Sect B):s.bridge51 0:=by
 have:=s.step 0;rw[zero] at this
 unfold bridge51;omega
end Sect
variable (f:Factors g m) {j:ℕ}
theorem Layer.extra51 [Infinite L] (S:Finset (g.Sect B))
  (pos:∀s∈S,0< s.m (j+1))
  (inj:Set.InjOn (fun s:g.Sect B=>s.key (j+1)) ↑S) (a:g.Sect B)
  (bridge:∀s∈Layer.children j S a,s.bridge51 j)
  (h:0< f.gap a (j+1)):
  6*(∑s∈Layer.children j S a,s.m (j+1))≤5*a.m j:=by
 let A:=Layer.children j S a
 change 6*(∑s∈A,s.m (j+1))≤_
 by_cases q:A.Nonempty
 ·obtain ⟨s,hs⟩:=q
  have act (t:g.Sect B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have key:s.key j=a.key j:=(Finset.mem_filter.mp hs).2
  rw[←s.same_m a key]
  have gt:0< f.gap s (j+1):=by rw[f.same s ((s.keyeq a j).mp key)];exact h
  obtain ⟨r,ha,hb⟩:=f.slack51 s (show 0< j+1 by omega) gt
  have d:=s.cd (j+1+1)
  have e:=s.ce (j+1+1)
  have st:=s.step (j+1)
  obtain ⟨bd,be⟩:=bridge s hs
  by_cases v:∃t∈A,s≠t
  ·obtain ⟨t,ht,stn⟩:=v
   have ex:=Layer.sibling S inj a hs ht stn
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    ·intro hu
     by_contra! h
     exact s.two t (show 0< j+1 by omega) ex (act s hs) (act t ht) u
      (Layer.sibling S inj a hs hu h.1.symm) (Layer.sibling S inj a ht hu h.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair stn]
   have act1:=s.active t (show 0< j+1 by omega) ex (act s hs) (act t ht)
   have act2:=t.active s (show 0< j+1 by omega) (by rwa [add_comm]) (act t ht) (act s hs)
   have dk:=t.cd (j+1+1)
   have sk:=t.step (j+1)
   have eq:=s.same t _ ex.low
   omega
  push Not at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  have eq:s.M (j+1)=min s.r (min (Sect.a g B+4*(j+1)) (min (Sect.b g B+2*(j+1))
    (min (s.e+3*(j+1)+1) (s.d+(j+1)+1)))):=ite_eq_right (Nat.succ_ne_zero _)
  omega
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
end Curve
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (k:ℕ)
def pay51 (k j:ℕ):ℕ:=if j< k then 5 else 6
def atSwitch51:= ∀j,j+1=k→∀s∈p.S (j+1),s.bridge51 j
theorem unmarked51:p.atSwitch51 1:=by
 intro j hj s _
 have:j=0:=by omega
 rw[this];exact s.early51
theorem start51 [Infinite L] (j:ℕ)
  (bridge:∀s∈p.S (j+1),s.bridge51 j):
  6*p.carry f (j+1)≤5*∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[←a.group b.S b.pos,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t _
 have eq:(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ)*f.gap s (j+1))=
   (∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))*f.gap t (j+1):=by
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have e:=(Finset.mem_filter.mp hs).2
  rw[f.same s ((s.keyeq t j).mp e)]
 rw[eq]
 rcases (f.nonneg t (j+1)).eq_or_lt with z|pos
 ·rw[←z];simp
 have bound:6*(∑s∈Layer.children j b.S t,(s.m (j+1):ℝ))≤5*(t.m j:ℝ):=by
  exact_mod_cast Layer.extra51 f b.S b.pos b.inj t
   (fun s hs=>bridge s (Finset.mem_of_mem_filter s hs)) pos
 rw[←mul_assoc,←mul_assoc]
 exact mul_le_mul_of_nonneg_right bound pos.le
theorem move51 [Infinite L] (j:ℕ) (sw:p.atSwitch51 k):
  pay51 k j*p.E j+pay51 k (j+1)*p.carry f (j+1)≤
  pay51 k j*p.price f j+pay51 k j*p.carry f j:=by
 by_cases q:j+1=k
 ·have eq:p.E j+∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1)=p.price f j+p.carry f j:=by
   rw[E,price,carry,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun s _=>local_eq f s j
  rw[pay51,pay51,ite_eq_left (by omega:j< k),ite_eq_right (by omega: ¬ j+1< k)]
  norm_num
  linarith [p.start51 f j (sw j q)]
 have eq:pay51 k (j+1)=pay51 k j:=by unfold pay51;split_ifs<;> omega
 rw[eq,←mul_add,←mul_add]
 exact mul_le_mul_of_nonneg_left (p.move f j) (by positivity)
theorem flow51 [Infinite L] (sw:p.atSwitch51 k):
  (∑j∈Finset.range B,pay51 k j*p.E j)≤∑j∈Finset.range B,pay51 k j*p.price f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,pay51 k j*p.E j)+pay51 k n*p.carry f n≤
   ∑j∈Finset.range n,pay51 k j*p.price f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.move51 f k j sw]
 have q:0≤ p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) q)) (e B)
end Curve.Forest
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
def wfee51 (k n:ℕ) (z:ℝ):ℝ:=
 ∑j∈Finset.range n,(pay51 k j:ℝ)*((s.m j:ℝ)*frac j z)
theorem low51 {k n:ℕ} (le:k≤ n) {z:ℝ} (low:z≤(k:ℝ)):
  s.fee n z=s.fee k z:=by
 induction n,le using Nat.le_induction with
 | base=>rfl
 | succ n le ih=>
  rw[s.fee_step,frac_eq (low.trans (by exact_mod_cast le:(k:ℝ)≤ n))]
  simpa
theorem upper51 (hp:g.Prim) (j:ℕ):s.m j≤5:=by
 induction j with
 | zero=>exact s.le_first hp
 | succ j ih=>simpa using (s.conc (j+1) (Nat.succ_pos j)).trans (by simpa)
theorem weighted51 (hp:g.Prim) (k n:ℕ) (z:ℝ):
  s.wfee51 k n z≤5*s.fee n z+5*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[wfee51,fee]
 | succ j ih=>
  have h:s.wfee51 k (j+1) z=s.wfee51 k j z+(pay51 k j:ℝ)*((s.m j:ℝ)*frac j z):=
   Finset.sum_range_succ _ _
  rw[h,s.fee_step]
  by_cases q:j< k
  ·have h:min ((j+1:ℕ):ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)≤ k)
   have i:min (j:ℝ) z≤ k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[pay51,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)≤ j:=by exact_mod_cast (not_lt.mp q)
  rw[pay51,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  ·rw[min_eq_right (lo.trans e)] at ih
   rw[frac_eq (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have h₁:=le_min (e.trans (by norm_num:(j:ℝ)≤((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr h₁)]
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast s.upper51 hp j:(s.m j:ℝ)≤5) (frac_nn j z)
  norm_num
  unfold frac at *
  push_cast at *
  linarith
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem basic51 (hp:g.Prim) (i:Fin 4):
  s.wfee51 1 B (m.dist s.P (f.θ i))≤5*f.F i:=by
 let z:=m.dist s.P (f.θ i)
 apply (s.weighted51 hp 1 B z).trans
 by_cases zero:B=0
 ·subst B
  have e:0≤ z:=m.dist_nn _ _
  simp[Curve.Sect.fee,min_eq_left e]
  linarith [f.F_nn i]
 rcases le_total z 1 with lo|hi
 ·have cut:min (B:ℝ) z≤1:=(min_le_right _ _).trans lo
  have ne:1≤ B:=by omega
  rw[s.low51 ne (by simpa:z≤((1:ℕ):ℝ)),Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
  have hz:0≤ z:=m.dist_nn _ _
  rw[s.fee_step,frac,Nat.cast_zero,min_eq_left hz,Nat.cast_one,min_eq_right lo]
  simp[Curve.Sect.fee,Curve.Sect.m]
  rcases hz.eq_or_lt with q|pos
  ·rw[←q];linarith [f.F_nn i]
  exact f.roof51 s i pos lo
 have v:max 0 (min (B:ℝ) z-1)≤ z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have pos:0< z:=by linarith
 rw[Nat.cast_one]
 have h:s.fee B z+z-1≤ f.F i:=f.gain s i pos
 linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (k:ℕ)
def all51:=(Finset.range B).biUnion p.S
theorem best51 (i:Fin 4) (active:p.all51.Nonempty):
  ∃t∈p.all51,
   (∀s∈p.all51,m.dist s.P (f.θ i)≤ m.dist t.P (f.θ i)) ∧
   (∑j∈Finset.range B,pay51 k j*p.root m (f.θ i) j)≤ t.wfee51 k B (m.dist t.P (f.θ i)):=by
 obtain ⟨t,ht,best⟩:=Finset.exists_max_image p.all51 (fun s=>m.dist s.P (f.θ i)) active
 refine ⟨t,ht,best,?_⟩
 apply Finset.sum_le_sum
 intro j hj
 exact mul_le_mul_of_nonneg_left (p.one m _ t j (fun s hs=>best s
  (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩))) (by positivity)
theorem base51 (kp:0< k):
  (∑j∈Finset.range B,pay51 k j*p.price f j) =
  (if 0< B then 5*∑s∈p.S 0,(s.m 0:ℝ)*f.V else 0)+
   ∑i,∑j∈Finset.range B,pay51 k j*p.root m (f.θ i) j:=by
 simp_rw[p.sum_step f,mul_add,Finset.mul_sum,mul_ite,mul_zero]
 rw[Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s:=Finset.range B)]
 simp[pay51,kp,Finset.mul_sum]
include f in
theorem simple51 [Infinite L]:
  (∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2)≤5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 by_cases active:p.all51.Nonempty
 ·have vert:(∑s∈p.S 0,(s.m 0:ℝ))≤5:=by
   have h:(∑s∈p.S 0,s.m 0)≤5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    unfold firstCap at u;split_ifs at u<;>omega
   exact_mod_cast h
  have root (i:Fin 4):(∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)≤5*f.F i:=by
   obtain ⟨t,_,_,bound⟩:=p.best51 f 1 i active
   exact bound.trans (f.basic51 t p.hp i)
  have h:=(p.flow51 f 1 p.unmarked51)
  rw[p.base51 f 1 (by decide),←Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right vert f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[←Finset.mul_sum] at q
  have t:(∑j∈Finset.range B,pay51 1 j*p.E j)≤5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at t
  exact_mod_cast t
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[empty j hj])]
 exact Nat.zero_le _
end Curve.Forest
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
def horiz51 (p:L[X]):=X*p.derivative+p
theorem xr51 {p:L[X]} {n:ℕ} (a:cut p n) (odd:n=1∨n=3):
  cut (horiz51 p) (n+1):=by
 obtain ⟨q,rfl⟩:=a
 have two:(2:L[X])=0:=CharTwo.two_eq_zero
 have th:(3:L[X])=1:=by linear_combination two
 unfold horiz51
 rcases odd with rfl|rfl
 ·rw[derivative_mul,derivative_X_pow]
  refine ⟨q.derivative,?_⟩
  simp only[Nat.cast_one,map_one,one_mul,pow_one,Nat.reduceSub,pow_zero]
  linear_combination (X*q)*two
 rw[derivative_mul,derivative_X_pow]
 refine ⟨q.derivative,?_⟩
 rw[map_natCast,Nat.cast_ofNat,th]
 simp only[one_mul,Nat.reduceSub]
 linear_combination (X^3*q)*two
theorem lateral51 (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  emb L X*(g.f.map (emb L)).eval (f.θ i)=
  emb L (horiz51 (g.h.eval s.P))*z+emb L (X*g.D s.P)*z^2+emb L (horiz51 g.b)*z^3+
   emb L (X*g.E s.P)*z^4+emb L (horiz51 g.a)*z^5:=by
 have h:=f.root i
 have v:emb L s.P+z=f.θ i:=by rw[e,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[←v] at h
 have r:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at h
  rw[g.h_eval]
  simp only[map_add,map_mul,map_pow]
  linear_combination h
 rw[f.shift_eval s i z e]
 simp only[horiz51,map_mul,map_add]
 linear_combination -z*r
end Factors
namespace Curve.Sect
def marked51 (s:g.Sect B):Prop:=s.M 1=3∧2≤ s.d
theorem marked51.bds {s:g.Sect B} (h:s.marked51):
  3≤ s.r∧1≤ b g B∧s.m 1≤2:=by
 obtain ⟨eq,d⟩:=h
 have step:s.M 1+s.m 1=s.M 2:=s.step 1
 have:=s.leR 1
 have:=s.cb 1
 have:=s.ca 1
 have:=s.cb 2
 have:=s.ce 1
 have eq':s.M 1= min s.r (min (a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have:=s.leR 2
 omega
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem horizCut51 {p:L[X]} {n:ℕ} (a:cut p n):cut (horiz51 p) n:=by
 have z:cut (X:L[X]) 1:=by simp[cut]
 exact ((z.mul a.deriv).down (by omega)).add a
theorem rise51 (i:Fin 4) (q:s.marked51) (a:0< m.dist s.P (f.θ i)) (w:ℝ)
  (low:w≤(max 4 (s.M 2):ℕ)+m.dist s.P (f.θ i))
  (d2:w≤3+2*m.dist s.P (f.θ i))
  (d3:w≤2+3*m.dist s.P (f.θ i))
  (d4:w≤1+4*m.dist s.P (f.θ i))
  (d5:w≤5*m.dist s.P (f.θ i)):
  w≤1+f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) w:=by
  rw[f.lateral51 s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (horiz51 (g.h.eval s.P)) (max 4 (s.M 2)):=by
   rcases le_total (s.M 2) 4 with le|ge
   ·rw[max_eq_left le];exact xr51 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact horizCut51 (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken low
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;exact d2)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (xr51 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;exact d3)
   have ei:cut (X*g.E s.P) 1:=by simp[cut]
   exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num;exact d4)
  exact ((m.any _).mul (zt.pow 5)).weaken (by norm_num;exact d5)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.pol X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
section
theorem tame51 (q:s.marked51) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:0≤ x)
  (hi:x≤1):5*x≤1+f.F i:=by
 rcases lo.eq_or_lt with rfl|a
 ·linarith [f.F_nn i]
 have h:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 refine f.rise51 s i q (by rwa [←xq]) _ ?_ ?_ ?_ ?_ ?_<;>rw[←xq]<;>linarith
theorem middle51 (q:s.marked51) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:1≤ x)
  (hi:x≤2):4+(s.m 1:ℝ)*(x-1)≤ f.F i:=by
 have a:0< m.dist s.P (f.θ i):=by linarith
 have mid:(s.m 1:ℝ)≤2:=by exact_mod_cast q.bds.2.2
 have h:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 have lim:(s.m 1:ℝ)*(x-1)≤2*(x-1):=
  mul_le_mul_of_nonneg_right mid (by linarith)
 have first:5+(s.m 1:ℝ)*(x-1)≤(max 4 (s.M 2):ℕ)+x:=by
  rcases le_or_gt (s.m 1) 1 with small|large
  ·have l:(s.m 1:ℝ)≤1:=by exact_mod_cast small
   linarith [mul_le_mul_of_nonneg_right l (show 0≤ x-1 by linarith)]
  have u:=q.1
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  have g:(5:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (show 5≤ max 4 (s.M 2) by omega)
  linarith
 have v:5+(s.m 1:ℝ)*(x-1)≤1+f.F i:=by
  refine f.rise51 s i q a _ ?_ ?_ ?_ ?_ ?_<;>rw[←xq]<;>linarith
 linarith
end
section
theorem save51 (hp:g.Prim) (i:Fin 4) (q:s.marked51):
  s.wfee51 1 B (m.dist s.P (f.θ i))+5*(2*min 1 (m.dist s.P (f.θ i))-1)
   ≤ 5*f.F i+(s.m 1:ℝ)*frac 1 (m.dist s.P (f.θ i)):=by
 let z:=m.dist s.P (f.θ i)
 have B2:2≤ B:=by have:=s.rc;have:=q.bds.1;omega
 have nn:0≤ z:=m.dist_nn _ _
 have lt:min (B:ℝ) z≤ z:=min_le_right _ _
 have bonus:s.wfee51 1 B z=s.wfee51 2 B z+(s.m 1:ℝ)*frac 1 z:=by
  have step (n:ℕ) (u:2≤ n):s.wfee51 1 n z=s.wfee51 2 n z+(s.m 1:ℝ)*frac 1 z:=by
   induction n,u using Nat.le_induction with
   | base=>norm_num[Curve.Sect.wfee51,Finset.sum_range_succ,Curve.Forest.pay51];ring
   | succ n le ih=>
    unfold Curve.Sect.wfee51 at *
    rw[Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw[Curve.Forest.pay51,Curve.Forest.pay51,ite_eq_right (by omega: ¬ n<1),ite_eq_right (by omega: ¬ n<2)]
    ring
  exact step B B2
 rw[bonus,add_right_comm]
 apply add_le_add<;>try exact le_rfl
 apply (add_le_add (s.weighted51 hp 2 B z) le_rfl).trans
 rw[Nat.cast_ofNat]
 rcases le_total z 1 with lo|hi
 ·rw[s.low51 (show 1≤ B by omega) (by simpa:z≤((1:ℕ):ℝ)),
   max_eq_left (sub_nonpos.mpr (by linarith:min (B:ℝ) z≤2)),min_eq_right lo]
  have ce:=f.tame51 s q i z rfl nn lo
  have e:s.fee 1 z=3*z:=by
   rw[s.fee_step,frac,Nat.cast_zero,min_eq_left nn,Nat.cast_one,min_eq_right lo]
   simp[Curve.Sect.fee,Curve.Sect.m,q.1]
  rw[e];linarith
 rw[min_eq_left hi]
 rcases le_total z 2 with le|ge
 ·rw[s.low51 B2 (by simpa:z≤((2:ℕ):ℝ)),max_eq_left (sub_nonpos.mpr (lt.trans le))]
  have ce:=f.middle51 s q i z rfl hi le
  have e:s.fee 2 z=3+(s.m 1:ℝ)*(z-1):=by
   have ql:((1:ℕ):ℝ)≤ z:=by simpa
   have qr:z≤((1+1:ℕ):ℝ):=by norm_num;exact le
   rw[s.fee_step,s.fee_eq ql,frac,min_eq_right qr,min_eq_left ql,q.1]
   norm_num
  rw[e];linarith
 have v:max 0 (min (B:ℝ) z-2)≤ z-2:=max_le (by linarith) (sub_le_sub_right lt _)
 have h:s.fee B z+z-1≤ f.F i:=f.gain s i (by change 0< z;linarith)
 linarith
end
end Factors
namespace Curve.Sect
theorem marked51.stable {s t:g.Sect B} (q:s.marked51) (e:s.key 0=t.key 0):t.marked51:=by
 have l:cut (s.P+t.P) 1:=(s.keyeq t 0).mp e
 have b1:cut g.b 1:=(cutB _ B).down q.bds.2.1
 have v:cut (g.D s.P+g.D t.P) 2:=by
  obtain ⟨p,hp⟩:=b1.mul l
  unfold Curve.D
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,←derivative_add,←mul_add,hp]
  rw[show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[cut,sq];exact dvd_mul_right (X*X) p.derivative
 have K:2≤ B:=by have:=s.rc;have:=q.bds.1;omega
 exact ⟨(s.same t 1 l).symm.trans q.1,(v.flip.mp ((cutB _ B).down q.2)).toOrd K⟩
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem exact51 [Infinite L] (q:s.marked51):
  f.gap s 1=0∧f.gap s 2=0:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1= min s.r (min (Curve.Sect.a g B+4*1) (min (Curve.Sect.b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2= min s.r (min (Curve.Sect.a g B+4*2) (min (Curve.Sect.b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 constructor
 ·symm;apply (f.nonneg s 1).eq_of_not_lt
  intro pos
  have:=f.slack51 s (show 0<1 by decide) pos
  omega
 symm;apply (f.nonneg s 2).eq_of_not_lt
 intro pos
 have:=f.slack51 s (show 0<2 by decide) pos
 omega
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
def cohort51:=Layer.children 0 (p.S 1) s
def refund51 (i:Fin 4):= ∑t∈p.cohort51 s,(t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))
theorem refundAll51 [Infinite L] (q:s.marked51):
  (∑i,p.refund51 f s i)=∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
 unfold refund51
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t ht
 have e:=q.stable (Finset.mem_filter.mp ht).2.symm
 obtain ⟨eq1,eq2⟩:=f.exact51 t e
 have c:=local_eq f t 1
 rw[eq1,eq2] at c
 rw[←Finset.mul_sum]
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  ←Finset.sum_sub_distrib,mul_zero,add_zero] at c
 exact c.symm
theorem refundNN51 (i:Fin 4):0≤ p.refund51 f s i:=
 Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (frac_nn _ _)
theorem refundLimit51 (i:Fin 4) (t:g.Sect B) (e:t.key 0=s.key 0):
  (t.m 1:ℝ)*frac 1 (m.dist t.P (f.θ i))≤ p.refund51 f s i:=by
 by_cases z:t.m 1=0
 ·rw[z,Nat.cast_zero,zero_mul];exact p.refundNN51 f s i
 obtain ⟨u,hu,eq⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
 have cut2:cut (u.P+t.P) 2:=(u.keyeq t 1).mp eq
 have us:u.key 0=s.key 0:=((u.keyeq t 0).mpr (cut2.down (by omega))).trans e
 have sub:u∈p.cohort51 s:=Finset.mem_filter.mpr ⟨hu,us⟩
 apply le_trans _ (Finset.single_le_sum (f:=fun a:g.Sect B=>
  (a.m 1:ℝ)*frac 1 (m.dist a.P (f.θ i)))
   (fun a _=>mul_nonneg (by positivity) (frac_nn _ _)) sub)
 rw[u.same_m t eq]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have a:=m.dist_symm cut2 _ (f.away u i)
 have b:=m.dist_symm (show cut (t.P+u.P) 1 from
  (by rw[add_comm];exact cut2.down (by omega))) _ (f.away t i)
 unfold frac
 exact sub_le_sub (le_min (min_le_left _ _) a) (le_min (min_le_left _ _) b)
end Curve.Forest
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem valBound51 [Infinite L] (q:s.marked51) (be:Exact g.b 1):f.V≤1:=by
 by_contra! h
 have K:3≤ B:=le_trans q.bds.1 s.rc
 have sq (z:L[X]):cut (g.a*z^4+g.b*z^2) 2:=by
  have d:cut (g.h.eval (s.P+z)) 2:=by
   by_cases pn:g.h.eval (s.P+z)=0
   ·rw[pn];exact dvd_zero _
   have hi:(1:ℝ)<((g.h.eval (s.P+z)).rootMultiplicity 0:ℝ):=by
    rw[f.val _ pn]
    exact h.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_left _ _))
   exact (cut_ord pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast hi:
    1<(g.h.eval (s.P+z)).rootMultiplicity 0))
  rw[g.h_add,add_assoc] at d
  exact d.flip.mp (s.cutR.down (by have:=q.bds.1;omega))
 have ex (c:L) (w:c≠0):Exact (C c) 0:=by
  refine ⟨by simp[cut],fun h=>?_⟩
  have e:=(cut_ord (C_ne_zero.mpr w)).mp h
  simp at e
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[←CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add] at e
 have a:=z.branch v e (B:=B) (by omega) (sq _) (sq _)
 have eq:=(sq (C 1)).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 have l:=eq.mp a
 exact be.strict ((cutB _ B).down (by omega))
theorem far51 (q:s.marked51) (ac:cut g.a 1) (be:Exact g.b 1) (i:Fin 4)
  (a:0< m.dist s.P (f.θ i)):1≤ m.dist s.P (f.θ i):=by
 by_contra! h
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have tn:0< t:=a
 have tl:t<1:=h
 have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
 have zn:z≠0:=f.away s i
 have r:=f.root i
 have v:emb L s.P+z=f.θ i:=by unfold z;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[←v] at r
 have eq:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at r
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at r
  rw[g.h_eval]
  simp only[map_add,map_mul,map_pow]
  linear_combination r
 have s1:=eq_neg_of_add_eq_zero_left eq
 rw[CharTwo.neg_eq] at s1
 have l:m.low z t:=Or.inr val.ge
 have H:m.low (emb L (g.h.eval s.P)+emb L g.a*z^4) (min 3 (1+4*t)):=by
  refine Measure.low.plus ?_ ?_
  ·apply (m.low_poly (s.cutR.down q.bds.1)).weaken
   norm_num
  apply ((m.low_poly ac).mul (l.pow 4)).weaken
  norm_num
 rw[s1] at H
 have bn:emb L g.b≠0:=fun v=>be.ne (Measure.injective (by rwa [map_zero]))
 have h:=H.bound (mul_ne_zero bn (pow_ne_zero _ zn))
 rw[m.prod bn (pow_ne_zero _ zn),m.pol be.ne,be.order,sq,m.prod zn zn,val] at h
 norm_num at h
 rcases h with lo|hi<;>linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
section
theorem part51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x≤2*min 1 (m.dist s.P (f.θ i))-1∨(x=0∧m.dist s.P (f.θ i)=0)):
  (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x≤0
 ·linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
 obtain lo|⟨zx,_⟩:=low
 ·have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
  have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have r:=f.save51 t p.hp i (q.stable key)
  have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
  linarith [p.refundLimit51 f s i t key.symm]
 linarith
include f in
theorem offset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
  (low:∀i,x i≤2*min 1 (m.dist s.P (f.θ i))-1∨(x i=0∧m.dist s.P (f.θ i)=0))
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.part51 f s q a i (x i) (low i))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
 have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem marked51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
  (alone:(∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1)):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases alone with le|⟨ac,bc⟩
 ·refine p.offset51 f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))≤3:=by exact_mod_cast le
  rw[Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
  norm_num
  linarith [mul_le_mul_of_nonneg_right h f.zero]
 refine p.offset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
 ·intro i
  rcases (m.dist_nn s.P (f.θ i)).eq_or_lt with z|pos
  ·exact Or.inr ⟨by rw[←z];norm_num,z.symm⟩
  rw[min_eq_left (f.far51 s q ac bc i pos)]
  exact Or.inl (by norm_num)
 have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 linarith [f.valBound51 s q bc,mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Forest
namespace Curve
variable (p:Forest g B) (s:g.Sect B)
theorem Forest.alone51 (q:s.marked51) (a:s∈p.S 0) (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3)
   :
  ((∑t∈p.S 0,t.m 0)≤3∨(cut g.a 1∧Exact g.b 1))∨(Exact g.a 1∧cut g.b 2):=by
 by_cases z:cut g.a 1∧Exact g.b 1
 ·exact Or.inl (Or.inr z)
 by_cases zz:Exact g.a 1∧cut g.b 2
 ·exact Or.inr zz
 left;left
 have c:g.c.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_zero_eq_eval_zero] using ho 0 0 (by decide)
 have b:g.b.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero_eq_eval_zero] using ho 0 2 (by decide)
 have Rh:residue g.h=C (g.a.eval 0)*X^4:=by simp[residue,Curve.h,b,c]
 have force (t:g.Sect B) (ht:t∈p.S 0):t.P.eval 0=0:=by
  have low:0< t.m 0:=(p.row 0).pos t ht
  have ev (A:L[X]) (low:(X-C (t.P.eval 0))^t.m 0∣A):A.eval (t.P.eval 0)=0:=by
   obtain ⟨r,rfl⟩:=low
   simp[zero_pow (show t.m 0≠0 by omega)]
  by_contra v
  have ag:g.a.eval 0=0:=by
   have h:=ev _ t.first_h
   rw[Rh,eval_mul,eval_C,eval_pow,eval_X] at h
   exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  have bc:cut g.b 1:=(cutB _ B).down q.bds.2.1
  have ac:cut g.a 1:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ag
  have be:cut g.b 2:=by
   by_contra e
   exact z ⟨ac,bc,e⟩
  have bd:g.b.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=be.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have ae:cut g.a 2:=by
   by_contra e
   exact zz ⟨⟨ac,e⟩,be⟩
  have ad:g.a.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=ae.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have w0:g.w.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_zero_eq_eval_zero] using fo 0 0 (by decide)
  have v0:g.v.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 2 (by decide)
  have cd:g.c.derivative.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 1 (by decide)
  have Rf:residue g.f=C (g.u.eval 0)*X^4:=by
   simp[residue,Curve.f,bd,w0,v0,cd,ad]
  have h:=ev _ t.first_f
  rw[Rf,eval_mul,eval_C,eval_pow,eval_X] at h
  have ud:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  rcases p.hp with fp|hp
  ·exact fp (by simp[Rf,ud])
  exact hp (by simp[Rh,ag])
 have single:p.S 0={s}:=by
  ext t
  rw[Finset.mem_singleton]
  exact ⟨fun ht=>(p.row 0).inj ht a (by simp[Sect.key0,force t ht,fit]),fun h=>h.symm ▸ a⟩
 rw[single,Finset.sum_singleton]
 simpa [Sect.m] using q.1.le
end Curve
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem bright51 (q:s.marked51) (ac:cut g.a 1) (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)≤1):
  4*m.dist s.P (f.θ i)≤f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tt:t≤1:=b
 have tn:0≤ t:=a.le
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
  rw[f.lateral51 s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:cut (horiz51 (g.h.eval s.P)) (max 4 (s.M 2)):=by
   rcases le_total (s.M 2) 4 with le|ge
   ·rw[max_eq_left le];exact xr51 (s.cutR.down qr) (by omega)
   rw[max_eq_right ge]
   exact horizCut51 (s.cutR.down (s.leR 2))
  have X1:cut (X:L[X]) 1:=by simp[cut]
  apply Measure.low.plus
  ·apply Measure.low.plus
   ·apply Measure.low.plus
    ·apply Measure.low.plus
     ·exact ((m.low_poly H).mul zt).weaken (by
      have u:(4:ℝ)≤(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
      linarith)
     have di:cut (g.D s.P) 2:=(cutB _ B).down q.2
     exact ((m.low_poly (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;linarith)
    have bi:cut g.b 1:=(cutB _ B).down qb
    exact ((m.low_poly (xr51 bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;linarith)
   have ei:cut (X*g.E s.P) 1:=by simp[cut]
   exact ((m.low_poly ei).mul (zt.pow 4)).weaken (by norm_num)
  exact ((m.low_poly (horizCut51 ac)).mul (zt.pow 5)).weaken (by norm_num;linarith)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.pol X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m) (s:g.Sect B)
section
theorem brightpart51 (q:s.marked51) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1):
  (∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+5*x≤5*f.F i+p.refund51 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.all51:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,best,bnd⟩:=p.best51 f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x≤0
 ·linarith [f.basic51 t p.hp i,p.refundNN51 f s i]
 have d:0< m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
 have e:0< m.dist t.P (f.θ i):=d.trans_le (best s sa)
 have key:s.key 0=t.key 0:=(s.keyeq t 0).mpr (m.dist_share (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
 have qt:=q.stable key
 have h:=min_le_min (le_refl (1:ℝ)) (best s sa)
 rcases le_total 1 (m.dist t.P (f.θ i)) with hi|lo
 ·have r:=f.save51 t p.hp i qt
  rw[min_eq_left hi] at r h
  linarith [p.refundLimit51 f s i t key.symm]
 apply le_trans _ (le_add_of_nonneg_right (p.refundNN51 f s i))
 apply (add_le_add (t.weighted51 p.hp 1 B _) le_rfl).trans
 have cut:min (B:ℝ) (m.dist t.P (f.θ i))≤1:=(min_le_right _ _).trans lo
 rw[t.low51 (show 1≤ B by omega) (by simpa using lo:m.dist t.P (f.θ i)≤((1:ℕ):ℝ)),
  Nat.cast_one,max_eq_left (sub_nonpos.mpr cut)]
 rw[t.fee_step,frac,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right lo]
 simp[Sect.fee,Sect.m,qt.1]
 linarith [f.bright51 t qt ac i e lo,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),best s sa]
include f in
theorem brightoffset51 [Infinite L] (q:s.marked51) (a:s∈p.S 0) (x:Fin 4→ℝ)
  (low:∀i,x i=min 1 (m.dist s.P (f.θ i))) (ac:cut g.a 1)
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V≤5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.flow51 f 1 p.unmarked51
 rw[p.base51 f 1 (by decide),ite_eq_left K,←Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.brightpart51 f s q a i (x i) (low i) ac)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,p.refundAll51 f s q] at r
 have t:10+(∑j∈Finset.range B,pay51 1 j*p.E j) ≤
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.cohort51 s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem correct51 [Infinite L] (q:s.marked51) (a:s∈p.S 0)
  (fit:s.P.eval 0=0)
  (fo:OrdinaryOrder g.f 3) (ho:OrdinaryOrder g.h 3):
  10+(∑j∈Finset.range B,pay51 1 j*∑t∈p.S j,(t.m j)^2) ≤
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.cohort51 s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.gap,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases p.alone51 s q a fit fo ho with alt|⟨ac,_⟩
 ·exact p.marked51 f s q a alt
 refine p.brightoffset51 f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) ac.low ?_
 have h:(∑t∈p.S 0,(t.m 0:ℝ))≤5:=by
  have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)≤5:=by unfold firstCap at u;split_ifs at u<;>omega
  exact_mod_cast v
 have lim:=f.cap
 rw[ite_eq_right ac.ne,ac.order,Nat.cast_one] at lim
 linarith [mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
end UnitBlockDarbouxBrightAll51

section UnitBlockDarbouxDues51
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
structure Scene (v:Curve K) (cap:ℕ) (h f:BiPoly K) where
 y:K
 plane:Plane51 h f
 root:∀a:K[X],a.derivative=0→∃z,a=z^2
 qf:bcut (v.f-f.comp (C (C y)+X)) (8*cap+100)
 qh:bcut (v.h-h.comp (C (C y)+X)) (8*cap+100)
namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)
def point:=C a.y+s.P
theorem ref {y0:K} (p:K[X]) (k:ℕ) (A B:BiPoly K) (w:ℕ)
  (e:bcut (A-B.comp (C (C y0)+X)) w):
  bcut (A.comp (C p+C (X^k)*X)-chart (C y0+p) k B) w:=by
 have eq:=e.comp (C p+C (X^k)*X)
 rw[sub_comp,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,←map_add] at eq
 exact eq
omit [CharP K 2] in
theorem keep {A:BiPoly K} (e:bcut (A-chart P k B) m) (x:bcut A m):
  order P k m B:=by
 rw[order,map_pow]
 exact (dvd_sub_right x).mp e
theorem gauge (j:ℕ) (jp:0< j) (jb:j≤ cap+1):
  Gauge h f (a.point s) j (s.M j):=by
 let z:BiPoly K:=C ((X:K[X])^j)*X
 have sz:bcut z j:=by unfold bcut z;rw[map_pow];exact dvd_mul_right _ _
 have top:s.M j≤ cap:=le_trans (s.leR j) s.rc
 have dh:=ref s.P j v.h h _ a.qh
 have df:=ref s.P j v.f f _ a.qf
 refine ⟨jp,keep (dh.down (by omega)) (s.h_j j z sz),?_⟩
 apply keep _ (s.f_j j z sz)
 apply bcut.down (n:=8*cap+100) _ (by omega)
 rw[drift,map_add,chartMul,chartApply _ _ (C _),C_comp,point,derivative_add,derivative_C,zero_add]
 have ok:bcut ((v.h.comp (C s.P+C (X^j)*X)-chart (C a.y+s.P) j h)*C s.P.derivative)
   (8*cap+100):=dvd_mul_of_dvd_left dh _
 convert df.add ok using 1
 unfold z
 ring
def atLevel (j:ℕ) (jp:0< j) (jb:j≤ cap+1):Patch h f where
 P:=a.point s
 depth:=j
 height:=s.M j
 W:=(fix a.plane (a.point s) a.root).choose
 good:=a.gauge s j jp jb
 fix:=(fix a.plane (a.point s) a.root).choose_spec
end Scene
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
variable (s t:g.Sect B)
theorem short51 (q:s.marked51) (a:s.m 1=1):
  s.r=4∧b g B=1∧s.M 2=4:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1= min s.r (min (Sect.a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2= min s.r (min (Sect.a g B+4*2) (min (b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 have st:s.M 1+s.m 1=s.M 2:=s.step 1
 omega
theorem unique51 (q:s.marked51) (h:s.key 0=t.key 0)
  (v:0< s.m 1) (w:0< t.m 1):s.key 1=t.key 1:=by
 by_contra z
 have e:Exact (s.P+t.P) 1:=⟨(s.keyeq t 0).mp h,fun x=>z ((s.keyeq t 1).mpr x)⟩
 have:=s.active t (show 0<1 by decide) e v w
 have:=q.1
 omega
theorem finish51 (a:s.m 1=1) (q:s.marked51) (h:s.key 0=t.key 0)
  (j:ℕ) (k:0< j) (pos:0< t.m j):
  j=1∧s.key 1=t.key 1∧t.M 2=4:=by
 have mono {k j:ℕ} (le:k≤ j):t.m j≤ t.m k:=by
  induction j,le using Nat.le_induction with
  | base=>rfl
  | succ i _ ih=>
   have z:=t.conc (i+1) (by omega)
   rw[Nat.add_sub_cancel] at z
   exact z.trans ih
 have eq:=s.unique51 t q h (by omega) (pos.trans_le (mono k))
 have ⟨r,_,e⟩:=t.short51 (q.stable h) ((t.same_m s eq.symm).trans a)
 have v:t.M 2+t.m 2=t.M 3:=t.step 2
 have:=t.leR 3
 by_cases u:j=1
 ·exact ⟨u,eq,e⟩
 have:=mono (show 2≤ j by omega)
 omega
end Curve.Sect
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
variable {P Q:K[X]} {i k m r:ℕ}
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
namespace Scene
variable (a:Scene v cap h f) (s:v.Sect cap)
theorem cover {c:K[X]} (q:s.marked51) (t:X*c=v.h.eval s.P):
  order (a.point s) 2 5 (h+C (X*c)):=by
 let z:BiPoly K:=C ((X:K[X])^2)*X
 have sz:bcut z 2:=by unfold bcut z;rw[map_pow];exact dvd_mul_right _ _
 have dh:=ref s.P 2 v.h h _ a.qh
 have b1:cut v.b 1:=(cutB _ cap).down q.bds.2.1
 apply keep (A:=v.h.comp (C s.P+z)+C (X*c))
 ·rw[map_add,chartApply _ _ (C _),C_comp,add_sub_add_right_eq_sub]
  exact dh.down (by omega)
 have e:=congrArg (fun p:BiPoly K=>p.comp z) s.shift_h
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at e
 have drop (A B C:BiPoly K):A+B+C+A=B+C:=by rw[add_assoc A B C,add_comm _ A,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[e,t,drop]
 have a0:cut v.a 0:=by simp[cut]
 have ua:bcut (C v.a*z^4) 5:=(a0.lift.mul (sz.pow 4)).down (by decide)
 have ub:bcut (C v.b*z^2) 5:=(b1.lift.mul (sz.pow 2)).down (by decide)
 exact ua.add ub
omit [CharP K 2] in
theorem axis {c:K[X]} (sz:(X:K[X])^3∣c):high (K:=K) 3 (φ c):=by
 obtain ⟨q,rfl⟩:=sz
 rw[map_mul]
 exact ((high.axis (K:=K) 3).mul (high.basic q)).down (by decide)
theorem cExist (q:s.marked51) (t:s.m 1=1):
  ∃ c:K[X],X^3∣c∧X*c=v.h.eval s.P:=by
 have cc:=s.cutR
 rw[(s.short51 q t).1] at cc
 obtain ⟨z,e⟩:=cc
 exact ⟨X^3*z,dvd_mul_right _ _,by rw[e];ring⟩
theorem share (t:v.Sect cap) (j:ℕ) (e:s.key j=t.key j):
  X^(j+1)∣a.point s-a.point t:=by
 rw[point,point,add_sub_add_left_eq_sub,CharTwo.sub_eq_add]
 exact (s.keyeq t j).mp e
end Scene
end
section
def earned (plan hit:Bool) (x t:ℕ):ℕ:=
 if plan then (if hit then 21 else 0)+6*x+t else (if hit then 20 else 0)+8*x
def rising (plan hit mode:Bool) (x j y:ℕ):ℕ:=
 fee (earned plan hit x (tStep mode j x)) (tStep mode j x) (rRate j x)
   (earned plan hit (x+y) (tStep mode (j+1) (x+y))) (tStep mode (j+1) (x+y)) (rRate (j+1) (x+y))
def stepDue (plan:Bool) (x t r:ℕ):ℕ:=
 fee 0 0 0 (earned plan false x t) t r
theorem stepBand (mode:Bool) (x j y:ℕ) (jy:j≤ x):
  let t:=tStep mode j x
  let r:=rRate j x
  let t':=tStep mode (j+1) (x+y)
  let r':=rRate (j+1) (x+y)
  t≤2*x∧r≤ x∧y≤2*(r'-r)∧2*(r'-r)≤ y+2 ∧
   3*y≤2*(t'-t)+1∧2*(t'-t)≤3*y+3:=by
 simp only[tStep,tRate,rRate]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem fixedBand (mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y):
  tStep mode j x≤ tStep mode (j+1) (x+y)∧rRate j x≤ rRate (j+1) (x+y):=by
 have:=stepBand mode x j y jy;dsimp only at this
 omega
theorem deltaFee (a b t r t' r':ℕ):
  fee a t r (a+b) (t+t') (r+r')≤fee 0 0 0 b t' r':=by
 unfold fee
 apply Finset.sum_le_sum
 intro i _
 apply Finset.sum_le_sum
 intro k _
 unfold tri
 apply Nat.div_le_div_right
 apply Nat.mul_le_mul<;>unfold need<;>simp only[mul_add]<;>omega
theorem changeFee (plan hit mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y):
  rising plan hit mode x j y ≤
   stepDue plan y (tStep mode (j+1) (x+y)-tStep mode j x) (rRate (j+1) (x+y)-rRate j x):=by
 obtain ⟨le,lr⟩:=fixedBand mode x j y jy yp
 obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le le
 obtain ⟨c,d⟩:=Nat.exists_eq_add_of_le lr
 have tight:=stepBand mode x j y jy;dsimp only at tight
 have eh:earned plan hit (x+y) (tStep mode j x+b)=
   earned plan hit x (tStep mode j x)+earned plan false y b:=by
  simp only[earned,Bool.false_eq_true,ite_false];split_ifs<;> omega
 rw[rising,stepDue,e,d,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,eh]
 apply deltaFee
end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 1850000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
theorem extraDue (x t r:ℕ) (xp:0< x) (x5:x≤5)
  (rl:x≤2*r) (ru:2*r≤ x+2) (tl:3*x≤2*t+1) (tu:2*t≤3*x+3):
  13*stepDue false x t r+12*stepDue true x t r≤1920*x^2:=by
 interval_cases x
 ·have u:1≤ t:=by omega
  have v:t≤3:=by omega
  have a:1≤ r:=by omega
  have b:r≤1:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:3≤ t:=by omega
  have v:t≤4:=by omega
  have a:1≤ r:=by omega
  have b:r≤2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:4≤ t:=by omega
  have v:t≤6:=by omega
  have a:2≤ r:=by omega
  have b:r≤2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:6≤ t:=by omega
  have v:t≤7:=by omega
  have a:2≤ r:=by omega
  have b:r≤3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 ·have u:7≤ t:=by omega
  have v:t≤9:=by omega
  have a:3≤ r:=by omega
  have b:r≤3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
theorem extraPrice (hit mode:Bool) (x j y:ℕ) (jy:j≤ x) (yp:0< y) (y5:y≤5):
  13*rising false hit mode x j y+12*rising true hit mode x j y ≤1920*y^2:=by
 apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (changeFee _ _ _ _ _ _ jy yp)) (Nat.mul_le_mul_left _ (changeFee _ _ _ _ _ _ jy yp)))
 have:=stepBand mode x j y jy;dsimp only at this
 exact extraDue _ _ _ yp y5 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxDues51

section UnitBlockDarbouxCellGarden51
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
section
def mode51 (hit:Bool) (n:ℕ):Bool:=(hit && decide (n=4)) || decide (n=3)
def billRate (hit:Bool) (n j M:ℕ):ℕ :=
 if hit∧n=3∧j=2∧M=4 then 7 else tStep (mode51 hit n) j M
def billMass (plan hit:Bool) (n j M:ℕ):ℕ :=
 if hit∧(n=4∨n=2)∧j=1 then (if n=2 then 26 else 45)
 else earned plan hit M (billRate hit n j M)
def last51 (m:ℕ→ℕ) (r cap:ℕ):ℕ :=
 (Finset.range cap).sup (fun i=>if m i< r then i+1 else 0)
def depth51 (hit:Bool) (m:ℕ→ℕ) (r cap:ℕ):ℕ :=
 max (if hit∧(m 1=4∨m 1=2) then 2 else 1) (last51 m r cap)
def rate51 (hit:Bool) (m:ℕ→ℕ) (r cap:ℕ):ℕ :=
 billRate hit (m 1) (depth51 hit m r cap) r
namespace CurveBill
variable (s:v.Sect cap)
theorem moves {i j:ℕ} (a:i≤ j):s.M i≤ s.M j:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact ih.trans (s.mono k)
theorem falls {i j:ℕ} (a:i≤ j):s.m j≤ s.m i:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact le_trans (s.conc (k+1) (by omega)) (by simpa)
theorem live (j:ℕ) (u:0< s.m j):j+1≤ s.M (j+1):=by
 induction j with
 | zero=>have:=s.step 0;rw[s.zero] at this;omega
 | succ j ih=>
  have h:=ih (u.trans_le (falls s (Nat.le_succ j)))
  have e:=s.step (j+1)
  omega
omit [CharP K 2] in
theorem lastBound:last51 s.M s.r cap≤ cap:=by
 apply Finset.sup_le
 intro i hi
 rw[Finset.mem_range] at hi
 split_ifs<;> omega
theorem cutAfter (i:ℕ) (l:last51 s.M s.r cap ≤ i):s.M i=s.r:=by
 apply le_antisymm (s.leR _)
 by_contra! less
 by_cases b:i< cap
 ·have e:=(Finset.sup_le_iff.mp l) (b:=i) (Finset.mem_range.mpr b)
  rw[ite_eq_left less] at e
  omega
 have:=moves s (le_of_not_gt b);rw[s.full] at this
 omega
theorem cutBefore (i:ℕ) (l:i< last51 s.M s.r cap):0< s.m i:= by
 by_contra! h
 have stop (j:ℕ) (a:i≤ j):s.M j=s.M i:= by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k le ih=>
   have:=falls s le
   rw[←s.step,ih,show s.m k=0 by omega,add_zero]
 have:=lastBound s
 have e:= stop cap (by omega)
 rw[s.full] at e
 apply (not_le_of_gt l)
 apply Finset.sup_le
 intro j _
 by_cases u:j < i
 ·split_ifs<;> omega
 rw[stop j (by omega),←e,ite_eq_right (lt_irrefl _)]
 omega
theorem done (hit:Bool) :
  let j:=depth51 hit s.M s.r cap
  0< j∧j≤ cap+1∧s.M j=s.r ∧
   (0< s.m (j-1)∨(hit∧((j=1∧s.M 1=0)∨(j=2∧(s.M 1=4∨s.M 1=2))))∨s.r=0):=by
 have first:=s.leR 1
 have lim:=s.rc
 have b:=lastBound s
 let j:=depth51 hit s.M s.r cap
 have lo:last51 s.M s.r cap≤ j:=le_max_right _ _
 have top:0< j∧j≤ cap+1:=by unfold j depth51;split_ifs<;> omega
 refine ⟨top.1,top.2,cutAfter s j lo,?_⟩
 by_cases eq:j=last51 s.M s.r cap
 ·exact Or.inl (cutBefore s (j-1) (by omega))
 have a:=cutAfter s (j-1) (by omega)
 right
 by_cases z:hit∧(s.M 1=4∨s.M 1=2)
 ·have hj:j=2:=by unfold j depth51 at *;rw[ite_eq_left z] at *;omega
  exact Or.inl ⟨z.1,Or.inr ⟨hj,z.2⟩⟩
 have hj:j=1:=by unfold j depth51 at *;rw[ite_eq_right z] at *;omega
 rw[hj,show 1-1=0 by decide,s.zero] at a
 exact Or.inr a.symm
end CurveBill
end
section
def bounty (grid:Bool) (n:ℕ) (off:Bool) :=
 if grid then
  if n=0 then 1260 else if n≤2 then 1324 else
  if n=5 then 2533 else if n=4∧off then 1852 else 1755
 else 0
def fit51 (grid:Bool) (p:K[X]):Bool:=grid && decide (p.eval 0=0)
structure Rack (K:Type) [Field K] where
 roots:Finset K
 bed:K→ Garden K (ℕ×K[X])
def Rack.cost (a:Rack K) := ∑k∈a.roots,(a.bed k).cost
def Rack.pays (a:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (mass rate:ℕ) :=
 ∃k∈a.roots,(a.bed k).serves (R51 h f) y (value51 h f d y) mass rate
def Rack.built (a:Bool→ Rack K) (grid:Bool) (b:Scene v cap h f)
  (d:Hasse E) (S:Finset (v.Sect cap)) :=
 ∀s∈S,∀y:E,V(y) f=V(y) h*d.d1 y→ high (8*cap+100) (y-φ (b.point s))→
  let hit:=fit51 grid s.P
  let t:=rate51 hit s.M s.r cap
  (hit=true∨0< s.r)→∀plan,(a plan).pays h f d y (earned plan hit s.r t) t
open B6401KerDOrders B6407Prefix
def Scene.inputs (v:Curve K) (grid:Bool) (n:ℕ) (off:Bool) :=
 v.a≠0∧v.Prim∧resultant v.f v.h 5 4≠0 ∧
 (grid=true→ v.Core n ∧
  (n=3→ OrdinaryOrder (B6407Prefix.corrected v.f v.h) 5) ∧
  (n=4 → off=false→ v.a.eval 0≠0→∃z:K,OrdinaryOrder (v.f+C (C z)*v.h) 5))
def Rack.contract (b:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
  (d:Hasse E) (S:Finset (v.Sect cap)) :=
 ∃a:Bool→ Rack K,13*(a false).cost+12*(a true).cost≤
  25*(bounty grid n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0) ∧
  Rack.built a grid b d S
end
section
theorem rateBand51 (mode:Bool) (j r:ℕ) (lo:2≤ j) (hi:j≤ r) :
  3*r≤2*tStep mode j r∧tStep mode j r≤2*r:=by
 simp only[tStep,tRate,rRate]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem rateBounds51 (hit:Bool) (s:v.Sect cap) (hp:v.Prim) :
  3*s.r≤2*rate51 hit s.M s.r cap∧rate51 hit s.M s.r cap≤2*s.r:=by
 let j:=depth51 hit s.M s.r cap
 have q:=CurveBill.done s hit
 change 0< j∧j≤ cap+1∧s.M j=s.r∧_ at q
 change 3*s.r≤2*billRate hit (s.M 1) j s.r∧billRate hit (s.M 1) j s.r≤2*s.r
 by_cases z:j=1
 ·have e:s.M 1=s.r:=by rw[←z];exact q.2.2.1
  have le:=s.le_first hp
  rw[Curve.Sect.m,s.zero,Nat.sub_zero,e] at le
  rw[z,e]
  generalize s.r=x at *
  interval_cases x<;>cases hit<;> decide +kernel
 have hi:j≤ s.r:=by
  rcases q.2.2.2 with pos|⟨_,u⟩|zero
  ·have l:=CurveBill.live s (j-1) pos
   rw[Nat.sub_add_cancel q.1] at l
   exact l.trans (s.leR _)
  ·have h:=s.leR 1
   omega
  have le:j≤1:=by
   have l:last51 s.M s.r cap≤1:=by
    apply Finset.sup_le
    intro i _
    rw[ite_eq_right (by rw[zero];omega:¬s.M i< s.r)]
    omega
   unfold j depth51
   have h:=s.leR 1
   split_ifs<;> omega
  omega
 unfold billRate
 split_ifs
 ·omega
 exact rateBand51 _ _ _ (by omega) hi
end
section
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
theorem gridMarked (u:Scene.inputs v grid n off) (s:v.Sect cap)
  (ht:fit51 grid s.P=true) (eq:s.M 1=3):s.marked51:=by
 simp only[fit51,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain ⟨core,co,_⟩:=u.2.2.2 ht.1
 have en:=core.first s ht.2
 rw[Curve.Sect.m,s.zero,Nat.sub_zero,eq] at en
 have o:=co en.symm
 have h:v.h.coeff 1=0:=by simp[Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
 have z:cut v.v 2:=by
  rw[cut,X_pow_dvd_iff]
  intro i hi
  have e:=o (i+1) 2 (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at e
  simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have b1:cut v.b 1:=(cutB _ cap).down (show 1≤ Curve.Sect.b v cap by have:=s.cb 1;omega)
 have x:cut s.P 1:=by rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ht.2
 have bi:cut (v.b*s.P).derivative 2:=by
  obtain ⟨p,hp⟩:=b1.mul x
  rw[hp,show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[cut,sq];exact dvd_mul_right _ _
 have K:=s.leR 1
 have:=s.rc
 exact ⟨eq,(z.add bi).toOrd (by omega)⟩
theorem markedLevel (u:Scene.inputs v grid n off) (s:v.Sect cap)
  (ht:fit51 grid s.P=true):s.M 1=n:=by
 simp only[fit51,Bool.and_eq_true,decide_eq_true_eq] at ht
 simpa [Curve.Sect.m] using (u.2.2.2 ht.1).1.first s ht.2
end
section
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
section
structure Stands (v:Curve K) (cap:ℕ) (grid:Bool) (n:ℕ) (off:Bool) where
 p:v.Forest cap
 u:Scene.inputs v grid n off
 added:ℕ→ Finset (v.Sect cap)
 zero:∀j s,s∈added j→ s.m j=0∧fit51 grid s.P=true∧((j=0∧n=0)∨(j=1∧(n=4∨n=2)))
 inj:∀j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(added j)
namespace Stands
variable (w:Stands v cap grid n off)
def all (j:ℕ):=w.p.S j ∪ w.added j
def cover (S:Finset (v.Sect cap)) := ∀s∈S,∀j,s.m j=0→ fit51 grid s.P=true→
 ((j=0∧n=0)∨(j=1∧(n=4∨n=2))) → ∃t∈w.added j,t.key j=s.key j
def keys:=(w.all 0).image (fun s=>s.P.eval 0)
def part (y:K) (j:ℕ):=(w.all j).filter (fun s=>s.P.eval 0=y)
theorem disj (j:ℕ):Disjoint (w.p.S j) (w.added j):=by
 apply Finset.disjoint_left.mpr
 intro s hs ht
 exact ((w.p.row j).pos s hs).ne' (w.zero j s ht).1
theorem unique (j:ℕ):Set.InjOn (fun s:v.Sect cap=>s.key j) ↑(w.all j):=by
 intro s hs t ht k
 change s.key j=t.key j at k
 have eq:=s.same_m t k
 rcases Finset.mem_union.mp hs with hs|hs<;>rcases Finset.mem_union.mp ht with ht|ht
 ·exact (w.p.row j).inj hs ht k
 ·have:= (w.p.row j).pos s hs;have:=(w.zero j t ht).1;omega
 ·have:= (w.p.row j).pos t ht;have:=(w.zero j s hs).1;omega
 exact w.inj j hs ht k
theorem once {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)):0< s.m j:= by
 rcases Finset.mem_union.mp hs with pos|z
 ·exact ((w.p.row _).pos s pos).trans_le (CurveBill.falls s (Nat.le_succ j))
 obtain ⟨_,u,k⟩:=w.zero _ s z
 have e:=markedLevel w.u s u
 rw[show j=0 by omega,Curve.Sect.m,s.zero,e]
 omega
theorem before {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)) :
  ∃t∈w.all j,t.key j=s.key j:=by
 obtain ⟨t,ht,u⟩:=(w.p.row j).cover s (w.once s hs)
 exact ⟨t,Finset.mem_union_left _ ht,u⟩
theorem firstKey {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
  s.P.eval 0=t.P.eval 0:=by
 have e:s.key 0=t.key 0:=(s.keyeq t 0).mpr (((s.keyeq t j).mp u).down (by omega))
 simpa only [Curve.Sect.key0,List.cons.injEq,and_true] using e
theorem included {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):s.P.eval 0∈w.keys:=by
 induction j generalizing s with
 | zero=>exact Finset.mem_image_of_mem _ hs
 | succ j ih=>
  obtain ⟨t,ht,u⟩:=w.before s hs
  rw[←firstKey u];exact ih t ht
theorem selects (p:v.Forest cap) (u:Scene.inputs v grid n off) (S:Finset (v.Sect cap)) :
  ∃w:Stands v cap grid n off,w.p=p∧w.cover S:=by
 let R (j:ℕ):=S.filter fun s=>s.m j=0∧fit51 grid s.P=true∧((j=0∧n=0)∨(j=1∧(n=4∨n=2)))
 have pick (j:ℕ):∃added⊆R j,Set.InjOn (fun s:v.Sect cap=>s.key j) ↑added ∧
   ∀s∈R j,∃t∈added,t.key j=s.key j:=by
  let W:=(R j).image (fun s=>s.key j)
  have ok (x:↥W):∃t∈R j,t.key j=x.val:=Finset.mem_image.mp x.property
  choose b hb e using ok
  refine ⟨W.attach.image b,?_,?_,?_⟩
  ·intro s hs
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   exact hb x
  ·intro s hs t ht he
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp ht
   exact congrArg b (Subtype.ext ((e x).symm.trans (he.trans (e y))))
  intro s hs
  let x:↥W:=⟨s.key j,Finset.mem_image_of_mem _ hs⟩
  exact ⟨b x,Finset.mem_image_of_mem _ (Finset.mem_attach _ x),e x⟩
 choose added sub inj cov using pick
 refine ⟨⟨p,u,added,fun j s h=>(Finset.mem_filter.mp (sub j h)).2,inj⟩,rfl,?_⟩
 exact fun s hs j eq ht hj=>cov j s (Finset.mem_filter.mpr ⟨hs,eq,ht,hj⟩)
end Stands
end
namespace Stands
variable (w:Stands v cap grid n off)
section
theorem reaches (S:Finset (v.Sect cap)) (cov:w.cover S)
  (s:v.Sect cap) (hs:s∈S) (u:fit51 grid s.P=true∨0< s.r) :
  let hit:=fit51 grid s.P
  ∃j≤ cap,depth51 hit s.M s.r cap=j+1∧∃t∈w.all j,t.key j=s.key j:=by
 let hit:=fit51 grid s.P
 let k:=depth51 hit s.M s.r cap
 obtain ⟨pk,kb,_,h⟩:=CurveBill.done s hit
 change 0< k at pk
 change k≤ cap+1 at kb
 refine ⟨k-1,by omega,Nat.sub_add_cancel pk |>.symm,?_⟩
 by_cases z:0< s.m (k-1)
 ·obtain ⟨t,ht,u⟩:=(w.p.row (k-1)).cover s z
  exact ⟨t,Finset.mem_union_left _ ht,u⟩
 have flag:hit=true∧((k=1∧s.M 1=0)∨(k=2∧(s.M 1=4∨s.M 1=2))):=by
  rcases h with l|l|l
  ·exact (z l).elim
  ·exact l
  have hu:hit=true:=u.resolve_right (by omega)
  have m0:s.M 1=0:=by have:=s.leR 1;omega
  have one:last51 s.M s.r cap≤1:=by
   apply Finset.sup_le
   intro i _
   rw[ite_eq_right (by rw[l];omega:¬s.M i< s.r)]
   omega
  have eq:k=1:=by unfold k depth51;rw[m0,ite_eq_right (by omega),max_eq_left one]
  exact ⟨hu,Or.inl ⟨eq,m0⟩⟩
 have:=markedLevel w.u s flag.1
 obtain ⟨t,ht,u⟩:=cov s hs (k-1) (by omega) flag.1 (by omega)
 exact ⟨t,Finset.mem_union_right _ ht,u⟩
theorem reachCap {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):j≤ cap:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=CurveBill.live s j (w.once s hs)
  exact (h.trans (s.leR _)).trans s.rc
theorem firstFit {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
  fit51 grid s.P=fit51 grid t.P:=by rw[fit51,fit51,firstKey u]
theorem firstMode {s t:v.Sect cap} {j:ℕ} (u:s.key j=t.key j) :
  s.M 1=t.M 1:=s.same t 1 (((s.keyeq t j).mp u).down (by omega))
theorem terminalPay (plan:Bool) (s:v.Sect cap) :
  let hit:=fit51 grid s.P
  let j:=depth51 hit s.M s.r cap
  billMass plan hit (s.M 1) j s.r=earned plan hit s.r (billRate hit (s.M 1) j s.r):=by
 dsimp only[billMass]
 split
 ·next h =>
   have hh:=h.2.2
   rw[depth51,ite_eq_left ⟨h.1,h.2.1⟩] at hh
   omega
 rfl
end
section
def mode (y:K):=decide (∃s∈w.all 0,s.P.eval 0=y∧mode51 (fit51 grid s.P) (s.M 1)=true)
theorem modeAt {j:ℕ} (s:v.Sect cap) (hs:s∈w.all j):w.mode (s.P.eval 0)=mode51 (fit51 grid s.P) (s.M 1):=by
 obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp (w.included s hs)
 have key (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0):u.key 0=s.key 0:=by
  simp[Curve.Sect.key0,v0]
 have same (u:v.Sect cap) (v0:u.P.eval 0=s.P.eval 0):
   mode51 (fit51 grid u.P) (u.M 1)=mode51 (fit51 grid s.P) (s.M 1):=by
  rw[firstFit (key u v0),firstMode (key u v0)]
 apply Bool.eq_iff_iff.mpr
 rw[mode,decide_eq_true_iff]
 constructor
 ·rintro ⟨u,_,e,a⟩
  rwa [same u e] at a
 exact fun h=>⟨t,ht,eq,(same t eq).trans h⟩
def narrow (grid:Bool) (x:K) (s:v.Sect cap) :=
 s.P.eval 0=x∧fit51 grid s.P=true∧s.marked51∧s.m 1=1
theorem narrowEq (s t:v.Sect cap) (x:K) (u:narrow grid x s) (b:narrow grid x t) :
  s.key 1=t.key 1:=by
 obtain ⟨es,_,qs,ms⟩:=u
 obtain ⟨et,_,_,mt⟩:=b
 exact s.unique51 t qs (by simp[Curve.Sect.key0,es,et]) (by omega) (by omega)
def chooseDial (grid:Bool) (v:Curve K) (cap:ℕ) (x:K) :=
 if u:∃s:v.Sect cap,narrow grid x s then
  (Scene.cExist _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose
 else 0
theorem specDial (x:K) :
  (X^3∣chooseDial grid v cap x)∧(chooseDial grid v cap x=0∧(¬ ∃s:v.Sect cap,narrow grid x s) ∨
   ∃s:v.Sect cap,narrow grid x s∧X*chooseDial grid v cap x=v.h.eval s.P):=by
 unfold chooseDial
 split
 ·next u=>
   have t:=(Scene.cExist _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose_spec
   exact ⟨t.1,Or.inr ⟨_,u.choose_spec,t.2⟩⟩
 exact ⟨dvd_zero _,Or.inl ⟨rfl,by assumption⟩⟩
end
section
def peer (grid:Bool) (j:ℕ) (s:v.Sect cap) :=
 fit51 grid s.P=true∧s.M 1=3∧j+1=2∧s.M (j+1)=4
theorem peerNarrow {j:ℕ} (s:v.Sect cap) (u:Scene.inputs v grid n off) (h:peer grid j s) :
  narrow grid (s.P.eval 0) s:=by
 obtain ⟨hit,eq,k,p⟩:=h
 have e:s.M 1+s.m 1=s.M 2:=s.step 1
 rw[k] at p
 exact ⟨rfl,hit,gridMarked u s hit eq,by omega⟩
theorem horizon (s:v.Sect cap) {j:ℕ} (hs:s∈w.all j) (jp:0< j)
  (t:v.Sect cap) (u:narrow grid (s.P.eval 0) t) :
  peer grid j s∧t.key 1=s.key 1:=by
 obtain ⟨e,ft,q,m⟩:=u
 have key:t.key 0=s.key 0:=by simp[Curve.Sect.key0,e]
 have fit:fit51 grid s.P=true:=(firstFit key).symm.trans ft
 have eq:s.M 1=3:=(firstMode key).symm.trans q.1
 have pos:0< s.m j:=by
  rcases Finset.mem_union.mp hs with a|a
  ·exact (w.p.row j).pos s a
  have:=(w.zero j s a).2.2
  have:=markedLevel w.u s fit
  omega
 obtain ⟨rfl,z,f⟩:=t.finish51 s m q key j jp pos
 exact ⟨⟨fit,eq,rfl,f⟩,z⟩
theorem plainBefore {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1)) :
  ¬peer grid j s:=by
 intro h
 have m:=(peerNarrow s w.u h).2.2.2
 obtain ⟨ht,k,z,eq⟩:=h
 have q:=s.short51 (gridMarked w.u s ht k) m
 have u:=w.once s hs
 have hit:=markedLevel w.u s ht
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp hs with b|b
  ·exact (w.p.row _).pos s b
  have:=(w.zero _ s b).2.2;omega
 have:=s.step (j+1)
 have:=s.leR (j+1+1)
 omega
theorem boundedBefore {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
  (nz:chooseDial grid v cap (s.P.eval 0)≠0) :
  tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1))≤3+rRate (j+1) (s.M (j+1)):=by
 obtain ⟨_,⟨z,_⟩|⟨t,u,_⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·exact (nz z).elim
 obtain ⟨⟨ht,k,m,_⟩,_⟩:=w.horizon s hs (Nat.succ_pos _) t u
 rw[show j=0 by omega,show 0+1=1 by decide,k,ht]
 decide
end
section
variable (a:Scene v cap h f)
def cell (a:Scene v cap h f) (grid plan:Bool) (j:ℕ) (s:v.Sect cap) :=
 if hj:j≤ cap then
  let x:=fit51 grid s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  (((a.atLevel s (j+1) (by omega) (by omega)).stamp (mode51 x H)
   (billMass plan x H (j+1) M)).bend
   (chooseDial grid v cap (s.P.eval 0)) (billRate x H (j+1) M))
 else empty K
theorem coreCell {j:ℕ} (plan:Bool) (s:v.Sect cap) (hj:j≤ cap) :
  let x:=fit51 grid s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  cell a grid plan j s =
  (((a.atLevel s (j+1) (by omega) (by omega)).stamp (mode51 x H)
   (billMass plan x H (j+1) M)).bend
   (chooseDial grid v cap (s.P.eval 0)) (billRate x H (j+1) M)):=by
 rw[cell,dite_eq_left hj]
theorem ties (p q:Stamp K) (h:p.link q) (c:K[X]) (sz:X^3∣c)
  (le:c≠0→ p.t≤3+p.r) (d:ℕ):(p.bend c p.t).link (q.bend c d):=by
 by_cases z:c=0
 ·subst c
  rw[p.bendZero _ rfl]
  refine ⟨h.step,h.share,?_,h.dw,?_,h.sw⟩
  ·simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.dg
  simpa only [Stamp.bend,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.sg
 exact p.bendLink q sz h (le z) d
theorem firstLink (plan:Bool) (s:v.Sect cap) :
  (empty K).link (cell a grid plan 0 s):=by
 rw[coreCell _ _ _ (Nat.zero_le cap)]
 apply Stamp.bendRoot _ (specDial _).1
 apply Patch.root
 rfl
theorem nextLink (plan:Bool) {j:ℕ} (s t:v.Sect cap) (hs:s∈w.all (j+1))
  (key:t.key j=s.key j) :
  (cell a grid plan j t).link (cell a grid plan (j+1) s):=by
 have hj:=w.reachCap s hs
 have d:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp key)
 have e:billRate (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))=
   tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right (w.plainBefore s hs)
 rw[coreCell _ _ _ (by omega:j≤ cap),coreCell _ _ _ hj,firstKey key,firstFit key,firstMode key,d,e,←d]
 refine ties _ _ ?_ _ (specDial _).1 ?_ _
 ·exact Patch.attach _ _ a.plane _ _ _ rfl (a.share s t _ key.symm)
 intro z
 have r:=w.boundedBefore s hs z
 rw[←d] at r
 exact r
end
section
variable (a:Scene v cap h f)
def entries (y:K) :=
 (Finset.range (cap+1)).biUnion fun j=>(w.part y j).image (Prod.mk j)
theorem memEntries (y:K) (j:ℕ) (s:v.Sect cap) :
  (j,s)∈w.entries y↔s∈w.all j∧s.P.eval 0=y:=by
 constructor
 ·intro h
  obtain ⟨i,_,e⟩:=Finset.mem_biUnion.mp h
  obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp e
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
  exact Finset.mem_filter.mp ht
 intro h
 exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ.mpr (w.reachCap _ h.1)),
  Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr h,rfl⟩⟩
def prev (plan:Bool) (j:ℕ) (s:v.Sect cap) :=
 match j with
 | 0=>empty K
 | i+1=>if hs:s∈w.all (i+1) then cell a grid plan i (w.before s hs).choose else empty K
def bed (plan:Bool) (y:K):Garden K (ℕ×v.Sect cap) where
 rows:=w.entries y
 prev:=fun i=>w.prev a plan i.1 i.2
 node:=fun i=>cell a grid plan i.1 i.2
 link:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,_⟩:=(w.memEntries y j s).mp h
  cases j with
  | zero=>exact firstLink a plan s
  | succ i=>
   dsimp only
   rw[prev,dite_eq_left hs]
   exact w.nextLink a plan s _ hs (w.before s hs).choose_spec.2
 before:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,he⟩:=(w.memEntries y j s).mp h
  cases j with
  | zero=>exact Or.inl rfl
  | succ i=>
   let t:=(w.before s hs).choose
   obtain ⟨ht,k⟩:=(w.before s hs).choose_spec
   right
   exact ⟨(i,t),(w.memEntries _ _ _).mpr ⟨ht,(firstKey k).trans he⟩,by simp[prev,hs,t]⟩
 H:=altered (w.mode y) h (chooseDial grid v cap y)
 sq:=by
  obtain ⟨z,e⟩:=tiltAtSq (w.mode y) h
  refine ⟨z+C (chooseDial grid v cap y),?_⟩
  rw[altered,e,CharTwo.add_sq]
end
end Stands
end
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxCellGarden51

section UnitBlockDarbouxReflectPay51
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Garden
variable {I J:Type} (p:Garden K I) (f:I→ J) (inj:Function.Injective f)
def replace (f:I→ J) (q:I→ Stamp K) (j:J):=
 if h:∃i,f i=j then q h.choose else empty K
include inj in
theorem replaceAt (q:I→ Stamp K) (i:I):replace f q (f i)=q i:=by
 have e:∃a,f a=f i:=⟨i,rfl⟩
 rw[replace,dite_eq_left e,inj e.choose_spec]
def relabel (inj:Function.Injective f):Garden K J where
 rows:=p.rows.image f
 prev:=replace f p.prev
 node:=replace f p.node
 link:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[replaceAt f inj,replaceAt f inj]
  exact p.link i hi
 before:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[replaceAt f inj]
  rcases p.before i hi with a|⟨j,hj,b⟩
  ·exact Or.inl a
  exact Or.inr ⟨f j,Finset.mem_image_of_mem _ hj,(replaceAt f inj _ _).trans b⟩
 H:=p.H
 sq:=p.sq
theorem relabelCost:(p.relabel f inj).cost=p.cost:=by
 simp only[cost,relabel]
 rw[Finset.sum_image inj.injOn]
 simp only[replaceAt f inj]
theorem relabelHit {R:BiPoly K} {y z:E} {m t:ℕ} (a:p.serves R y z m t):
  (p.relabel f inj).serves R y z m t:=by
 obtain ⟨i,hi,a⟩:=a
 refine ⟨f i,Finset.mem_image_of_mem _ hi,?_⟩
 simpa only [relabel,replaceAt f inj] using a
end Garden
namespace Stands
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
variable (y:FractionRing K[X])
include N in
theorem shortHit {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))) (peak:peer grid j s):
  (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
   (chooseDial grid v cap (s.P.eval 0))) d y:=by
 obtain ⟨sz,⟨_,no⟩|⟨t,nt,ht⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·exact (no ⟨s,peerNarrow s w.u peak⟩).elim
 have q:=(peerNarrow s w.u peak)
 obtain ⟨hts,eq,jq,_⟩:=peak
 obtain rfl:j=1:=by omega
 have s4:s.M (1+1)=4:=(s.short51 q.2.2.1 q.2.2.2).2.2
 have key:=narrowEq s t _ q nt
 have good:=rebase _ _ 2 5 _ (a.share s t _ key) (a.cover t nt.2.2.1 ht)
 have late:=high.chartOrder good hy
 rw[map_add,show V(y) (C (X*chooseDial grid v cap (s.P.eval 0)))=
  φ (X*chooseDial grid v cap (s.P.eval 0)) from eval₂_C φ y,map_mul] at late
 rw[coreCell _ _ _ (w.reachCap s hs),w.modeAt s hs,hts,eq,s4]
 refine Patch.peakHit N (a.atLevel s (1+1) (by decide) (Nat.succ_le_succ (w.reachCap _ hs))) y
  a.plane (billMass plan true 3 (1+1) 4) dy hy (Scene.axis sz) ?_ late
 change 3=rRate (1+1) (s.M (1+1))
 rw[s4];decide
include N in
theorem cellHit {j:ℕ} (plan:Bool) (s:v.Sect cap) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.point s))):
  (cell a grid plan j s).hit h f (altered (w.mode (s.P.eval 0)) h
   (chooseDial grid v cap (s.P.eval 0))) d y:=by
 by_cases peak:peer grid j s
 ·exact w.shortHit N a y plan s hs dy hy peak
 have e:billRate (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))=
   tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right peak
 rw[coreCell _ _ _ (w.reachCap s hs),w.modeAt s hs,e]
 obtain ⟨sz,⟨z,_⟩|⟨t,nt,_⟩⟩:=specDial (grid:=grid) (cap:=cap) (v:=v) (s.P.eval 0)
 ·let u:=a.atLevel s (j+1) (by omega) (Nat.succ_le_succ (w.reachCap _ hs))
  let mode:=mode51 (fit51 grid s.P) (s.M 1)
  let pay:=billMass plan (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1))
  rw[z,altered,map_zero,zero_pow (by decide:2≠0),add_zero]
  change ((u.stamp mode pay).bend 0 (u.stamp mode pay).t).hit h f (tiltAt mode h) d y
  rw[(u.stamp mode pay).bendZero _ rfl]
  exact Patch.hit N u y a.plane mode pay dy hy
 have jz:j=0:=by
  by_contra! h
  exact peak (w.horizon s hs (Nat.pos_of_ne_zero h) t nt).1
 obtain ⟨key,ft,q,_⟩:=nt
 have eq:t.key 0=s.key 0:=by simp[Curve.Sect.key0,key]
 have first:s.M 1=3:=(firstMode eq).symm.trans q.1
 have hit:fit51 grid s.P=true:=(firstFit eq).symm.trans ft
 refine Patch.shiftedHit N (a.atLevel s (j+1) (by omega) (Nat.succ_le_succ (w.reachCap _ hs))) y
  a.plane (mode51 (fit51 grid s.P) (s.M 1)) (billMass plan (fit51 grid s.P) (s.M 1) (j+1) (s.M (j+1)))
  dy hy (Scene.axis sz) ?_
 change tStep (mode51 (fit51 grid s.P) (s.M 1)) (j+1) (s.M (j+1))≤3+rRate (j+1) (s.M (j+1))
 rw[jz,show 0+1=1 by decide,first,hit];decide
end
section
variable (w:Stands v cap grid n off)
variable (a:Scene v cap h f)
def tag (u:ℕ×v.Sect cap):=(u.1,u.2.P)
theorem tagInj:Function.Injective (tag (v:=v) (cap:=cap)):=by
 rintro ⟨i,s⟩ ⟨j,t⟩ h
 obtain ⟨rfl,e⟩:=Prod.mk.inj h
 dsimp only at e
 cases s;cases t;dsimp only at e;congr
def rack (plan:Bool):Rack K where
 roots:=w.keys
 bed:=fun y=>(w.bed a plan y).relabel tag tagInj
theorem near {y:E} {p q:K[X]} {i:ℕ} (u:high i (y-φ p)) (e:X^i∣q-p):
  high i (y-φ q):=by
 have v:high i (φ q-φ p):=by
  obtain ⟨r,f⟩:=e
  rw[←map_sub,f,map_mul]
  exact ((high.axis (K:=K) i).mul (high.basic r)).down (by omega)
 simpa only [sub_sub_sub_cancel_right] using u.sub v
theorem matchAt (plan:Bool) (s t:v.Sect cap) (j:ℕ) (u:j≤ cap)
  (key:t.key j=s.key j)
  (last:depth51 (fit51 grid s.P) s.M s.r cap=j+1):
  let k:=cell a grid plan j t
  let x:=fit51 grid s.P
  let r:=rate51 x s.M s.r cap
  k.mass=earned plan x s.r r∧k.t=r:=by
 let x:=fit51 grid s.P
 have eq:t.M (j+1)=s.r:=(t.same s _ ((t.keyeq s j).mp key)).trans
  (by rw[←last];exact (CurveBill.done s x).2.2.1)
 have pay:=terminalPay (grid:=grid) plan s
 dsimp only[rate51] at *
 rw[last] at pay
 rw[coreCell _ _ _ u,firstFit key,firstMode key,eq,pay,last]
 exact ⟨rfl,rfl⟩
include N in
theorem built (S:Finset (v.Sect cap)) (cov:w.cover S):Rack.built (w.rack a) grid a d S:=by
 intro s hs y dy hy hit t u plan
 obtain ⟨j,hj,e,Q,hQ,key⟩:=w.reaches S cov s hs u
 let x:=Q.P.eval 0
 have l:=near (hy.down (show j+1≤8*cap+100 by omega)) (a.share Q s j key)
 have good:=w.cellHit N a y plan Q hQ dy l
 obtain ⟨eq1,eq2⟩:=matchAt (grid:=grid) a plan s Q j hj key e
 refine ⟨x,w.included Q hQ,?_⟩
 refine (w.bed a plan x).relabelHit tag tagInj ?_
 exact ⟨(j,Q),(w.memEntries _ _ _).mpr ⟨hQ,rfl⟩,eq1,eq2,good⟩
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
def cfee (plan hit:Bool) (H j x z:ℕ):ℕ:=
 fee (if j=0 then 0 else billMass plan hit H j x)
   (if j=0 then 0 else billRate hit H j x)
   (if j=0 then 0 else rRate j x)
   (billMass plan hit H (j+1) z) (billRate hit H (j+1) z) (rRate (j+1) z)
def cost (grid plan:Bool) (j:ℕ) (s:v.Sect cap):=
 cfee plan (fit51 grid s.P) (s.M 1) j (s.M j) (s.M (j+1))
def mix (grid:Bool) (j:ℕ) (s:v.Sect cap):=
 13*cost grid false j s+12*cost grid true j s
theorem standard (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all j):
  (w.prev a plan j s).charge (cell a grid plan j s)=cost grid plan j s:=by
 have b:=w.reachCap _ hs
 rw[coreCell _ _ _ b]
 cases j with
 | zero=>rfl
 | succ j=>
  have h:=(w.before s hs).choose_spec
  let t:=(w.before s hs).choose
  have e:t.M (j+1)=s.M (j+1):=t.same s _ ((t.keyeq s j).mp h.2)
  rw[prev,dite_eq_left hs,coreCell _ _ _ (by omega:j≤ cap),
   firstFit h.2,firstMode h.2,e]
  simp only[Stamp.charge,Stamp.bend,Patch.stamp,Scene.atLevel,cost,cfee,Nat.succ_ne_zero,ite_false]
  rw[e]
theorem bedCost (plan:Bool) (x:K):
  (w.bed a plan x).cost=∑j∈Finset.range (cap+1),∑s∈w.part x j,cost grid plan j s:=by
 have pair:Set.PairwiseDisjoint (↑(Finset.range (cap+1)):Set ℕ)
   (fun j=>(w.part x j).image (Prod.mk j)):=by
  intro i _ j _ ij
  apply Finset.disjoint_left.mpr
  intro k s t
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp s
  obtain ⟨_,_,e⟩:=Finset.mem_image.mp t
  exact ij (Prod.mk.inj e).1.symm
 simp only[Garden.cost,bed,entries]
 rw[Finset.sum_biUnion pair]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.sum_image (fun _ _ _ _ e=>(Prod.mk.inj e).2)]
 exact Finset.sum_congr rfl fun s hs=>w.standard a plan j s (Finset.mem_filter.mp hs).1
theorem rackCost (plan:Bool):
  (w.rack a plan).cost=∑j∈Finset.range (cap+1),∑s∈w.all j,cost grid plan j s:=by
 simp only[Rack.cost,rack,Garden.relabelCost,bedCost]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 simp only[part,Finset.sum_filter]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro s hs
 rw[Finset.sum_ite_eq,ite_eq_left (w.included s hs)]
theorem costTotal:
  13*(w.rack a false).cost+12*(w.rack a true).cost=
   ∑j∈Finset.range (cap+1),∑s∈w.all j,mix grid j s:=by
 simp only[rackCost,mix,Finset.sum_add_distrib,Finset.mul_sum]
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
theorem usual (plan:Bool) (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
  (no4: ¬ (fit51 grid s.P=true∧(s.M 1=4∨s.M 1=2)∧j=0))
  (notop:¬peer grid (j+1) s):
  cost grid plan (j+1) s=rising plan (fit51 grid s.P)
   (mode51 (fit51 grid s.P) (s.M 1)) (s.M (j+1)) (j+1) (s.m (j+1)):=by
 have v:¬ (fit51 grid s.P=true∧(s.M 1=4∨s.M 1=2)∧j+1=1):=by
  rintro ⟨x,y,z⟩;exact no4 ⟨x,y,by omega⟩
 have lo:=w.plainBefore s hs
 unfold cost cfee rising billMass billRate
 unfold peer at lo notop
 simp only[Nat.succ_ne_zero,ite_false,v,lo,notop,show j+1+1≠1 by omega,
  and_false,ite_false]
 rw[s.step (j+1)]
theorem ordinary (j:ℕ) (s:v.Sect cap) (hs:s∈w.all (j+1))
  (no4: ¬ (fit51 grid s.P=true∧(s.M 1=4∨s.M 1=2)∧j=0))
  (notop:¬peer grid (j+1) s):
  mix grid (j+1) s≤1920*(s.m (j+1))^2:=by
 rw[mix,w.usual false j s hs no4 notop,w.usual true j s hs no4 notop]
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp hs with x|x
  ·exact (w.p.row _).pos s x
  obtain ⟨_,u,k⟩:=w.zero _ s x
  have e:=markedLevel w.u s u
  exact (no4 ⟨u,by omega,by omega⟩).elim
 exact extraPrice _ _ _ _ _ (CurveBill.live s j (w.once s hs)) pos (s.upper51 w.p.hp _)
theorem second (s:v.Sect cap) (hs:s∈w.all 1)
  (ht:fit51 grid s.P=true) (eq:s.M 1=3):
  mix grid 1 s≤1600*(s.m 1)^2:=by
 have lp:0< s.m 1:=by
  rcases Finset.mem_union.mp hs with x|x
  ·exact (w.p.row _).pos s x
  have:=w.zero _ s x
  have:=markedLevel w.u s ht;omega
 have hi:=(gridMarked w.u s ht eq).bds.2.2
 have st:=s.step 1
 unfold mix cost
 rw[ht,eq,←st,eq]
 rcases (show s.m 1=1∨s.m 1=2 by omega) with u|u<;>rw[u]<;> decide +kernel
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
def budget (j:ℕ) (s:v.Sect cap):=320*(pay51 1 j*(s.m j)^2)
def hitSet (j:ℕ):=(w.all j).filter (fun s=>fit51 grid s.P=true)
theorem lowFirst (x:ℕ) (le:x≤5):
  13*cfee false false x 0 0 x+12*cfee true false x 0 0 x≤1600*x^2:=by
 interval_cases x<;>decide +kernel
theorem hitFirst (x:ℕ) (le:x≤5) (k:x≠3) (v:x≠4) (v2:x≠2) (off:Bool):
  13*cfee false true x 0 0 x+12*cfee true true x 0 0 x≤
   1600*x^2+25*bounty true x off:=by
 interval_cases x<;>cases off<;> first|contradiction|decide +kernel
include w in
theorem early (s:v.Sect cap) (miss:fit51 grid s.P=false):
  mix grid 0 s≤ budget 0 s:=by
 have h:=s.le_first w.p.hp
 rw[Curve.Sect.m,s.zero,Nat.sub_zero] at h
 simp only[mix,cost,budget,miss,s.zero,Curve.Sect.m,Nat.sub_zero]
 rw[show 0+1=1 by decide]
 have z:=lowFirst (s.M 1) h
 rw[show pay51 1 0=5 from rfl]
 omega
theorem late {j:ℕ} (s:v.Sect cap) (hs:s∈w.all (j+1))
  (ok:fit51 grid s.P=false∨j≠0∨(n≠3∧n≠4∧n≠2)):
  mix grid (j+1) s≤ budget (j+1) s:=by
 have v: ¬ (fit51 grid s.P=true∧(s.M 1=4∨s.M 1=2)∧j=0):=by
  rintro ⟨ft,eq,rfl⟩
  have e:=markedLevel w.u s ft
  rcases ok with a|a|a<;>first|contradiction|omega|simp_all
 have h: ¬peer grid (j+1) s:=by
  rintro ⟨ft,eq,k,_⟩
  have e:=markedLevel w.u s ft
  rcases ok with a|a|a<;>first|omega|simp_all
 rw[budget,show pay51 1 (j+1)=6 by unfold pay51;split_ifs<;> omega]
 have:=w.ordinary j s hs v h
 omega
theorem rowBound (j:ℕ):
  (∑s∈w.all j,mix grid j s)+(∑s∈w.hitSet j,budget j s)≤
  (∑s∈w.all j,budget j s)+(∑s∈w.hitSet j,mix grid j s):=by
 simp only[hitSet,Finset.sum_filter,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro s hs
 cases e:fit51 grid s.P
 ·simp only[Bool.false_eq_true,ite_false,add_zero]
  cases j with
  | zero=>exact w.early s e
  | succ i=>exact w.late s hs (Or.inl e)
 simp only[ite_true,add_comm];exact le_rfl
theorem rowDeep (j:ℕ):
  (∑s∈w.all (j+2),mix grid (j+2) s) ≤ ∑s∈w.all (j+2),budget (j+2) s:=by
 exact Finset.sum_le_sum (fun s hs=>w.late s hs (Or.inr (Or.inl (by omega))))
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
def premiumCost (j:ℕ):= ∑s∈w.hitSet j,mix grid j s
def premiumBase (j:ℕ):= ∑s∈w.hitSet j,budget j s
def gross:=320*(∑j∈Finset.range cap,pay51 1 j*∑s∈w.p.S j,(s.m j)^2)
theorem finalEnd:w.all (cap+1)=∅ :=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have:=w.reachCap _ hs;omega
theorem atEnd:w.p.S cap=∅ :=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have h:=CurveBill.live s cap ((w.p.row cap).pos s hs)
 have:=s.leR (cap+1)
 have:=s.rc;omega
theorem budgetAll (j:ℕ):
  (∑s∈w.all j,budget j s)=320*(pay51 1 j*∑s∈w.p.S j,(s.m j)^2):=by
 rw[all,Finset.sum_union (w.disj j),Finset.sum_eq_zero (s:=w.added j)
  (fun s h=>by simp[budget,(w.zero _ s h).1]),add_zero]
 simp only[budget,Finset.mul_sum]
theorem grossAll:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,budget j s)=w.gross:=by
 rw[Finset.sum_range_succ,w.finalEnd,Finset.sum_empty,add_zero]
 rw[Finset.sum_range_succ,w.budgetAll cap,w.atEnd,Finset.sum_empty,mul_zero,mul_zero,add_zero]
 simp only[w.budgetAll,gross,Finset.mul_sum]
theorem paidAll:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,mix grid j s)=
   13*(w.rack a false).cost+12*(w.rack a true).cost:=by
 rw[Finset.sum_range_succ,w.finalEnd,Finset.sum_empty,add_zero,w.costTotal a]
theorem compare:
  13*(w.rack a false).cost+12*(w.rack a true).cost+w.premiumBase 0+w.premiumBase 1 ≤
    w.gross+w.premiumCost 0+w.premiumCost 1:=by
 rw[←w.paidAll a,←w.grossAll,Finset.sum_range_succ',Finset.sum_range_succ',
  Finset.sum_range_succ',Finset.sum_range_succ']
 have h:=Finset.sum_le_sum (s:=Finset.range cap) fun j _=>w.rowDeep j
 have b:=w.rowBound 0
 have c:=w.rowBound 1
 unfold premiumBase premiumCost
 simp only[Nat.add_assoc,Nat.reduceAdd]
 omega
end
section
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
theorem firstSolo (s:v.Sect cap) (hs:s∈w.hitSet 0):w.hitSet 0={s}:=by
 ext t;rw[Finset.mem_singleton]
 constructor
 ·intro ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  obtain ⟨sa,sk⟩:=Finset.mem_filter.mp hs
  apply w.unique 0 ta sa
  simp only[fit51,Bool.and_eq_true,decide_eq_true_eq] at tk sk
  simp[Curve.Sect.key0,tk.2,sk.2]
 exact fun h=>h.symm ▸ hs
theorem noHit (e:w.hitSet 0=∅):
  w.premiumCost 0=0∧w.premiumCost 1=0:=by
 have b:w.hitSet 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  obtain ⟨u,h⟩:=Finset.mem_filter.mp hs
  obtain ⟨t,ht,key⟩:=w.before s u
  have r:t∈w.hitSet 0:=Finset.mem_filter.mpr ⟨ht,(firstFit key).trans h⟩
  simp[e] at r
 simp[premiumCost,e,b]
theorem firstStatus (s:v.Sect cap) (hs:s∈w.hitSet 0):
  grid=true∧s.P.eval 0=0∧s.M 1=n∧n≤5:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=markedLevel w.u s v
 simp only[fit51,Bool.and_eq_true,decide_eq_true_eq] at v
 exact ⟨v.1,v.2,eq,(w.u.2.2.2 v.1).1.top⟩
theorem lit (s:v.Sect cap) (hs:s∈w.hitSet 0):
  w.premiumCost 0=13*cfee false true n 0 0 n+12*cfee true true n 0 0 n ∧
  w.premiumBase 0=1600*n^2:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=markedLevel w.u s v
 simp only[premiumCost,premiumBase,w.firstSolo s hs,Finset.sum_singleton,mix,cost,budget,
  v,show 0+1=1 by decide,eq,s.zero,show pay51 1 0=5 from rfl,Curve.Sect.m,Nat.sub_zero]
 constructor<;>first|trivial|ring
def balanced:=
 w.gross+w.premiumCost 0+w.premiumCost 1 ≤
  25*(bounty grid n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)+w.premiumBase 0+w.premiumBase 1
theorem plain
  (b:w.gross≤1600*(resultant v.f v.h 5 4).rootMultiplicity 0)
  (s:v.Sect cap) (hs:s∈w.hitSet 0) (n3:n≠3) (n4:n≠4) (n2:n≠2):w.balanced:=by
 obtain ⟨ft,_,_,le⟩:=w.firstStatus s hs
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have hc:=hitFirst n le n3 n4 n2 off
 have sec:w.premiumCost 1≤ w.premiumBase 1:=by
  exact Finset.sum_le_sum (fun t ht=>w.late (j:=0) t (Finset.mem_filter.mp ht).1
   (Or.inr (Or.inr ⟨n3,n4,n2⟩)))
 unfold balanced
 subst grid
 omega
end
end Stands
end Grove
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 640000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def paidUp (P:Rack K) (h f:BiPoly K) (d:Hasse E) (y:E) (S T:ℕ):=
  P.pays h f d y S T∨(S=0∧high 0 y)
omit [CharP K 2] in
theorem easy {y:E} (hy:high 0 y) (p l r:BiPoly K):high 0 (V(y) p+V(y) l*V(y) r):=by
  have u:=high.ev hy p
  have v:=high.ev hy l
  have z:=high.ev hy r
  have a:=high.mul v z
  exact high.add u a
omit [FiniteDimensional K M] in
include N in
theorem zeroOrders (F:Box K M) (u:M) (h f:BiPoly K) {y:E} (hy:high 0 y) (T:ℕ):
  orders44 F h f d u y 0 T:=by
  have r (j:Fin 3):high 0 (row F u y (V(y) (R51 h f)) j):=by
   unfold row
   have e:=easy hy (F j 0 u) (F j 1 u) (R51 h f)
   exact e
  have z:high 0 (value51 h f d y):=by
   unfold value51
   have e:=(((hy.ev h).pow 3).mul (hy.reg2 N)).add (hy.ev (S51 h f))
   exact e
  intro i
  simp only[Nat.zero_sub,mul_zero]
  have a1:=high.mul (r 1) (high.pow z 4)
  have a2:=high.mul (r 2) (high.pow z 8)
  have b1:=high.add (r 0) a1
  have b2:=high.add b1 a2
  fin_cases i
  ·exact b2
  ·exact r 1
include N a in
theorem reserveUp [IsAlgClosed K] (P:Rack K) (h f:BiPoly K) (r m:K[X]):
  Budget K P.cost (fun u=>∀(y:E) (S T:ℕ),paidUp P h f d y S T→
   orders44 (upper q w H z δ r m h f) h f d u y S T):=by
  have b:=Budget.all P.roots (fun i _=>(P.bed i).reserve
    (upper q w H z δ r m h f) (a.pure _ _ _ _) (R51 h f))
  refine b.map ?_
  intro u hu y S T hp
  rcases hp with ⟨i,hi,c⟩|⟨rfl,hy⟩
  ·exact hu i hi y (value51 h f d y) S T c
  ·exact zeroOrders N _ _ _ _ hy _
end Mirror51
end Sections51
end
end
section
set_option maxHeartbeats 320000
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
def earns44 (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
   (r B t:K[X]) (dL:Hasse EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D ∧
   t∣B∧P.provided h f (r*t) dL y A F∧paidUp R h' f' dL (revTag w (σ y)) C G ∧
   S+2*z+4≤A+C+38*c∧F+G≤ T
def work44 (P:Planting L I J) (R:Rack L) (h f:BiPoly K) (h' f':BiPoly L)
   (r m:K[X]) (dL:Hasse EL) (q:Layout) (w H z δ:ℕ) (u:q.space L):=
  (∀i∈P.rows,P.collects q (μ r) (μ m) (h.map μ) (f.map μ) dL i u) ∧
   (∀(x:EL) (S T:ℕ),paidUp R h' f' dL x S T→
    orders44 (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u x S T)
include NL a v in
theorem reserve44' (P:Planting L I J) (R:Rack L) (r m:K[X]):
  Budget L (P.cost+R.cost) (work44 P R h f h' f' r m dL q w H z δ):=
  (P.reserve q (μ r) (μ m) (h.map μ) (f.map μ) v.pl dL).add
   (reserveUp NL a R h' f' (μ r) (μ m))
include N NL a v in
theorem pay44 (P:Planting L I J) (R:Rack L) {k S T cut:ℕ} (kp:0< k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:equiv44 h f y dL) (st:4*T≤ S)
  (red:B.natDegree+cut≤q.D)
  (p₀:2*q.L+12*q.D<2*S+60*z+64*cut)
  (p₁:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+60*z)
  (ok:earns44 P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (pad:∀a∈U,q.Padded68 (μ t) a) (all:∀u∈U,work44 P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=value51 h f d y
  let V:=q.projSub (K:=K) U
  (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.four y a.val):=by
  obtain ⟨c,X₀,Y₀,X₁,Y₁,bd,tb,⟨B',fee,sc⟩,up,lower,cap⟩:=ok
  obtain ⟨A₀,n₀,c₀,d₀,v₀⟩:=B'.realize fee 0
  obtain ⟨A₁,n₁,c₁,d₁,v₁⟩:=B'.realize fee 4
  refine clipTall N NL a v kp tb tn tz tt md rn bn rd bd dy n₀ n₁ c₀ c₁
    (S:=X₁) (T:=Y₁) ?_ ?_ U pad ?_ (fun u hu=>(all u hu).2 _ _ _ up)
  ·norm_num[tilt44,cut44];omega
  ·norm_num[tilt44,cut44];omega
  intro u hu
  have e (x:L) (hx:x∈B'.sites):=P.yield51 NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (all _ hu).1 (σ y) _ _ (sc x hx)
  refine ⟨v₀ _ ?_,v₁ _ ?_⟩
  ·intro x hx;simpa only [Bill.scale,zero_mul,Nat.sub_zero] using (e x hx).1
  ·exact fun x hx=>(e x hx).2
end Mirror51
end Sections51
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxReflectPay51

section UnitBlockDarbouxSceneLoad51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve
theorem initialFour51 {u q:L[X]} {i:ℕ} (h:cut q i):
  (u*q).coeff i=u.eval 0*q.coeff i:=by
  obtain ⟨r,rfl⟩:=h
  rw[mul_left_comm u]
  have d (p:L[X]):(X^i*p).coeff i=p.eval 0:=by
   simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p i 0
  rw[d,d,eval_mul]
theorem scaleFour51 {P:BiPoly L} (h:OrdinaryOrder P 4) (q:L[X])
  (i j:ℕ) (l:i+j=4):
  ((C q*P).coeff j).coeff i=q.eval 0*(P.coeff j).coeff i:=by
  rw[coeff_C_mul]
  exact initialFour51 ((coef_ord h j).down (by omega))
theorem vanishFour51 {P:BiPoly L} (h:OrdinaryOrder P 4)
  (hy:∀j,j%2=1→ P.coeff j=0):
  OrdinaryOrder (dXBi P) 4:=by
  intro i j ij
  rw[coeff_dXBi,coeff_derivative]
  by_cases e:i+1+j<4
  ·rw[h _ _ e,zero_mul]
  by_cases v:j%2=1
  ·rw[hy j v,coeff_zero,zero_mul]
  have c:(i+1)%2=0:=by omega
  rw[←Nat.cast_succ,CharTwo.natCast_eq_mod,c,Nat.cast_zero,mul_zero]
theorem tilted51 (a:g.Core 4) {δ U V:L[X]} (dn:δ.eval 0 ≠0) (un:U.eval 0=0)
  (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  refine ⟨V.eval 0/δ.eval 0,?_⟩
  have o:=vanishFour51 a.ph (by
   intro j h
   have w:j≠4:=by omega
   have v:j≠2:=by omega
   have s:j≠0:=by omega
   simp[Curve.h,coeff_C,s,v,w])
  intro i j ij
  rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  by_cases r:i+j<4
  ·rw[a.pf i j r,a.ph i j r,mul_zero,zero_add]
  have l:i+j=4:=by omega
  have ep:=congrArg (fun P:BiPoly L=>(P.coeff j).coeff i) eq
  simp only[coeff_add,scaleFour51 a.pf _ _ _ l,scaleFour51 a.ph _ _ _ l,
    scaleFour51 o _ _ _ l,un,zero_mul,zero_add] at ep
  have kill:((X*(C δ*dXBi g.h)).coeff j).coeff i=0:=by
   cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,coeff_C_mul]
    apply X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (coef_ord o j) δ)
    omega
  rw[kill] at ep
  apply mul_left_cancel₀ dn
  rw[mul_zero,mul_add,←mul_assoc,mul_div_cancel₀ _ dn]
  exact ep
theorem dxEqFour51 (g:Curve L):g.f.derivative=dXBi g.h:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext
  intro k
  rw[coeff_derivative,coeff_dXBi,←Nat.cast_succ,CharTwo.natCast_eq_mod]
  by_cases e:k≤4
  ·interval_cases k<;>norm_num[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,
    coeff_C_mul,coeff_X,CharTwo.two_eq_zero]<;>ring_nf
  have x:k≠4:=by omega
  have y:k≠2:=by omega
  have z:k≠0:=by omega
  have t:k.succ≠5:=by omega
  have u:k.succ≠4:=by omega
  have v:k.succ≠3:=by omega
  have w:k.succ≠2:=by omega
  have p:k.succ≠1:=by omega
  simp[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_X,
   x,y,z,t,u,v,w,p]
theorem onFour51 (a:g.Core 4) (ha:g.a.eval 0 ≠0) {δ U V:L[X]} (un:U.eval 0=0)
  (pole:δ.eval 0=0→ V.eval 0 ≠0)
  (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  refine tilted51 a ?_ un eq
  intro q
  have ep:=congrArg (fun P:BiPoly L=>(P.coeff 4).eval 0) eq
  simp only[coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,q,un,zero_mul,zero_add] at ep
  have h:g.h.coeff 4=g.a:=by simp[Curve.h]
  rw[h] at ep
  exact mul_ne_zero (pole q) ha ep
end Curve
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem quartic51 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5) (i:Fin 4):
  5≤ f.F i:=by
  obtain ⟨z,hz⟩:=t
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have hn:g.h≠0:=by
   intro e
   have ne:=congrArg (fun p:BiPoly L=>p.coeff 4) e
   simp[Curve.h] at ne
   exact a0 ne
  have b:=f.cap
  rw[ite_eq_right a0,rootMultiplicity_eq_zero ha,Nat.cast_zero] at b
  have v:=f.h_shadow hn a.ph
  have e:1≤ m.depth (f.θ i):=by
   have q:=Finset.add_sum_erase (Finset.univ:Finset (Fin 4))
    (fun j=>m.depth (f.θ j)) (Finset.mem_univ i)
   have u:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 4)).erase i)
    (fun j _=>m.depth_hi (f.θ j))
   rw[Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at u
   norm_num at u v
   linarith
  have l:=m.depth_price (f.θ i) _ hz (lt_of_lt_of_le zero_lt_one e)
  rw[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,f.root,mul_zero,add_zero] at l
  have h:=l.bound (f.fn i)
  rw[F]
  norm_num at h
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
theorem wfeeQuartic51 (z:ℝ) (n:ℕ) (np:1≤ n):
  s.wfee51 1 n z=6*s.fee n z-s.m 0*frac 0 z:=by
  induction n,np using Nat.le_induction with
  | base=>simp[wfee51,fee,pay51];ring
  | succ n le ih=>
   have v:s.wfee51 1 (n+1) z=s.wfee51 1 n z+(pay51 1 n:ℝ)*((s.m n:ℝ)*frac n z):=
    Finset.sum_range_succ _ _
   rw[v,s.fee_step,ih,pay51,ite_eq_right (not_lt.mpr le)]
   push_cast
   ring
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
end Curve.Forest
namespace Measure
theorem min44 {x y z:Ext L} (u:x+y=z) (xn:x≠0) (yn:y≠0) (zn:z≠0):
  m.val x=m.val y∨m.val x=m.val z∨m.val y=m.val z:=by
  have b {a b c:Ext L} (eq:a+b=c) (nz:c≠0):min (m.val a) (m.val b)≤ m.val c:=by
   have h:m.low (a+b) (min (m.val a) (m.val b)):=m.add (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
   rw[eq] at h;exact h.bound nz
  have h:=b u zn
  have k:=b (show y+z=x by rw[←u,add_left_comm,CharTwo.add_self_eq_zero,add_zero]) xn
  have e:=b (show x+z=y by rw[←u,←add_assoc,CharTwo.add_self_eq_zero,zero_add]) yn
  rw[min_le_iff] at h k e
  rcases h with h|h<;> rcases k with k|k<;> rcases e with e|e<;>
  first|exact .inl (by linarith)|exact .inr (.inl (by linarith))|exact .inr (.inr (by linarith))
end Measure
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem quarter44 (ha:g.a.eval 0≠0) (i:Fin 4):
  m.dist s.P (f.θ i)≤5/4∨3/2≤ m.dist s.P (f.θ i):=by
  by_contra! h
  let t:=emb L s.P+f.θ i
  have tn:t≠0:=f.away s i
  have v:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval t) s.shift_h
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at v
  rw[show emb L s.P+t=f.θ i by unfold t;rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add],f.root,add_assoc] at v
  have e:emb L g.a*t^4+emb L g.b*t^2=emb L (g.h.eval s.P):=by
   exact (add_eq_zero_iff_eq_neg.mp (by rw[add_comm];exact v.symm)).trans (CharTwo.neg_eq _)
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have an:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr a0
  have cn:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr s.good
  change 5/4< max 0 (m.val t)∧max 0 (m.val t)<3/2 at h
  have b1:=(lt_max_iff.mp h.1).resolve_left (by norm_num)
  have b2:=(max_lt_iff.mp h.2).2
  have c4:m.val (emb L g.a*t^4)=4*m.val t:=by
   rw[m.prod an (pow_ne_zero _ tn),m.pol a0,rootMultiplicity_eq_zero ha,
    show t^4=t^2*t^2 by ring,m.prod (pow_ne_zero _ tn) (pow_ne_zero _ tn),sq,m.prod tn tn]
   push_cast;ring
  have bad {n:ℕ} (a:4*m.val t=(n:ℝ)):False:=by
   have i:(5:ℝ)< n:=by linarith
   have j:(n:ℝ)<6:=by linarith
   have c:(5:ℕ)< n:=by exact_mod_cast i
   have d:n<6:=by exact_mod_cast j
   omega
  by_cases bn:g.b=0
  ·rw[bn,map_zero,zero_mul,add_zero] at e
   rw[e,m.pol s.good] at c4
   exact bad c4.symm
  have b0:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr bn
  have k:=(Measure.min44 (m:=m) e (mul_ne_zero an (pow_ne_zero _ tn)) (mul_ne_zero b0 (pow_ne_zero _ tn)) cn)
  rw[c4,m.prod b0 (pow_ne_zero _ tn),sq,m.prod tn tn,m.pol bn,m.pol s.good] at k
  have de (n:ℕ):(n:ℝ)≤2∨3≤(n:ℝ):=by
   exact_mod_cast (show n≤2∨3≤ n by omega)
  rcases k with k|k|k
  ·rcases de (g.b.rootMultiplicity 0) with u|u<;> linarith
  ·exact bad k
  have de' (i j:ℕ):(i:ℝ)≤ j+2∨(j:ℝ)+3≤ i:=by
   exact_mod_cast (show i≤ j+2∨j+3≤ i by omega)
  rcases de' (rootMultiplicity 0 (g.h.eval s.P)) (g.b.rootMultiplicity 0) with u|u<;> linarith
end Factors
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
section
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Sect
open Forest
variable (s:g.Sect B)
theorem capQuartic44 (z:ℝ) (zp:0≤ z) {d:ℕ} (a:s.m 0=4) (b:s.m 1≤ d) (lo:d≤4):
  s.fee B z≤4+(d:ℝ)*(z-1):=by
  have q (j:ℕ):s.m (j+1)≤ d:=by
   induction j with
   | zero=>exact b
   | succ j ih=>simpa using (s.conc (j+1+1) (Nat.succ_pos _)).trans (by simpa)
  have h (j:ℕ):s.M (j+1)≤4+d*j:=by
   induction j with
   | zero=>simp[←s.step,a]
   | succ j ih=>
    rw[←s.step,Nat.mul_succ]
    have:=q j
    omega
  rw[mul_sub,mul_one,←add_sub_assoc,add_sub_right_comm]
  refine s.fee_le zp (by positivity) ?_
  intro j
  cases j with
  | zero=>have l:(d:ℝ)≤4:=by exact_mod_cast lo
          simp only[s.zero,Nat.cast_zero,mul_zero,add_zero]
          linarith
  | succ j=>
    push_cast
    have:=h j
    have c:(s.M (j+1):ℝ)≤4+d*(j:ℝ):=by exact_mod_cast this
    linarith
end Curve.Sect
namespace Factors
variable (f:Factors g m) (s:g.Sect B)
theorem basicQuartic44 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d≤4) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d)
  (i:Fin 4):
  5*s.wfee51 1 B (m.dist s.P (f.θ i))+(if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)≤25*f.F i:=by
  let z:=m.dist s.P (f.θ i)
  have big:=f.quartic51 a ha t i
  by_cases zero:B=0
  ·simp[Curve.Sect.wfee51,zero];split_ifs<;>linarith
  change 5*s.wfee51 _ _ z+_≤_
  have l:1≤ B:=by omega
  rw[s.wfeeQuartic51 z B l]
  have cap:s.m 0≤4:=by
   have b:=s.ca 1
   have c:g.a≠0:=by intro e;simp[e] at ha
   rw[Curve.Sect.a,ordB,ite_eq_right c,rootMultiplicity_eq_zero ha] at b
   simpa [Curve.Sect.m] using b
  have nn:0≤ z:=m.dist_nn _ _
  rcases le_total z 1 with lo|hi
  ·have k:=s.low51 l (by simpa:z≤((1:ℕ):ℝ))
   rw[k,s.fee_step]
   have ff:frac 0 z=z:=by simp[frac,min_eq_right lo,min_eq_left nn]
   rw[ff]
   have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast cap:(s.m 0:ℝ)≤4) nn
   rw[show s.fee 0 z=0 by simp[Curve.Sect.fee]]
   split_ifs<;>linarith
  by_cases e:s.m 0=0
  ·have k (j:ℕ):s.m j=0:=by
    induction j with
    | zero=>exact e
    | succ j ih=>have r:=s.conc (j+1) (Nat.succ_pos j);simp[ih] at r;exact r
   have b:s.fee B z=0:=by simp[Curve.Sect.fee,k]
   rw[b,e,Nat.cast_zero,zero_mul,sub_zero]
   split_ifs<;>linarith
  have fit:s.P.eval 0=0:=by
   have av:=s.leR 1
   rw[Curve.Sect.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
   have h:=s.cutR.down (show 1≤ s.r by omega)
   obtain ⟨_,u,v⟩:=Curve.h_cuts a.ph
   have cu:=u.down (show 1≤4-2 by decide)
   have cv:=v.down (show 1≤4 by decide)
   rw[cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at cu cv h
   rw[g.h_eval,eval_add,eval_add,eval_mul,eval_pow,eval_mul,cu,cv,zero_mul,add_zero,add_zero] at h
   exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
  have k:=a.first s fit
  have b:=s.capQuartic44 z nn k (sm s fit) dd
  have h:s.fee B z+z-1≤ f.F i:=f.gain s i (by change 0< z;linarith)
  have ff:frac 0 z=1:=by simp[frac,min_eq_left hi,min_eq_left nn]
  rw[ff,k]
  have ds:z≤5/4∨3/2≤ z:=f.quarter44 s ha i
  interval_cases d<;>norm_num at b ⊢<;>first|linarith|rcases ds with u|u<;> linarith
end Factors
namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
include f in
theorem four44 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d≤4) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d):
  5*(∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1) ≤
   25*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have vert:(∑s∈p.S 0,(s.m 0:ℝ))≤5:=by
   have h:(∑s∈p.S 0,s.m 0)≤5:=by
    have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
    unfold firstCap at u;split_ifs at u<;>omega
   exact_mod_cast h
  let c:ℕ:=if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1
  have root (i:Fin 4):5*(∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+c≤25*f.F i:=by
   by_cases active:p.all51.Nonempty
   ·obtain ⟨s,_,_,bound⟩:=p.best51 f 1 i active
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (show (0:ℝ)≤5 by norm_num)) c)
    simpa only [c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.basicQuartic44 s a ha t dd sm i
   have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
   rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
   have cc:(c:ℝ)≤10:=by exact_mod_cast (show c≤10 by unfold c;split_ifs<;>omega)
   linarith [f.quartic51 a ha t i]
  have h:=(p.flow51 f 1 p.unmarked51)
  rw[p.base51 f 1 (by decide),←Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right vert f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul] at q
  have y:5*(∑j∈Finset.range B,pay51 1 j*p.E j) +4*c≤
    25*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   simp only[Nat.cast_ofNat] at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at y
  exact_mod_cast y
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem slopeSpecial51:
  ∃q:L[X],q≠0∧q.natDegree≤(if g.a.eval 0=0 then 4 else 5) ∧
   ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:OrdinaryOrder (corrected g.f g.h) 5:=by
  intro i j ij
  rw[corrected,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=blow_divisible _ _ t
 have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>slope_order s v (a.first s v) h⟩
 have cap:=reduced_degree_le _ _ _ h
 split_ifs with ha
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j lj
  by_cases v:5< j
  ·exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt v)
  have u:j=5:=by omega
  subst j
  have d:(X:L[X])^5*(corrected g.f g.h).coeff 5=(X:L[X])^5*w.coeff 5:=by
   simpa only [blow_coeff,←C_pow,coeff_C_mul] using congrArg (fun T:BiPoly L=>T.coeff 5) h
  have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
  rw[coeff_map]
  change (w.coeff 5).eval 0=0
  rw[←e,corrected,coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,eval_X,
   zero_mul,zero_add]
  simpa [Curve.h] using ha
 exact cap
include a in
theorem slopeSum51 (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))≤(if g.a.eval 0=0 then 4 else 5):=by
  obtain ⟨q,qn,hq,dvd⟩:=slopeSpecial51 (B:=B) a
  have one (s t:g.Sect B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have cap:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Forest
open ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove
def limb51 (plan:Bool) (j:ℕ):ℕ:=
 let t:=tStep true 2 (4+j)
 let r:=rRate 2 (4+j)
 fee 45 6 3
  (if plan then 21+6*(4+j)+t else 20+8*(4+j)) t r
def disc51 (j:ℕ):ℕ:=if 4≤ j then 2100 else if 3≤ j then 1780 else if 2≤ j then 820 else 0
theorem limbBound51 (j:ℕ) (h:j≤4):
  13*limb51 false j+12*limb51 true j+disc51 j ≤
   2679*(j+1)+1920*j^2:=by
  interval_cases j<;>decide +kernel
theorem faceBound51:
  13*fee 0 0 0 45 6 3+12*fee 0 0 0 45 6 3=58500:=by decide +kernel
variable (p:Forest g B) (f:Factors g m)
theorem limbCost51 (a:g.Core 4) (S:Finset (g.Sect B))
  (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
  13*(∑s∈S,limb51 false (s.m 1))+12*(∑s∈S,limb51 true (s.m 1))+
   (∑s∈S,disc51 (s.m 1))≤2679*(if g.a.eval 0=0 then 4 else 5)+
    1920*∑s∈S,(s.m 1)^2:=by
  have slope:=slopeSum51 a S z inj
  have loc (s:g.Sect B) (h:s∈S):=
   limbBound51 (s.m 1) ((s.conc 1 (by decide)).trans (by simpa using (a.first s (z s h)).le))
  have v:=Finset.sum_le_sum loc
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at v
  omega
private theorem finish51 {hd₀ hd₁ t₀ t₁ s E v r u P:ℕ}
  (h:13*hd₀+12*hd₁=58500)
  (b:13*t₀+12*t₁+s≤2679*P+1920*v)
  (k:E≤5*r)
  (extra:P≤4 ∨(P=5∧(u=97∨E+8≤5*r∨(E+5≤5*r∧820≤ s)∨(E+2≤5*r∧1780≤ s)∨(E+1≤5*r∧2100≤ s)))):
  13*(hd₀+t₀)+12*(hd₁+t₁)+320*E≤25*(1755+64*16+u)+1920*v+1600*r:=by omega
include p f in
theorem fourCharge51 [Infinite L] (a:g.Core 4) (off:Bool)
  (on:off=false→ g.a.eval 0≠0→∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5)
  (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S)
  (cover:∀s:g.Sect B,s.P.eval 0=0→2≤ s.m 1→∃r∈S,r.key 1=s.key 1):
  13*(fee 0 0 0 45 6 3+∑s∈S,limb51 false (s.m 1))+
  12*(fee 0 0 0 45 6 3+∑s∈S,limb51 true (s.m 1))+
  320*(∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2) ≤
   25*(1755+64*16+(if off then 97 else 0))+
   1920*(∑s∈S,(s.m 1)^2)+1600*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have h:=limbCost51 a S z inj
  have head:=faceBound51
  have base:=p.simple51 f
  apply finish51 head h base
  by_cases ha:g.a.eval 0=0
  ·exact Or.inl (by simp[ha])
  rw[ite_eq_right ha]
  refine Or.inr ⟨rfl,?_⟩
  by_cases active:off=false
  case neg=> exact Or.inl (by cases off<;>first | contradiction | rfl)
  have save (s:g.Sect B) (v:s.P.eval 0=0) (k:2≤ s.m 1):
    disc51 (s.m 1) ≤ ∑r∈S,disc51 (r.m 1):=by
   obtain ⟨r,hr,q⟩:=cover s v k
   rw[←r.same_m s q]
   exact Finset.single_le_sum (f:=fun r:g.Sect B=>disc51 (r.m 1)) (fun _ _=>Nat.zero_le _) hr
  by_cases c₁:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤1
  ·have k:=p.four44 f a ha (on active ha) (by decide:1≤4) c₁
   exact Or.inr (Or.inl (by norm_num at k;omega))
  push_neg at c₁
  obtain ⟨s,v,l⟩:=c₁
  have gain:=save s v l
  rw[disc51] at gain
  by_cases c₂:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤2
  ·have k:=p.four44 f a ha (on active ha) (by decide:2≤4) c₂
   exact Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at gain<;>omega⟩))
  push_neg at c₂
  obtain ⟨r,rv,rk⟩:=c₂
  have extra:=save r rv (by omega)
  rw[disc51] at extra
  by_cases c₃:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤3
  ·have k:=p.four44 f a ha (on active ha) (by decide:3≤4) c₃
   exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at extra<;>omega⟩)))
  push_neg at c₃
  obtain ⟨b,bv,bk⟩:=c₃
  have last:=save b bv (by omega)
  rw[disc51,ite_eq_left (show 4≤ b.m 1 from bk)] at last
  have max₄ (s:g.Sect B) (v:s.P.eval 0=0):s.m 1≤4:=by
   simpa using ((s.conc 1 (by decide)).trans (by simpa using (a.first s v).le:s.m (1-1)≤4))
  have k:=p.four44 f a ha (on active ha) (le_refl 4) max₄
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num at k;omega,last⟩)))
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
theorem perSecond:
  w.premiumBase 1=1920*(∑s∈w.hitSet 1,(s.m 1)^2):=by
 simp only[premiumBase,budget,Finset.mul_sum,show pay51 1 1=6 by decide]
 apply Finset.sum_congr rfl
 intros;ring
theorem cohort (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=3):
  w.hitSet 1=w.p.cohort51 s:=by
 obtain ⟨ft,fit,_,_⟩:=w.firstStatus s hs
 have z:w.added 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  have:=(w.zero 1 t ht).2.2;omega
 ext t
 simp[hitSet,all,z,cohort51,Curve.Layer.children,Curve.Sect.key0,fit51,ft,fit]
end Stands
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 160000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
include F in
theorem triple [Infinite K] (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=3):
  w.balanced:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.firstStatus s hs
 subst grid
 have mem:s∈w.p.S 0:=by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with u|u
  ·exact u
  have:=(w.zero 0 s u).2.2;omega
 have q:=gridMarked w.u s (Finset.mem_filter.mp hs).2 eq
 have core:=(w.u.2.2.2 rfl).1
 have b:=w.p.correct51 F s q mem fit core.pf core.ph
 rw[←w.cohort s hs rfl] at b
 have sc:w.premiumCost 1≤1600*(∑s∈w.hitSet 1,(s.m 1)^2):=by
  rw[premiumCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  exact w.second t ta tk (markedLevel w.u t tk)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.premiumCost 0=25*2459:=by rw[fst0];decide +kernel
 clear fst0
 rw[balanced,gross,w.perSecond,show bounty true 3 off=1755 by rfl]
 omega
end Stands
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 750000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
theorem small2 (j:ℕ) (h:j≤2):
  13*cfee false true 2 1 2 (2+j)+12*cfee true true 2 1 2 (2+j)≤
    4551*(j+1)+1920*j^2:=by
 interval_cases j<;>decide +kernel
theorem double60 (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=2)
  (b:w.gross≤1600*(resultant v.f v.h 5 4).rootMultiplicity 0):
  w.balanced:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.firstStatus s hs
 subst grid
 have z:∀t∈w.hitSet 1,t.P.eval 0=0:=by
  intro t ht
  simpa [fit51] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.Sect cap=>t.key 1) ↑(w.hitSet 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have slope:=Curve.slopeSum60 (w.u.2.2.2 rfl).1 (w.hitSet 1) z inj
 have pc:w.premiumCost 1≤ 4551*(∑t∈w.hitSet 1,(t.m 1+1))+
    1920*(∑t∈w.hitSet 1,(t.m 1)^2):=by
  simp only[premiumCost,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=markedLevel w.u t tk
  unfold mix cost
  rw[tk,e,←t.step 1,e]
  apply small2
  exact (t.conc 1 (by decide)).trans (by simpa using ((w.u.2.2.2 rfl).1.first t (z t ht)).le)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.premiumCost 0=20925:=by rw[fst0];decide +kernel
 clear fst0
 rw[balanced,w.perSecond,show bounty true 2 off=1324 by rfl]
 omega
include F in
theorem quadruple [Infinite K] (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=4):
  w.balanced:=by
 subst n
 obtain ⟨ft,fit,eq,_⟩:=w.firstStatus s hs
 subst grid
 have z:∀t∈w.hitSet 1,t.P.eval 0=0:=by
  intro t ht
  simpa [fit51] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.Sect cap=>t.key 1) ↑(w.hitSet 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have cv:∀t:v.Sect cap,t.P.eval 0=0→2≤ t.m 1→∃r∈w.hitSet 1,r.key 1=t.key 1:=by
  intro t ht u
  obtain ⟨r,hr,k⟩:=(w.p.row 1).cover t (by omega)
  exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hr,by simp[fit51,firstKey k,ht]⟩,k⟩
 have c:=w.u.2.2.2 rfl
 have b:=w.p.fourCharge51 F c.1 off (c.2.2 rfl) (w.hitSet 1) z inj cv
 have pc:w.premiumCost 1=13*(∑s∈w.hitSet 1,limb51 false (s.m 1))+
    12*(∑s∈w.hitSet 1,limb51 true (s.m 1)):=by
  simp only[premiumCost,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=markedLevel w.u t tk
  unfold mix cost
  rw[tk,e,←t.step 1,e]
  rfl
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.premiumCost 0=13*fee 0 0 0 45 6 3+12*fee 0 0 0 45 6 3:=by rw[fst0];rfl
 rw[balanced,gross,w.perSecond,pc,k,fst1,show bounty true 4 off=1755+(if off then 97 else 0)
   by cases off<;> rfl]
 omega
end Stands
end Grove
end Sections51
end
end
section
set_option maxHeartbeats 185000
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
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}
open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest
variable {m:Measure K} (F:Factors v m)
include F in
theorem approved [Infinite K]:w.balanced:=by
 have b:w.gross≤1600*(resultant v.f v.h 5 4).rootMultiplicity 0:=by
  have:=w.p.simple51 F
  unfold gross
  omega
 by_cases z:(w.hitSet 0).Nonempty
 ·obtain ⟨s,hs⟩:=z
  by_cases three:n=3
  ·exact w.triple F s hs three
  by_cases four:n=4
  ·exact w.quadruple F s hs four
  by_cases two:n=2
  ·exact w.double60 s hs two b
  exact w.plain b s hs three four two
 obtain ⟨x,y⟩:=w.noHit (Finset.not_nonempty_iff_eq_empty.mp z)
 unfold balanced
 omega
end Stands
include N in
theorem Scene.load [Infinite K] (a:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
  (S:Finset (v.Sect cap)) (u:Scene.inputs v grid n off):Rack.contract a grid n off d S:=by
 obtain ⟨m,mz⟩:=measure_zero_exists K
 obtain ⟨F⟩:=factors_exists v m mz u.1 u.2.2.1
 obtain ⟨w,_,cover⟩:=Stands.selects (v.plant cap u.2.1) u S
 refine ⟨w.rack a,?_,w.built N a S cover⟩
 have x:=w.approved F
 have y:=w.compare a
 unfold Stands.balanced at x
 omega
end Grove
end Sections51
end
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
end UnitBlockDarbouxSceneLoad51
end Batch68BlockDarbouxSceneLoad51

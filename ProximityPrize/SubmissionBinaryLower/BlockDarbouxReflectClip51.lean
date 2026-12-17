import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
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
    (u:q.space K) (j:Fin 4) (y:E):
    (ξ^jWt w H δ)^j.val*row (core q w H z δ r m) u (revTag w y)
      (V(revTag w y) (R51 h' f')) j=
    ξ^full q z δ*ρ (V(y) (q.combined h f r m j u)):=by
   have e (k:Fin 2):
      ξ^(bill q w H z δ j k)*(ξ^jWt w H δ)^j.val*(ξ^(H+δ+w))^k.val=ξ^full q z δ:=by
     rw [←pow_mul',←pow_mul',←pow_add,←pow_add]
     exact congrArg (fun n=>ξ^n) (a.caps j k).1
   have z0:=e 0;have z1:=e 1
   simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at z0 z1
   simp only [row,a.read md rd,v.rVal N,Layout.combined,LinearMap.coe_mk,AddHom.coe_mk,
      map_add,map_mul]
   linear_combination ρ (V(y) (q.pol r m j 0 u))*z0+
     ρ (V(y) (q.pol r m j 1 u))*ρ (V(y) (R51 h f))*z1
def tri (F:Four K M) (y z:E) (u:M):Fin 3→ E:=
  ![F.out y z u,F.one y z u,F.two y z u]

include N a v in
theorem readVals (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
    (u:q.space K) (y:E) (Z₀:E) (i:Fin 3):
    (ξ^jWt w H δ)^i.val*vals (core q w H z δ r m) u (revTag w y)
      (V(revTag w y) (R51 h' f')) (ξ^jWt w H δ*ρ Z₀) i=
    ξ^full q z δ*ρ (tri (q.family h f r m) y Z₀ u i):=by
   have b₀:=readRows N a v md rd u 0 y
   have b₁:=readRows N a v md rd u 1 y
   have b₂:=readRows N a v md rd u 2 y
   have b₃:=readRows N a v md rd u 3 y
   simp only [Fin.val_zero,Fin.val_one,show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl] at b₀ b₁ b₂ b₃
   fin_cases i <;> simp [vals,tri,Four.out,Four.one,Four.two,Layout.family,-Polynomial.coe_eval₂RingHom]
   · linear_combination b₀+ρ Z₀*b₁+(ρ Z₀)^2*b₂+(ρ Z₀)^3*b₃
   · linear_combination b₁+(ρ Z₀)^2*b₃
   · linear_combination b₂+ρ Z₀*b₃

end
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')

include N a v in
theorem transfer (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
    (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 3):
    (ξ^jWt w H δ)^i.val*vals (upper q w H z δ r m h' f') u (revTag w y)
      (V(revTag w y) (R51 h' f')) (value51 h' f' d (revTag w y)) i=
    ξ^(full q z δ+2*i.val)*ρ (tri (q.family h f r m) y (value51 h f d y) u i):=by
   have e:=v.vVal N y dy
   rw [←map_mul,←eq_sub_iff_add_eq,CharTwo.sub_eq_add] at e
   rw [upper,amplify_val,e,valsTilt]
   rw [←show jWt w H δ=3*(H+δ)+w-2 from rfl]
   rw [mul_left_comm,readVals N a v md rd]
   rw [pow_add];ring

end
section
omit [CharP K 2] in
theorem basic (P:K[X]) {m:ℕ} (e:P.natDegree≤ m):
    high 0 (ξ^m*ρ (φ P)):=by
   rw [revMap,←invRefl P e];exact high.basic _

omit [CharP K 2] in
theorem atZero (P:K[X]) (n:P≠0):(reflect P.natDegree P).eval 0≠0:=by
   rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr n

omit [CharP K 2] in
theorem bound {p:K[X]} (pn:p.eval 0≠0) {i j:ℕ} (a:high i (ξ^j*φ p)):i≤ j:=by
   obtain ⟨A,B,Bn,k⟩:=a
   rw [←map_pow,←map_mul,←map_mul] at k
   have e:=IsFractionRing.injective K[X] E k
   have c:IsCoprime X (B*p):=irreducible_X.coprime_iff_not_dvd.mpr (by
     rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul];exact mul_ne_zero Bn pn)
   have d:(X:K[X])^i∣X^j:=c.pow_left.dvd_of_dvd_mul_left
     ⟨A,by rw [mul_right_comm B,mul_assoc B];exact e⟩
   have s:=natDegree_le_of_dvd d (pow_ne_zero _ X_ne_zero)
   simpa using s
omit [CharP K 2] in
theorem addAxis {v:E} {i:ℕ} (a:high i v) (j:ℕ):high (j+i) (ξ^j*v):=by
   rw [←map_pow];exact (high.axis j).mul a
omit [CharP K 2] in
theorem boundPoly {p:K[X]} (pn:p≠0) {i j:ℕ}
    (a:high i (ξ^j*ρ (φ p))):i+p.natDegree≤ j:=by
   have h:=addAxis a p.natDegree
   rw [mul_left_comm,revMap,←invRefl p le_rfl] at h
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
   rw [zero_add,x,mul_mul_mul_comm,←pow_add,←map_mul,map_pow,←e,←map_pow φ r m,←map_mul φ P] at h
   have t:=boundPoly (mul_ne_zero pn (pow_ne_zero _ rn)) h
   rw [natDegree_mul pn (pow_ne_zero _ rn),natDegree_pow,natDegree_pow] at t
   omega

include a in
theorem toll {i:Fin 3} {d g t c:ℕ}
    (cd:d+c=q.D)
    (e:g+2*(q.M-6*i.val)*b+i.val*jWt w H δ+t ≤
      full q z δ+2*i.val+2*(q.M-8*i.val)*d):
    g+i.val*(q.W+3*q.D)+98*c+t≤
        2*q.L+12*q.D+10*δ+2*z+4:=by
   have eq:=(a.caps 0 0).2.2.1
   obtain ⟨wt,me,de,ws,wr,wv,bw,ev⟩:=a
   rw [me] at eq
   rw [me,jWt] at e
   have hi:=i.isLt
   generalize i.val=k at e hi ⊢
   interval_cases k <;> norm_num at e ⊢<;> omega
include N a v in
theorem loss {P B:K[X]} {c n:ℕ} (md:m.natDegree≤ w)
    (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
    (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y) (i:Fin 3)
    (eq:φ P*φ r^(2*(q.M-6*i.val))=φ B^(2*(q.M-8*i.val))*
         tri (q.family h f r m) y (value51 h f d y) u i)
    (hi:high n (vals (upper q w H z δ r m h' f') u (revTag w y)
      (V(revTag w y) (R51 h' f')) (value51 h' f' d (revTag w y)) i))
    (pn:P≠0):
    P.natDegree+i.val*(q.W+3*q.D)+98*c+n≤
        2*q.L+12*q.D+10*δ+2*z+4:=by
   have e:=transfer N a v md rd.le u y dy i
   rw [←pow_mul'] at e
   have o:=raw pn rn eq e hi
   rw [rd] at o
   exact toll a (i:=i) bd o

end
section
omit [CharP K 2] in
theorem turn44 {P B:K[X]} {z:E} {m:ℕ} (e:φ P=φ B^m*z) (k:ℕ):
   φ ((reflect B.natDegree B)^m)*(ξ^k*ρ z)=ξ^(k+m*B.natDegree)*ρ (φ P):=by
   rw [map_pow,invRefl B le_rfl,←revMap,mul_pow,←pow_mul',pow_add,e,map_mul,map_pow]
   ring

omit [CharP K 2] in
theorem uniform44 {P B:K[X]} {z:E} {k:ℕ}
   (e:φ P=φ B*z) (bn:B≠0) (cap:P.natDegree≤ k+B.natDegree):
    high 0 (revTag k z):=by
   have b:=turn44 (m:=1) (by rw [pow_one];exact e:φ P=φ B^1*z) k
   rw [one_mul,pow_one] at b
   unfold revTag
   apply high.cancel (atZero _ bn)
   rw [b]
   exact basic _ cap

omit [CharP K 2] in
theorem exact44 {P B:K[X]} {z u:E} {m k:ℕ}
   (e:φ P=φ B^m*z) (bn:B≠0) (pn:P≠0)
   (x:u=ξ^k*ρ z) (reg:high 0 u):
    P.natDegree≤ k+m*B.natDegree ∧
    high (k+m*B.natDegree-P.natDegree) u ∧
    ¬high (k+m*B.natDegree-P.natDegree+1) u:=by
   have b:=turn44 e k
   rw [←x] at b
   have d (i:ℕ) (h:high i u):i+P.natDegree≤ k+m*B.natDegree:=by
     have t:=(high.basic ((reflect B.natDegree B)^m)).mul h
     rw [zero_add,b] at t
     exact boundPoly pn t
   have c:=d 0 reg
   rw [zero_add] at c
   refine ⟨c,?_,fun h=>by have:=d _ h;omega⟩
   apply high.cancel (b:=(reflect B.natDegree B)^m)
      (by rw [eval_pow];exact pow_ne_zero m (atZero B bn))
   rw [b]
   have n:=addAxis (basic P le_rfl) (k+m*B.natDegree-P.natDegree)
   rw [Nat.add_zero,←mul_assoc,←pow_add,Nat.sub_add_cancel c] at n
   exact n
#print axioms exact44

end
section
open Move51
variable {q:Layout} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')

def tilt44 (q:Layout) (z δ:ℕ):=2*q.L+12*q.D+10*δ+2*z+4
def cut44 (q:Layout) (c S T:ℕ) (i:Fin 3):=i.val*(q.W+3*q.D)+98*c+2*(S-i.val*T)
def orders44 (F:Box K M) (h' f':BiPoly K) (d:Hasse E) (u:M) (x:E) (S T:ℕ):=
   ∀i:Fin 3,high (2*(S-i.val*T))
      (vals F u x (V(x) (R51 h' f')) (value51 h' f' d x) i)

include N a v in
theorem stretch {B A₀ A₁ A₂:K[X]} {c S T:ℕ} (md:m.natDegree≤ w)
    (rn:r≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
    (u:q.space K) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
    (fc:q.constraints h f r m B A₀ A₁ A₂ y (value51 h f d y) u)
    (hi:orders44 (upper q w H z δ r m h' f') h' f' d u (revTag w y) S T):
    q.tallConstraints (tilt44 q z δ) (cut44 q c S T) h f r m B A₀ A₁ A₂ y (value51 h f d y) u:=by
   have step (i:Fin 3) (T':K[X])
      (ic:Contact r B T' (q.M-6*i.val) (q.M-8*i.val)
            (tri (q.family h f r m) y (value51 h f d y) u i)):
      Tall r B T' (q.M-6*i.val) (q.M-8*i.val) (tilt44 q z δ) (cut44 q c S T i)
            (tri (q.family h f r m) y (value51 h f d y) u i):=by
     obtain ⟨G,gd,ge⟩:=ic
     refine ⟨G,?_,gd,ge⟩
     intro gn
     have e:=loss N a v md rn rd bd u y dy i ge (hi i) gn
     simpa only [cut44,tilt44,add_assoc] using e
   exact ⟨step 0 A₀ fc.1,step 1 A₁ fc.2.1,step 2 A₂ fc.2.2⟩

end
end Mirror51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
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

def equiv44 (h f:BiPoly K) (y:E) (dL:Hasse EL):=
   eval₂RingHom ψ (σ y) (f.map μ) =eval₂RingHom ψ (σ y) (h.map μ)*dL.d1 (σ y)

include N NL a v in
theorem clipTallConstraints {T₀ T₁ T₂:K[X]} {c S T k j:ℕ} (kp:0< k) (jp:0< j)
    (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
    (dy:equiv44 h f y dL)
    (n₁:T₁≠0) (n₂:T₂≠0)
    (p₀:tilt44 q z δ<2*T₀.natDegree+cut44 q c S T 0)
    (p₁:tilt44 q z δ<2*(k+T₁.natDegree)+cut44 q c S T 1)
    (p₂:tilt44 q z δ<2*(j+T₂.natDegree)+cut44 q c S T 2)
    (U:Submodule L (q.space L))
    (ok:∀a∈U,q.constraints (h.map μ) (f.map μ) (μ r) (μ m) (μ B) (μ T₀) (μ T₁) (μ T₂)
       (σ y) (value51 (h.map μ) (f.map μ) dL (σ y)) a)
    (hi:∀u∈U,orders44 (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u (revTag w (σ y)) S T):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val):=by
   have sub: ∀u∈q.projSub U,q.tallConstraints (tilt44 q z δ) (cut44 q c S T)
       h f r m B T₀ T₁ T₂ y (value51 h f d y) u:=by
     apply Layout.projSub_tall _ _ _ _ _ _ _ _ _ _ _ _ _ rn U
     intro u hu
     rw [liftRat_value N NL]
     refine stretch NL a v (natDegree_map_le.trans md) (Polynomial.map_ne_zero rn) ?_ ?_ u _ dy ?_ (hi u hu)
     · change (r.map ι).natDegree=b
       rw [natDegree_map,rd]
     · change (B.map ι).natDegree+c=q.D
       rw [natDegree_map,bd]
     exact ok u hu
   exact ⟨fun u=>(sub _ u.property).1.vanish bn p₀,
       Tall.pay rn bn n₁ kp p₁ (fun u=>(sub _ u.property).2.1),
       Tall.pay rn bn n₂ jp p₂ (fun u=>(sub _ u.property).2.2)⟩

include N NL a v in
theorem clipTall {T₀ T₁ T₂:K[X]} {c S T k j:ℕ} (kp:0< k) (jp:0< j)
    (tt:Travel51 d h f r m B y q.D q.ws q.R q.W)
    (md:m.natDegree≤ w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b) (bd:B.natDegree+c=q.D)
    (dy:equiv44 h f y dL)
    (n₀:T₀≠0) (n₁:T₁≠0) (n₂:T₂≠0)
    (c₀:IsCoprime T₀ r) (c₁:IsCoprime T₁ r) (c₂:IsCoprime T₂ r)
    (p₀:tilt44 q z δ<2*T₀.natDegree+cut44 q c S T 0)
    (p₁:tilt44 q z δ<2*(k+T₁.natDegree)+cut44 q c S T 1)
    (p₂:tilt44 q z δ<2*(j+T₂.natDegree)+cut44 q c S T 2)
    (U:Submodule L (q.space L))
    (ok:∀a∈U,q.impact (h.map μ) (f.map μ) (μ r) (μ m) (μ T₀) (μ T₁) (μ T₂)
       (σ y) (value51 (h.map μ) (f.map μ) dL (σ y)) a)
    (hi:∀u∈U,orders44 (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u (revTag w (σ y)) S T):
    let F:=q.family h f r m
    let z:=value51 h f d y
    let V:=q.projSub (K:=K) U
    (∀a:V,F.out y z a.val=0)∧paid k (fun a:V=>F.one y z a.val) ∧
        paid j (fun a:V=>F.two y z a.val) :=by
   refine clipTallConstraints N NL a v kp jp md rn bn rd bd dy n₁ n₂ p₀ p₁ p₂ U ?_ hi
   obtain ⟨tl⟩:=tt.extend51 N NL
   exact fun u hu => Layout.constrain tl (Polynomial.map_ne_zero n₀) (Polynomial.map_ne_zero n₁)
       (Polynomial.map_ne_zero n₂) (c₀.map μ) (c₁.map μ) (c₂.map μ) u (ok u hu)
#print axioms clipTall

end Mirror51

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end

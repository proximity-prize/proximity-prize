import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF
private lemma nz (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
inductive Case where
 | product
 | flat
 | a8j
def Case.cap (a:Case) (n:ℤ):ℤ:=
 match a with
 | .product=> n/2
 | _=> 0
def Case.DJ (b:Case) (k θ a g R T V:ℤ):Prop:=
 match b with
 | .product=> R+T-(R+T)%2≤V
 | .flat=> (R+T)%2=0/\(θ+T-a)%2=0
 | .a8j=> (R+T)%2=0 ∧ -((θ+T-a)%2)≤V ∧
   min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2)-(θ+T-a)≤V
private def bGo (x:ℤ):=x-x%2
private lemma bound (x:L) (v:G) (b:v≠0):
  ∂ v=0\/bGo (ord x v)≤ord x (∂ v):=by
 by_cases a: ∂ v=0
 ·exact Or.inl a
 exact Or.inr (ugV x b a)
lemma iGD (w c u v:G) (g:w≠0) (d:u≠0) (f:v≠0)
  (du: ∂ u≠0) (e:w=c^2+(u+v)) (x:L):
  -(ord x u%2)≤ord x (∂ u/u) ∧
  min (bGo (ord x w)) (bGo (ord x v))-ord x u≤ord x (∂ u/u):=by
 have h: ∂ w+∂ v=∂ u:=by
  rw[e,ufR,uhJ,zero_add,ufR,
   add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have a:=uhn x (show ∂ w+∂ v≠0 by rwa [h]) (bound x w g) (bound x v f)
 rw[h] at a
 have b:=ugV x d du
 rw[Xq x du d]
 exact⟨by omega,by omega⟩
lemma l61
  {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (p0:s.P0≠0) (U:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (Q:q^2=(D.gj 2*D.gj 1).derivative) (V:r^2=(D.gj 1*D.gj 0).derivative)
  (m:R≠0) (l:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  : ∃ (t:Case) (v:G),v≠0/\(t=.a8j → ∂ (ext R*ext T)=0) ∧
   deg v≤t.cap (CQ.aea D s-2097152) ∧
   ∀ x:L,
    let k:=ord x (ext (PE p q r))-4*PA D x
    let θ:=ord x (ext (ji q))
    let a:=ord x (ext (ji (D.gj 2)))
    let g:=ord x (ext (ji A.G))
    k%2=0/\t.DJ k θ a g (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 let a:=ji (D.gj 2)
 let f:=A.lU.next
 let d:=ji A.lU.den
 let e:=ji A.G
 let c:=ji (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have H:a≠0:=nz _ D.GV
 have M:f≠0:=A.lU.next_ne
 have P:d≠0:=nz _ A.lU.abU
 have S:ji q=f*e^2:=A.lU.wronskian
 have o:e≠0:=fun z=> nz _ U (by rw[S,z,zero_pow (by decide),mul_zero])
 have pn:=A.bQE r p0 p2 Q V norm
 have N:=utn s p q r p2 Q V R T norm
 have he:ji (C (jF.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:Uy s q r=f*A.phi^2:=A.bsm r p2 Q V norm
 rw[S,ue,he] at N
 have we:PE p q r=w^2*a^2:=by
  have O:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[O,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -N-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> ukF s p q r p2 Q V
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have b (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain⟨td,rd⟩:=A.u2l l norm
 have tl:4*deg (ext T)≤CQ.aea D s-2097152:=by
  rwa [uec jK _ l]
 have rl:ext R+ext (ji A.nu)*ext T=0 ∨
   4*deg (ext R+ext (ji A.nu)*ext T)≤CQ.aea D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+ji A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 let u:=ji q*T/a
 let y:=f*e*d*R/a
 have W:u≠0:=div_ne_zero (mul_ne_zero (nz _ U) l) H
 have yy:y≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero M o) P) m) H
 have split:w=(c*R)^2+(u+y):=by
  have ph:A.phi=d*R+e*T:=rfl
  unfold w g J u y
  rw[S,ph]
  field_simp
  ring
 have wo (x:L):ord x (ext (PE p q r))=
   2*ord x (ext w)+2*ord x (ext a):=by
  rw[we,map_mul,map_pow,map_pow,sC x (pow_ne_zero _ (b _ wn)) (pow_ne_zero _ (b _ H)),
   tI x (b _ wn),tI x (b _ H)]
  rfl
 have ke (x:L):(ord x (ext (PE p q r))-4*PA D x)%2=0:=by
  have k:=wo x
  clear*-k
  omega
 by_cases j: ∂ (ext R*ext T)=0
 ·have rt (x:L):(ord x (ext R)+ord x (ext T))%2=0:=by
   rw[←sC x (b _ m) (b _ l)]
   exact O5.aCB (mul_ne_zero (b _ m) (b _ l)) j x
  have uo (x:L):ord x (ext u)=ord x (ext (ji q))+ord x (ext T)-ord x (ext a):=by
   unfold u
   rw[map_div₀,map_mul,Xq x (mul_ne_zero (b _ (nz _ U)) (b _ l)) (b _ H),
    sC x (b _ (nz _ U)) (b _ l)]
  by_cases flat: ∂ (ext u)=0
  ·refine⟨.flat,1,one_ne_zero,(by intro F;cases F),by simp[Case.cap,jO],fun x=> ⟨ke x,rt x,?_⟩⟩
   rw[←uo x]
   exact O5.aCB (b _ W) flat x
  refine⟨.a8j,∂ (ext u)/ext u,div_ne_zero flat (b _ W),fun _=> j,?_,?_⟩
  ·rw[ufz flat (b _ W)]
   change _≤(0:ℤ)
   have c:=ujh _ flat
   clear*-c
   omega
  intro x
  have sx:ext w=(ext (c*R))^2+(ext u+ext y):=by rw[split,map_add,map_pow,map_add]
  have B:=iGD _ _ _ _ (b _ wn) (b _ W) (b _ yy) flat sx x
  rw[uo] at B
  refine⟨ke x,rt x,B.1,?_⟩
  have kd:=wo x
  have ht:0≤PA D x:=by unfold PA;split<;>decide
  have yt:ord x (ext (ji q))+ord x (ext R)-ord x (ext a)-ord x (ext e) ≤
    ord x (ext y):=by
   have i:0≤ord x (ext d):=by unfold d;rw[LD];positivity
   unfold y
   rw[S,map_div₀,map_mul,map_pow,map_mul,map_mul,map_mul,
    sC x (b _ M) (pow_ne_zero _ (b _ o)),tI x (b _ o),
    Xq x (mul_ne_zero (mul_ne_zero (mul_ne_zero (b _ M) (b _ o)) (b _ P)) (b _ m)) (b _ H),
    sC x (mul_ne_zero (mul_ne_zero (b _ M) (b _ o)) (b _ P)) (b _ m),
    sC x (mul_ne_zero (b _ M) (b _ o)) (b _ P),sC x (b _ M) (b _ o)]
   clear*-i
   omega
  refine le_trans (sub_le_sub (min_le_min ?_ ?_) (le_refl _)) B.2
  ·unfold bGo
   unfold a at kd
   clear*-kd ht
   omega
  ·unfold bGo
   unfold a e at yt
   clear*-yt
   omega
 ·have cap:=O5.mgE (ext R) (ext T) (ext (ji A.nu))
   _ (b _ l) (O5.ext_deriv (O5.eCg A)) tl rl j
  refine⟨.product,∂ (ext R*ext T),j,(by intro F;cases F),by change _≤(CQ.aea D s-2097152)/2;omega,?_⟩
  intro x
  have h:=ugV x (mul_ne_zero (b _ m) (b _ l)) j
  rw[sC x (b _ m) (b _ l)] at h
  exact⟨ke x,h⟩

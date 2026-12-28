import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
local notation "∂" => rationalDerivative
private theorem uBTT {u:G} (un:u≠0) (ev:∀ x:L,ord x u%2=0) : ∂ u=0:=by
 by_contra bad
 let s:=support u∪support (∂ u)
 have h (v:G) (hc:support v⊆s):(∑ x∈s,ord x v)=spatialDegree v:=
  ujp v s (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
 have cmp:spatialDegree u ≤ spatialDegree (∂ u):=by
  rw[←h u Finset.subset_union_left,←h (∂ u) Finset.subset_union_right]
  apply Finset.sum_le_sum
  intro x _
  simpa only [ev x,sub_zero] using ugV x un bad
 have drop:=ujh u bad
 omega
def uAWv (flag:Bool) (n:ℤ):ℤ:=if flag then n/4 else 0
def uAlb (flag:Bool) (R T w:ℤ):Prop:=
 if flag then ∃ u:ℤ,2*u=R-T∧T+u-u%2≤w else (R-T)%4=0
theorem uDFu {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (t:Route) (ev:A.P=0→t=.quotient→∀ x:L,(ord x (ext R)+ord x (ext T))%2=0):
  ∃ (flag:Bool) (w:G),w≠0 ∧
   spatialDegree w≤uAWv flag ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) ∧
   (A.P=0→t=.quotient→∀ x:L,uAlb flag (ord x (ext R)) (ord x (ext T)) (ord x w)):=by
 by_cases pass:A.P=0∧t=.quotient
 ·have rn:=(_root_.map_ne_zero ext).mpr Rn
  have tn:=(_root_.map_ne_zero ext).mpr Tn
  have flat:∂ (ext R*ext T)=0:=by
   apply uBTT (mul_ne_zero rn tn)
   intro x
   rw[ord_mul x rn tn]
   exact ev pass.1 pass.2 x
  obtain ⟨U,ue⟩:=uAk4 (ext R) (ext T) tn flat
  have un:U≠0:=fun z=>div_ne_zero rn tn (by rw[←ue,z,zero_pow (by decide)])
  have eo (x:L):ord x (ext R)-ord x (ext T)=2*ord x U:=by
   rw[←ord_div x rn tn,←ue,ord_pow x un]
   rfl
  by_cases du:∂ U=0
  ·refine ⟨false,1,one_ne_zero,?_,fun _ _ x=>?_⟩
   ·change spatialDegree (1:G)≤0
    exact le_of_eq (by simpa using udA (one_ne_zero:(1:G)≠0) 0)
   ·change (ord x (ext R)-ord x (ext T))%4=0
    have u2:=flat_order un du x
    rw[eo]
    clear * - u2
    omega
  obtain ⟨td,rd⟩:=A.u2l Tn norm
  have tl:4*spatialDegree (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
   rwa [uec jK _ Tn]
  have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
    4*spatialDegree (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
   rw[←map_mul,←map_add]
   by_cases zero:R+planeMap A.nu*T=0
   ·left;rw[zero,map_zero]
   right
   rw[uec jK _ zero]
   exact rd.resolve_left zero
  have hb:=uBOO (ext R) (ext T) (ext (planeMap A.nu)) U _ tn tl rl (uABQ A) ue.symm du
  rw[uec jK _ Tn] at hb
  refine ⟨true,ext T*∂ U,mul_ne_zero tn du,?_,fun _ _ x=>?_⟩
  ·change _≤((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4
   clear * - hb
   omega
  ·change ∃ u:ℤ,2*u=ord x (ext R)-ord x (ext T)∧ord x (ext T)+u-u%2≤ord x (ext T*∂ U)
   refine ⟨ord x U,(eo x).symm,?_⟩
   rw[ord_mul x tn du]
   have h:=ugV x un du
   clear * - h
   omega
 ·refine ⟨false,1,one_ne_zero,?_,fun he ht=> False.elim (pass ⟨he,ht⟩)⟩
  change spatialDegree (1:G)≤0
  exact le_of_eq (by simpa using udA (one_ne_zero:(1:G)≠0) 0)
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
open Polynomial ubl ubY ucB ucP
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
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
inductive Case where
 | product
 | flat
 | logarithm
def Case.cap (route:Case) (n:ℤ):ℤ:=
 match route with
 | .product=> n/2
 | _=> 0
def Case.point (route:Case) (k θ a g R T V:ℤ):Prop:=
 match route with
 | .product=> R+T-(R+T)%2≤V
 | .flat=> (R+T)%2=0∧(θ+T-a)%2=0
 | .logarithm=> (R+T)%2=0 ∧ -((θ+T-a)%2)≤V ∧
   min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2)-(θ+T-a)≤V
private def evenPart (x:ℤ):=x-x%2
private theorem bound (x:L) (v:G) (vn:v≠0):
  ∂ v=0∨evenPart (ord x v)≤ord x (∂ v):=by
 by_cases flat: ∂ v=0
 ·exact Or.inl flat
 exact Or.inr (ugV x vn flat)
theorem log_bound (w c u v:G) (wn:w≠0) (un:u≠0) (vn:v≠0)
  (du: ∂ u≠0) (eq:w=c^2+(u+v)) (x:L):
  -(ord x u%2)≤ord x (∂ u/u) ∧
  min (evenPart (ord x w)) (evenPart (ord x v))-ord x u≤ord x (∂ u/u):=by
 have h: ∂ w+∂ v=∂ u:=by
  rw[eq,ufR,uhJ,zero_add,ufR,
   add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=uhn x (show ∂ w+∂ v≠0 by rwa [h]) (bound x w wn) (bound x v vn)
 rw[h] at low
 have self:=ugV x un du
 rw[ord_div x du un]
 exact ⟨by omega,by omega⟩
theorem uCbv
  {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  : ∃ (t:Case) (v:G),v≠0∧(t=.logarithm → ∂ (ext R*ext T)=0) ∧
   deg v≤t.cap (NativeAlphaData.bound4 D s-2097152) ∧
   ∀ x:L,
    let k:=ord x (ext (udG p q r))-4*udQ D x
    let θ:=ord x (ext (planeMap q))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    k%2=0∧t.point k θ a g (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.ucc
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have rel:=utn s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:ud5 s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:udG p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 let u:=planeMap q*T/a
 let y:=f*e*d*R/a
 have uu:u≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
 have yy:y≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have split:w=(c*R)^2+(u+y):=by
  have ph:A.phi=d*R+e*T:=rfl
  unfold w g J u y
  rw[qe,ph]
  field_simp
  ring
 have wo (x:L):ord x (ext (udG p q r))=
   2*ord x (ext w)+2*ord x (ext a):=by
  rw[we,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),
   ord_pow x (ne _ wn),ord_pow x (ne _ an)]
  rfl
 have ke (x:L):(ord x (ext (udG p q r))-4*udQ D x)%2=0:=by
  have k:=wo x
  clear * - k
  omega
 by_cases prod: ∂ (ext R*ext T)=0
 ·have rt (x:L):(ord x (ext R)+ord x (ext T))%2=0:=by
   rw[←ord_mul x (ne _ Rn) (ne _ Tn)]
   exact ucs.flat_order (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod x
  have uo (x:L):ord x (ext u)=ord x (ext (planeMap q))+ord x (ext T)-ord x (ext a):=by
   unfold u
   rw[map_div₀,map_mul,ord_div x (mul_ne_zero (ne _ (nz _ qn)) (ne _ Tn)) (ne _ an),
    ord_mul x (ne _ (nz _ qn)) (ne _ Tn)]
  by_cases flat: ∂ (ext u)=0
  ·refine ⟨.flat,1,one_ne_zero,(by intro hx;cases hx),by simp[Case.cap,spatialDegree],fun x=> ⟨ke x,rt x,?_⟩⟩
   rw[←uo x]
   exact ucs.flat_order (ne _ uu) flat x
  refine ⟨.logarithm,∂ (ext u)/ext u,div_ne_zero flat (ne _ uu),fun _=> prod,?_,?_⟩
  ·rw[ufz flat (ne _ uu)]
   change _≤(0:ℤ)
   have c:=ujh _ flat
   clear * - c
   omega
  intro x
  have sx:ext w=(ext (c*R))^2+(ext u+ext y):=by rw[split,map_add,map_pow,map_add]
  have log:=log_bound _ _ _ _ (ne _ wn) (ne _ uu) (ne _ yy) flat sx x
  rw[uo] at log
  refine ⟨ke x,rt x,log.1,?_⟩
  have kd:=wo x
  have ht:0≤udQ D x:=by unfold udQ;split<;>decide
  have yt:ord x (ext (planeMap q))+ord x (ext R)-ord x (ext a)-ord x (ext e) ≤
    ord x (ext y):=by
   have dn0:0≤ord x (ext d):=by unfold d;rw[ucj];positivity
   unfold y
   rw[qe,map_div₀,map_mul,map_pow,map_mul,map_mul,map_mul,
    ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en),
    ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
    ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
   clear * - dn0
   omega
  refine le_trans (sub_le_sub (min_le_min ?_ ?_) (le_refl _)) log.2
  ·unfold evenPart
   unfold a at kd
   clear * - kd ht
   omega
  ·unfold evenPart
   unfold a e at yt
   clear * - yt
   omega
 ·have cap:=ucs.uDAI (ext R) (ext T) (ext (planeMap A.nu))
   _ (ne _ Tn) (ucs.ext_deriv (ucs.nu_low A)) tl rl prod
  refine ⟨.product,∂ (ext R*ext T),prod,(by intro hx;cases hx),by change _≤(NativeAlphaData.bound4 D s-2097152)/2;omega,?_⟩
  intro x
  have h:=ugV x (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod
  rw[ord_mul x (ne _ Rn) (ne _ Tn)] at h
  exact ⟨ke x,h⟩
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end

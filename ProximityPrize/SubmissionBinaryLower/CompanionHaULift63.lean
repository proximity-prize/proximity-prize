import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.CompanionHaUDefs63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32 Jet60
set_option maxHeartbeats 7000000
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
private theorem haUNz63 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def supportHaU63 (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem evenHaU63 {u:G} (un:u≠0) (ev:∀ x:L,ord x u%2=0) : ∂ u=0:=by
 by_contra bad
 let s:=supportHaU63 u∪supportHaU63 (∂ u)
 have h (v:G) (hc:supportHaU63 v⊆s):(∑ x∈s,ord x v)=spatialDegree v:=
  sum_ord_eq_intDegree v s (Finset.subset_union_left.trans hc) (Finset.subset_union_right.trans hc)
 have cmp:spatialDegree u ≤ spatialDegree (∂ u):=by
  rw[←h u Finset.subset_union_left,←h (∂ u) Finset.subset_union_right]
  apply Finset.sum_le_sum
  intro x _
  simpa only [ev x,sub_zero] using rational_derivative_lower_order x un bad
 have drop:=rational_derivative_spatial_degree_le u bad
 omega
private theorem haUOdd63 {f g:G} {t:L} {i j:ℤ} (nf:f≠0) (ng:g≠0)
 (eq:∂ f=∂ g) (fi:ord t f=i/2) (gj:ord t g=j/2) (ie:i%2=0) (je:j%2=0):
 i % 4 = 0 ∨ j ≤ i := by
 by_cases odd:ord t f%2=0
 ·left;omega
 have high:=rational_derivative_odd_order t nf (by omega : ord t f%2=1)
 have nd:∂ g≠0:=by rw[←eq];exact high.1
 have low:=rational_derivative_lower_order t ng nd
 rw[←eq,high.2] at low
 right;omega

theorem haUJet63 {g h x y u z:G} (q:Quad g h x y u z)
 (dg:∀ t:L,ord t g%2=0) (dh:∀ t:L,ord t h%2=0) (dx:∀ t:L,ord t x%2=0):
 ∃ (flatU:Bool) (U:G),U≠0 ∧ deg U≤0 ∧
   ∀ t:L,HaUPoint63 flatU (ord t x) (ord t y) (ord t u) (ord t z) (ord t U):=by
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=
   q.lift (evenHaU63 q.gn dg) (evenHaU63 q.hn dh) (evenHaU63 q.xn dx)
 by_cases f:∂ u₁=0
 ·refine ⟨true,1,one_ne_zero,by simp[spatialDegree],?_⟩
  have yz:∂ y₁=∂ z₁:=by rw[←s.link,rationalDerivative_add,f,zero_add]
  have xz:∂ x₁=∂ z₁:=(dlextra s.base).trans yz
  intro t
  obtain ⟨a,b⟩:=s.liftO ag ah ax ay au az t
  have even:=flat_order s.un f t
  have ue:=a.e
  have ut:=b.au.2
  exact ⟨by clear * - even ue ut;omega,
    haUOdd63 s.xn s.zn xz b.ax.2 b.az.2 a.c a.f,
    haUOdd63 s.zn s.xn xz.symm b.az.2 b.ax.2 a.f a.c,
    haUOdd63 s.yn s.zn yz b.ay.2 b.az.2 a.d a.f,
    haUOdd63 s.zn s.yn yz.symm b.az.2 b.ay.2 a.f a.d⟩
 refine ⟨false,dl u₁,div_ne_zero f s.un,dlmax _ s.un f,?_⟩
 intro t
 obtain ⟨_,b⟩:=s.liftO ag ah ax ay au az t
 exact s.uLow b f

theorem haUNative63
  {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {V W:G} (pass:Pass A r .ha V W):
    ∃ (flag:Bool) (aux:G),aux≠0 ∧ deg aux≤0 ∧ ∀ x:L,
      HaUAt63 flag (ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x) (ord x (ext A.layer.next))
       (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
       (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
       (ord x (ext R)) (ord x (ext T)) (alphaThreeCredit D x) (ord x aux):=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=haUNz63 _ D.g2_ne_zero
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=haUNz63 _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> haUNz63 _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have gn:g≠0:=div_ne_zero en dn
 have jn:J≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
 have rel:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[←A.gamma_eq,map_pow,map_pow]
 have ue:nativeShiftedQuotient s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:nativeDeterminantValue p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> native_determinant_nonzero s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 have cn:c≠0:=haUNz63 _ (C_ne_zero.mpr A.gamma_ne)
 have rord (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
  unfold c
  rw[extended_constant_order,zero_add]
 let U:=planeMap q*T/a
 let Z₀:=f*e*d*R/a
 let b:=(c*R)^2
 have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn Rn)
 have uu:U≠0:=div_ne_zero (mul_ne_zero (haUNz63 _ qn) Tn) an
 have zz:Z₀≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have ph:A.phi=d*R+e*T:=rfl
 have split:U+Z₀=g*J:=by
  unfold g J U Z₀
  rw[qe,ph]
  field_simp
  ring
 have rel₂:g*Z₀=U*(R/T):=by
  unfold g U Z₀
  rw[qe]
  field_simp
 have eb:=ne _ bb
 have qu:Quad (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext Z₀/ext b):=by
  refine ⟨ne _ gn,ne _ (div_ne_zero Rn Tn),div_ne_zero (ne _ wn) eb,
     div_ne_zero (ne _ (mul_ne_zero gn jn)) eb,div_ne_zero (ne _ uu) eb,
     div_ne_zero (ne _ zz) eb,?_,?_,?_⟩
  ·have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[←add_div,←map_add,wb,div_self eb]
  ·rw[←add_div,←map_add,split]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext Z₀),←map_mul,rel₂,map_mul]
 have co (x:L) :
   (ord x (ext g)=ord x (ext e)-ord x (ext d)) ∧
   (ord x (ext (R/T))=ord x (ext R)-ord x (ext T)) ∧
   (2*ord x (ext w/ext b)=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)-4*ord x (ext R)) ∧
   (2*ord x (ext (g*J)/ext b)=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (nativeShiftedQuotient s q r)))-2*ord x (ext a)-4*ord x (ext R)) ∧
   (ord x (ext U/ext b)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R)) ∧
   (ord x (ext Z₀/ext b)=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R)):=by
  have uo:=congrArg (fun a=> ord x (ext a)) ue
  have wo:=congrArg (fun a=> ord x (ext a)) we
  simp only[map_mul,map_pow] at uo wo
  rw[ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw[ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ wn),
   ord_pow x (ne _ an)] at wo
  have ge:ord x (ext g)=ord x (ext e)-ord x (ext d):=by
   unfold g
   rw[map_div₀,ord_div x (ne _ en) (ne _ dn)]
  have je:ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a):=by
   unfold J
   simp only[map_mul,map_div₀]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn)) (ne _ an),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn),ord_mul x (ne _ fn) (ne _ pn)]
  have bo:ord x (ext b)=2*ord x (ext R):=by
   unfold b
   rw[map_pow,ord_pow x (ne _ (mul_ne_zero cn Rn)),rord];rfl
  have Uo:ord x (ext U)=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a):=by
   unfold U
   rw[qe,map_div₀,map_mul,map_mul,map_pow,ord_div x
     (mul_ne_zero (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn)) (ne _ an),
     ord_mul x (mul_ne_zero (ne _ fn) (pow_ne_zero _ (ne _ en))) (ne _ Tn),
     ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en)]
   rfl
  have Zo:ord x (ext Z₀)=ord x (ext f)+ord x (ext e)+ord x (ext d)+ord x (ext R)-ord x (ext a):=by
   unfold Z₀
   simp only[map_div₀,map_mul]
   rw[ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
     ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
     ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
  refine ⟨ge,?_,?_,?_,?_,?_⟩
  ·rw[map_div₀,ord_div x (ne _ Rn) (ne _ Tn)]
  ·rw[ord_div x (ne _ wn) eb,bo]
   omega
  ·rw[ord_div x (ne _ (mul_ne_zero gn jn)) eb,bo,map_mul,ord_mul x (ne _ gn) (ne _ jn),ge,je]
   omega
  ·rw[ord_div x (ne _ uu) eb,bo,Uo]
  rw[ord_div x (ne _ zz) eb,bo,Zo]
  ring
 have half (x:L):ord x (ext g)%2=0 ∧ ord x (ext (R/T))%2=0 ∧ ord x (ext w/ext b)%2=0:=by
  obtain ⟨ge,he,xe,_,_,_⟩:=co x
  obtain ⟨xr,yr,ux,zx,hx,_,_,_,_,_,pick⟩:=(pass.atSite x).atPlace
  have op:=pick.new
  simp only[Tag.extra] at op
  change 2*xr=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)-4*ord x (ext R) at hx
  have xx:=op.1.c
  rw[ge,he]
  exact ⟨op.1.a,op.1.b,by clear * - hx xe xx;omega⟩
 obtain ⟨flag,aux,hn,hd,auxp⟩:=haUJet63 qu (fun t=>(half t).1)
   (fun t=>(half t).2.1) (fun t=>(half t).2.2)
 refine ⟨flag,aux,hn,hd,?_⟩
 intro x xr yr ux zx hx hy hu hz
 obtain ⟨_,_,xe,ye,ue₀,ze₀⟩:=co x
 rw[sub_add_cancel] at hx
 change 2*xr=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)-4*ord x (ext R) at hx
 change 2*yr=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (nativeShiftedQuotient s q r)))-2*ord x (ext a)-4*ord x (ext R) at hy
 have ex:xr=ord x (ext w/ext b):=by clear * - hx xe;omega
 have ey:yr=ord x (ext (g*J)/ext b):=by clear * - hy ye;omega
 have eu:ux=ord x (ext U/ext b):=hu.trans ue₀.symm
 have ez:zx=ord x (ext Z₀/ext b):=hz.trans ze₀.symm
 rw[ex,ey,eu,ez]
 exact auxp x
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

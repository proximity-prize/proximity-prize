import ProximityPrize.SubmissionBinaryLower.CpCuts60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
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
def height {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   (max A.layer.num.natDegree A.layer.den.natDegree:ℤ)-A.layer.den.natDegree
noncomputable def distance {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):ℤ:=
   deg A.phi-(A.layer.den.natDegree:ℤ)+524288
def BonusSite63 (c:Tag) (flag:Bool) (K₇ O L₇ A G₇ Y₀ R T V W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    detail63 c flag (G₇-Y₀) (R-T) x y u z V W
def BonusSite64 (c:Tag) (flag active:Bool) (K₇ O L₇ A G₇ Y₀ R T V U W:ℤ):Prop:=
 ∃ x y u z:ℤ,2*x=K₇-2*A-4*R∧2*y=O+2*G₇-L₇-2*A-4*R∧u=O+2*G₇+T-A-2*R∧z=O+G₇+Y₀-A-R∧
    detail64 c flag active (G₇-Y₀) (R-T) x y u z V U W
structure Pass {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T) (r:K[X])
  (c:Tag) (v l:G):Prop where
 same:c.zero=true↔A.P=0
 vn:v≠0
 ln:l≠0
 vc:deg v≤c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*deg T) (height A) (deg R)
 lc:deg l≤c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)
 atSite:∀ x:L,Loc c (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l)
 bonus:∃ (flag active:Bool) (extra:G),extra≠0 ∧ deg extra≤cap63 c flag (NativeAlphaData.bound4 D s) (distance A) ∧
  ∀ x:L,BonusSite64 c flag active (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra)
 pb:c=.pb→2*deg v≤4*deg T+max
  (deg (nativeDeterminantValue p q r)-2*(deg A.layer.next+2*(A.layer.den.natDegree:ℤ))-2*deg R)
  (2*height A)
theorem native
  {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (tr:deg R=deg T+524288)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<506021):∃ c v l,Pass A r c v l:=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.g2_ne_zero
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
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
 obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [spatialDegree_extend jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[spatialDegree_extend jK _ zero]
  exact rd.resolve_left zero
 have eq:ext w=(ext (c*R))^2+ext g*ext J:=by unfold w;simp only[map_add,map_pow,map_mul]
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have gu:ext g+ext (planeMap A.nu)≠0 →
   deg (ext g+ext (planeMap A.nu))≤
    height A:=by
  unfold height
  rw[←map_add]
  have form:g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den:=by
   unfold g e d
   simp only[NativeAlphaData.G,alphaG,map_add,map_mul]
   field_simp[show planeMap A.layer.den≠0 from dn]
   linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
  rw[form]
  intro n
  have vn:=(_root_.map_ne_zero ext).mp n
  have nl:planeMap (C A.gamma*A.layer.num)≠0:=
   fun z=> vn (by rw[z,zero_div])
  rw[spatialDegree_extend jK _ vn,spatialDegree_div nl dn,
    spatialDegree_algebraMap,spatialDegree_algebraMap]
  have m:natDegree (C A.gamma*A.layer.num)≤(C A.gamma).natDegree+A.layer.num.natDegree:=natDegree_mul_le
  rw[natDegree_C,zero_add] at m
  omega
 have rord (x:L):ord x (ext (c*R))=ord x (ext R):=by
  rw[map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
  unfold c
  rw[extended_constant_order,zero_add]
 let U:=planeMap q*T/a
 let Z₀:=f*e*d*R/a
 let b:=(c*R)^2
 have bb:b≠0:=pow_ne_zero _ (mul_ne_zero cn Rn)
 have uu:U≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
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
 have gf:g+R/T=A.phi/(d*T):=by
  unfold g
  rw[ph]
  field_simp
  ring
 have dg:distance A=deg (ext g+ext (R/T))+deg (ext R):=by
  rw[←map_add,gf,spatialDegree_extend jK _ (div_ne_zero pn (mul_ne_zero dn Tn)),
    spatialDegree_div pn (mul_ne_zero dn Tn),spatialDegree_mul dn Tn,
    spatialDegree_extend jK _ Rn]
  unfold d
  rw[spatialDegree_algebraMap]
  unfold distance
  omega
 have eb:=ne _ bb
 have qu:Quad (ext g) (ext (R/T)) (ext w/ext b) (ext (g*J)/ext b) (ext U/ext b) (ext Z₀/ext b):=by
  refine ⟨ne _ gn,ne _ (div_ne_zero Rn Tn),div_ne_zero (ne _ wn) eb,
     div_ne_zero (ne _ (mul_ne_zero gn jn)) eb,div_ne_zero (ne _ uu) eb,
     div_ne_zero (ne _ zz) eb,?_,?_,?_⟩
  ·have wb:w+g*J=b:=by unfold w b;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
   rw[←add_div,←map_add,wb,div_self eb]
  ·rw[←add_div,←map_add,split]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (ext Z₀),←map_mul,rel₂,map_mul]
 have t' :deg (ext R)=deg (ext T)+524288:=by
  rw[spatialDegree_extend jK _ Rn,spatialDegree_extend jK _ Tn,tr]
 obtain ⟨k,v,l,⟨flag,active,extra,en63,lim63,info⟩,j⟩:=choose qu (decide (A.P=0)) (map_div₀ ext R T) (ne _ Rn) (ne _ Tn)
  (ext_deriv (nu_low A)) gu (by unfold height;omega) tl rl (nu_split39 A) (nu_split52 A) t' dg
 have vc:=j.vc
 have lc:=j.lc
 rw[spatialDegree_extend jK _ Rn,spatialDegree_extend jK _ Tn] at vc
 rw[sub_add_cancel] at lc lim63
 have both63 (x:L):Loc k (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) ∧
  BonusSite64 k flag active (ord x (ext (nativeDeterminantValue p q r))) (ord x (ext A.layer.next))
  (-ord x (ext (nativeShiftedQuotient s q r))) (ord x (ext (planeMap (D.gj 2))))
  (ord x (ext (planeMap A.G))) (ord x (ext (planeMap A.layer.den)))
  (ord x (ext R)) (ord x (ext T)) (ord x v) (ord x l) (ord x extra):=by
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
  have tri:=triangle qu.xn qu.yn one_ne_zero qu.base x
  rw[ord_one] at tri
  have tri' :=triangle qu.un qu.zn qu.yn qu.link x
  have newSite:=info x
  have site:=j.point x
  rw[ge,map_div₀,ord_div x (ne _ Rn) (ne _ Tn)] at site newSite
  let xx:=ord x (ext w/ext b)
  let yy:=ord x (ext (g*J)/ext b)
  let uu63:=ord x (ext U/ext b)
  let zz63:=ord x (ext Z₀/ext b)
  suffices rel63:2*xx=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)-4*ord x (ext R) ∧
    2*yy=ord x (ext f)+2*ord x (ext e)-(-ord x (ext (nativeShiftedQuotient s q r)))-2*ord x (ext a)-4*ord x (ext R) ∧
    uu63=ord x (ext f)+2*ord x (ext e)+ord x (ext T)-ord x (ext a)-2*ord x (ext R) ∧
    zz63=ord x (ext f)+ord x (ext e)+ord x (ext d)-ord x (ext a)-ord x (ext R) by
   obtain ⟨a₁,a₂,a₃,a₄⟩:=rel63
   exact ⟨⟨⟨xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,tri,tri',site⟩⟩,xx,yy,uu63,zz63,a₁,a₂,a₃,a₄,newSite⟩
  dsimp only[xx,yy,uu63,zz63]
  refine ⟨?_,?_,?_,?_⟩
  ·rw[ord_div x (ne _ wn) eb,bo]
   omega
  ·rw[ord_div x (ne _ (mul_ne_zero gn jn)) eb,bo,map_mul,ord_mul x (ne _ gn) (ne _ jn),ge,je]
   omega
  ·rw[ord_div x (ne _ uu) eb,bo,Uo]
  rw[ord_div x (ne _ zz) eb,bo,Zo]
  ring
 refine ⟨k,v,l,⟨by rw[j.same];simp,j.vn,j.ln,vc,lc,fun x=>(both63 x).1,
   ⟨flag,active,extra,en63,lim63,fun x=>(both63 x).2⟩,?_⟩⟩
 intro hk
 have bound:=j.pb hk
 rw[spatialDegree_extend jK _ Tn,spatialDegree_div (ne _ wn) eb,
    spatialDegree_div (ne _ uu) eb,spatialDegree_extend jK _ wn,spatialDegree_extend jK _ uu,
    spatialDegree_extend jK _ gn,spatialDegree_extend jK _ (div_ne_zero Rn Tn),
    spatialDegree_div Rn Tn] at bound
 have ed:deg e=524288+(A.layer.den.natDegree:ℤ):=by
  unfold e planeMap
  rw[spatialDegree_algebraMap,A.G_degree bn qn q2 width]
  omega
 have gd:deg g=524288:=by
  unfold g
  rw[spatialDegree_div en dn]
  have ddeg:deg d=A.layer.den.natDegree:=by unfold d planeMap;rw[spatialDegree_algebraMap]
  omega
 have ud:deg U=deg A.layer.next+2*deg e+deg T-deg a:=by
  unfold U
  rw[spatialDegree_div (mul_ne_zero (nz _ qn) Tn) an,spatialDegree_mul (nz _ qn) Tn,congrArg spatialDegree qe,
   spatialDegree_mul fn (pow_ne_zero _ en),spatialDegree_pow en]
  rfl
 rw[we,spatialDegree_mul (pow_ne_zero _ wn) (pow_ne_zero _ an),spatialDegree_pow wn,spatialDegree_pow an]
 clear * - bound ed gd ud tr
 omega

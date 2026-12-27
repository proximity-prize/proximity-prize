import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGQuot47
set_option Elab.async false

set_option linter.all false
section UnitGroupOfFourthGClose47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem ord_cell47 {a b:K[X]} {x:L₀}
  (eq:rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  ord x (AlphaTerminalLog6430.lift47 a)=ord x (AlphaTerminalLog6430.lift47 b):=by
 rw[lift47_ord,lift47_ord,eq]
theorem cross47 {P Q:K→K[X]} {G:K[X]}
  (hs:10000000000≤ S.card) (gd:G.natDegree≤714480)
  (pn: ∀z∈S,P z≠0) (qn: ∀z∈S,Q z≠0)
  (par:Param47 S 344 P) (qar:Param47 S 344 Q)
  (pr: ∀z∈S,Profit47 G (AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z))):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,P z*Q w=P w*Q z:=by
 by_cases n: ∃z∈S,P z+Q z≠0
 swap
 ·push Not at n
  refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro z hz w hw
  have e (x:K) (h:x∈S):P x=Q x:=add_right_cancel ((n x h).trans (CharTwo.add_self_eq_zero _).symm)
  rw[e z hz,e w hw,mul_comm]
 have sum:Param47 S 344 (fun z=>P z+Q z):=par.add qar
 obtain ⟨A,asub,ad,an⟩:=sum.select_nonzero (T:=S) Finset.Subset.rfl n
 obtain ⟨B,ba,bd,be⟩:=par.select_degree asub (Finset.card_pos.mp (by omega))
 have bs:=ba.trans asub
 obtain ⟨D,db,dd,de⟩:=qar.select_degree bs (Finset.card_pos.mp (by omega))
 have ds:=db.trans bs
 obtain ⟨E,ed,eh,ep⟩:=par.select_roots ds (Finset.card_pos.mp (by omega)) (fun z h=>pn z (ds h)) G
 have es:=ed.trans ds
 obtain ⟨F,fe,fh,fq⟩:=qar.select_roots es (Finset.card_pos.mp (by omega)) (fun z h=>qn z (es h)) G
 have fa:=fe.trans (ed.trans (db.trans ba))
 obtain ⟨U,uf,uh,us⟩:=sum.select_roots (fa.trans asub) (Finset.card_pos.mp (by omega))
  (fun z h=>an z (fa h)) G
 have ua:=uf.trans fa
 have sub:=ua.trans asub
 have ue:=uf.trans fe
 have ud:=ue.trans ed
 have ub:=ud.trans db
 refine ⟨U,sub,by omega,?_⟩
 have plus (z:K) (hz:z∈U):AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1=AlphaTerminalLog6430.lift47 (P z+Q z)/AlphaTerminalLog6430.lift47 (Q z):=by
  rw[map_add,add_div,div_self (lift47_ne (qn z (sub hz)))]
 have non (z:K) (hz:z∈U):AlphaTerminalLog6430.lift47 (P z)/AlphaTerminalLog6430.lift47 (Q z)+1≠0:=by
  rw[plus z hz]
  exact div_ne_zero (lift47_ne (an z (ua hz))) (lift47_ne (qn z (sub hz)))
 intro z hz w hw
 have pz:=pn z (sub hz)
 have qz:=qn z (sub hz)
 have pw:=pn w (sub hw)
 have qw:=qn w (sub hw)
 apply lift47_inj
 rw[map_mul,map_mul]
 apply (div_eq_div_iff (lift47_ne qz) (lift47_ne qw)).mp
 apply g_equal47 (pr z (sub hz)) (pr w (sub hw))
 ·rw[spatialDegree_div (lift47_ne pz) (lift47_ne qz),
    spatialDegree_div (lift47_ne pw) (lift47_ne qw),lift47_degree _ pz,lift47_degree _ qz,
    lift47_degree _ pw,lift47_degree _ qw,be z (ub hz) w (ub hw),de z (ud hz) w (ud hw)]
 ·exact iff_of_false (non z hz) (non w hw)
 ·intro x nx
  change ord x (AlphaTerminalLog6430.lift47 G)≠0 at nx
  have rx:x∈roots47 G:=by
   apply Multiset.mem_toFinset.mpr
   by_contra notin
   apply nx
   rw[lift47_ord,←count_roots,Multiset.count_eq_zero.mpr notin,Int.natCast_zero]
  rw[plus z hz,plus w hw,ord_div _ (lift47_ne pz) (lift47_ne qz),
    ord_div _ (lift47_ne pw) (lift47_ne qw),ord_div _ (lift47_ne (an z (ua hz))) (lift47_ne qz),
    ord_div _ (lift47_ne (an w (ua hw))) (lift47_ne qw),
    ord_cell47 (ep z (ue hz) w (ue hw) x rx),ord_cell47 (fq z (uf hz) w (uf hw) x rx),
    ord_cell47 (us z hz w hw x rx)]
  exact ⟨rfl,rfl⟩
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
private theorem scaled_fourth47 {p q:K[X]} {v:RatK}
  (eq:planeMap p=v^4*planeMap q):
  ∃a b:K[X],b≠0∧p*b^4=a^4*q:=by
 obtain ⟨a,b,n,vb⟩:=IsFractionRing.div_surjective K[X] v
 have bn:=nonZeroDivisors.ne_zero n
 refine ⟨a,b,bn,?_⟩
 apply IsFractionRing.injective K[X] RatK
 change planeMap _=planeMap _
 change planeMap a/planeMap b=v at vb
 rw[map_mul,map_mul,map_pow,map_pow,eq,←vb,div_pow]
 field_simp[plane_ne bn]
private theorem weighted_ne47 {G e p q:K[X]} {v:RatK}
  (gn:G≠0) (en:e≠0) (qn:q≠0) (eq:planeMap p=v^4*planeMap q):
  (G^4+Ndom*e^4)*p+Ndom*e^4*q≠0:=by
 obtain ⟨a,b,bn,f⟩:=scaled_fourth47 eq
 intro u
 have y:G^4*a^4+Ndom*e^4*(a^4+b^4)=0:=by
  apply mul_right_cancel₀ qn
  rw[zero_mul]
  linear_combination b^4*u-(G^4+Ndom*e^4)*f
 have d:=congrArg derivative y
 simp only[derivative_add,derivative_mul,derivative_fourth,zero_mul,mul_zero,
  zero_add,add_zero,derivative_zero] at d
 have dn:Ndom.derivative≠0:=by
  rw[locator_structure.1];exact C_ne_zero.mpr locator_structure.2.1
 have h:=(mul_eq_zero.mp d).resolve_left (mul_ne_zero dn (pow_ne_zero _ en))
 rw[h,mul_zero,add_zero] at y
 have a0:=(mul_eq_zero.mp y).resolve_left (pow_ne_zero 4 gn)
 rw[a0,zero_add] at h
 exact pow_ne_zero 4 bn h
def test (w:K):=j.ys*j.num w+Ndom*j.e^4*j.den w
def fixP (w:K):=j.test w*j.ys*Ndom*f.H*g.t^4
theorem test_ne (w:K) (hw:w∈S):j.test w≠0:=by
 obtain ⟨qn,_,v,eq⟩:=j.weight w hw
 exact weighted_ne47 j.gn j.en qn eq
theorem fix_ne (w:K) (hw:w∈S):j.fixP w≠0:=by
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (j.test_ne w hw) j.yn)
   ndomN) f.hn) (pow_ne_zero 4 g.tn)
theorem cross (h:f.GHard47) (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,j.num z*j.den w=j.num w*j.den z:=by
 have ed:=j.ed (Finset.card_pos.mp (by omega))
 have gd:=j.gd
 obtain ⟨pn,qn⟩:=j.param h hq
 exact cross47 hs (G:=j.G) (by omega) j.num_ne j.den_ne pn qn
  (fun z hz=> (j.weight z hz).2.1)
end Square.Frame
end Span47
end
end Family47
end
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
theorem den47_expand (a b G e:K[X]):
  den47 a b G e=Ndom*(G^4+Ndom*e^4)*(a*b).derivative+Ndom.derivative*G^4*a*b:=by
 unfold den47
 rw[derivative_mul (f:=a*b)]
 ring
private theorem scale_den47 {a d A:K[X]} (f0:d*A=a)
  (gd:d*A.derivative=a.derivative) (b G e:K[X]):
  den47 a b G e=d*den47 A b G e:=by
 rw[den47_expand,den47_expand,derivative_mul,derivative_mul]
 rw[←gd,←f0]
 ring
private theorem test_dvd47 (a b G e h t m:K[X]) {d A:K[X]}
  (f0:d*A=a) (gd:d*A.derivative=a.derivative):
  d^2*A∣(G^4+Ndom*e^4)*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t:=by
 let y:=G^4+Ndom*e^4
 let r:=den47 a b G e
 have adj:y*(a*b).derivative*Ndom+r=Ndom.derivative*G^4*a*b:=by
  have u:r=Ndom*y*(a*b).derivative+Ndom.derivative*G^4*a*b:=den47_expand a b G e
  rw[u,←add_assoc,show y*(a*b).derivative*Ndom=Ndom*y*(a*b).derivative by ring,
   CharTwo.add_self_eq_zero,zero_add]
 let m0:=(C (Ndom.coeff 1))^2*G^8*h^4*m^4
 have fact:y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t=
   e^4*(y*a^4*m0+r*Ndom*t^4*(Ndom.derivative*G^4*a*b)):=by
  rw[←adj]
  unfold r m0 qnum47 qden47
  ring
 change d^2*A∣y*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t
 rw[fact]
 have rd:r=d*den47 A b G e:=scale_den47 f0 gd _ _ _
 rw[rd,←f0]
 exact ⟨e^4*(y*d^2*A^3*m0+den47 A b G e*Ndom*t^4*(Ndom.derivative*G^4*b)),by ring⟩
private theorem test_transfer47 (a b G e h t m p q:K[X]) {d A:K[X]}
  (dn:d≠0) (f0:d*A=a) (gd:d*A.derivative=a.derivative)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  A∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*den47 A b G e^2*t^4:=by
 obtain ⟨k,ke⟩:=test_dvd47 a b G e h t m f0 gd
 have factor:qden47 a b G e t=d^2*den47 A b G e^2*t^4:=by
  rw[qden47,scale_den47 f0 gd,mul_pow]
 refine ⟨k*q,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 dn)
 rw[factor] at eq ke
 linear_combination q*ke-(G^4+Ndom*e^4)*eq
theorem deflate47 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃d:F[X],d≠0∧d*denominator a=a∧d*(denominator a).derivative=a.derivative:=by
 let d:=EuclideanDomain.gcd a a.derivative
 have da:d∣a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:=ne_zero_of_dvd_ne_zero an da
 have f0:d*denominator a=a:=EuclideanDomain.mul_div_cancel' dn da
 obtain ⟨an0,rel⟩:=denominator_nonzero_and_relation a an
 refine ⟨d,dn,f0,?_⟩
 apply mul_left_cancel₀ an0
 calc
  _=(denominator a).derivative*(d*denominator a):=by ring
  _=_:=by rw[f0,rel]
private theorem test_last47 (A b G e t u:K[X]) (cp:IsCoprime A A.derivative)
  (tr:A∣u*den47 A b G e^2*t^4):
  A∣u*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 have sq:Squarefree A:=(show A.Separable from cp).squarefree
 let y:=G^4+Ndom*e^4
 have dv:A∣u*t^2*den47 A b G e:=by
  apply (sq.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[show (u*t^2*den47 A b G e)^2=u*den47 A b G e^2*t^4*u by ring]
  exact dvd_mul_of_dvd_left tr _
 rw[den47_expand,derivative_mul] at dv
 apply cp.dvd_of_dvd_mul_right
 change A∣u*y*Ndom*t^2*b*A.derivative
 have tmp:A∣u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b):=
  ⟨u*t^2*(Ndom*y*b.derivative+Ndom.derivative*G^4*b),by ring⟩
 have d0:=dvd_sub dv tmp
 rw[show u*t^2*(Ndom*(G^4+Ndom*e^4)*(A.derivative*b+A*b.derivative)+Ndom.derivative*G^4*A*b)-
     u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b)=u*y*Ndom*t^2*b*A.derivative
   by unfold y;ring] at d0
 exact d0
theorem test_row47 (a b G e h t m p q:K[X]) (an:a≠0)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  denominator a∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 obtain ⟨d,dn,f0,gd⟩:=deflate47 a an
 exact test_last47 _ b G e t _ (reduced_coprime _ an)
  (test_transfer47 a b G e h t m p q dn f0 gd eq)
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
set_option maxHeartbeats 260000 in
theorem eq_roots_dvd47 {p a b j:K[X]} (pn:p≠0) (an:a≠0) (jp:j∣p) (ja:j∣a)
  (same: ∀x∈roots47 p,rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  j∣b:=by
 have jn:j≠0:=ne_zero_of_dvd_ne_zero pn jp
 let k:=normalize j
 have km:k.Monic:=monic_normalize jn
 have kp:k∣p:=(normalize_dvd_iff).mpr jp
 have ka:k∣a:=(normalize_dvd_iff).mpr ja
 have kma:k.map ι₀∣a.map ι₀:=by
  obtain ⟨d,h⟩:=ka
  exact ⟨d.map ι₀,by rw[h,Polynomial.map_mul]⟩
 have kmp:k.map ι₀∣p.map ι₀:=by
  obtain ⟨d,h⟩:=kp
  exact ⟨d.map ι₀,by rw[h,Polynomial.map_mul]⟩
 apply (normalize_dvd_iff).mp
 apply (Polynomial.map_dvd_map ι₀ (ι₀).injective km).mp
 apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero km.ne_zero)
 apply Multiset.le_iff_count.mpr
 intro x
 rw[count_roots,count_roots]
 by_cases hx:x∈roots47 p
 ·rw[←same x hx]
  exact rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero an)
   kma x
 ·have z:rootMultiplicity x (p.map ι₀)=0:=by
   rw[←count_roots,Multiset.count_eq_zero]
   exact fun h=> hx (Multiset.mem_toFinset.mpr h)
  have h:rootMultiplicity x (k.map ι₀)≤ rootMultiplicity x (p.map ι₀):=
   rootMultiplicity_le_rootMultiplicity_of_dvd (map_ne_zero pn)
    kmp x
  exact h.trans (by rw[z];omega)
theorem Param47.select_gcd {u:K→ K[X]} {i:ℕ} {T:Finset K}
  (hu:Param47 S i u) (sub:T⊆S) (n: ∀z∈T,u z≠0) (p:K[X]) (pn:p≠0)
  (many:p.natDegree*i< T.card):
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∃A:K[X],A≠0∧A∣p ∧
   ∀z∈U,A∣u z∧∀b:K[X],b∣p→b∣u z→b∣A:=by
 obtain ⟨U,us,cap,e⟩:=hu.select_roots sub (Finset.card_pos.mp (by omega)) n p
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 let A:=gcd p (u w)
 have ap:A∣p:=gcd_dvd_left _ _
 refine ⟨U,us,cap,A,ne_zero_of_dvd_ne_zero pn ap,ap,?_⟩
 intro z hz
 refine ⟨eq_roots_dvd47 pn (n w (us hw)) ap (gcd_dvd_right _ _) (e w hw z hz),?_⟩
 intro b bp bz
 exact dvd_gcd bp (eq_roots_dvd47 pn (n z (us hz)) bp bz (e z hz w hw))
end Span47
end
end Family47
end
section
set_option maxHeartbeats 350000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
private theorem times_gcd47 {a b d p:K[X]} (f0:d∣p*a) (f1:d∣p*b):
  d∣p*gcd a b:=(dvd_gcd f0 f1).trans (gcd_mul_left' _ _ _).dvd
def Trim47 (width k:ℕ) (A a b c:K[X]):Prop:=
 ∃u a0 b0 c0:K[X],u≠0∧a=A*u*a0∧b=u*b0∧c=u*c0 ∧
  a0.natDegree≤ min width (k-A.natDegree)∧b0.natDegree≤ k
theorem trim47 {width k:ℕ} {A p a b c:K[X]} (an:a≠0) (ad:a.natDegree≤ k)
  (bd:b.natDegree≤ k) (wide:a.natDegree≤(denominator a).natDegree+width)
  (ap:A∣p) (aa:A∣a) (core: ∀j:K[X],j∣p→j∣a→j∣A)
  (ab:denominator a∣p*b) (ac:denominator a∣p*c):
  Trim47 width k A a b c:=by
 let d:=denominator a
 obtain ⟨r,ar⟩:=aa
 let u:=gcd r (gcd b c)
 have ug:u∣gcd b c:=gcd_dvd_right _ _
 obtain ⟨a0,ra⟩:u∣r:=gcd_dvd_left _ _
 obtain ⟨b0,rb⟩:=ug.trans (gcd_dvd_left _ _)
 obtain ⟨c0,rc⟩:=ug.trans (gcd_dvd_right _ _)
 have ae:a=A*u*a0:=by rw[ar,ra,mul_assoc]
 have au:A*u≠0:=by intro n;exact an (by rw[ae,n,zero_mul])
 have un:=right_ne_zero_of_mul au
 have a0n:a0≠0:=by intro n;exact an (by rw[ae,n,mul_zero])
 obtain ⟨h,_,he,_⟩:=deflate47 a an
 have da:d∣a:=⟨h,by rw[mul_comm];exact he.symm⟩
 have dr:d∣p*r:=da.trans (by rw[ar];exact mul_dvd_mul_right ap _)
 have dp:d∣p*u:=times_gcd47 dr (times_gcd47 ab ac)
 have d0:gcd d p∣A:=core _ (gcd_dvd_right _ _) ((gcd_dvd_left _ _).trans da)
 have d1:d∣A*u:=(dvd_gcd_mul_of_dvd_mul dp).trans (mul_dvd_mul_right d0 _)
 refine ⟨u,a0,b0,c0,un,ae,rb,rc,?_,?_⟩
 ·have d2:=natDegree_le_of_dvd d1 au
  have eqd:=congrArg natDegree ae
  rw[natDegree_mul au a0n] at eqd
  unfold d at d2
  have de:=natDegree_mul (left_ne_zero_of_mul au) un
  omega
 ·by_cases n:b0=0
  ·simp[n]
  rw[rb,natDegree_mul un n] at bd
  omega
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
section
private def Bound47 (a:K[X]) (k:ℕ):=a.natDegree≤ k
namespace Bound47
variable {a b:K[X]} {i k:ℕ}
private theorem add (ha:Bound47 a i) (hb:Bound47 b k):Bound47 (a+b) (max i k):=
 (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem mul (ha:Bound47 a i) (hb:Bound47 b k):Bound47 (a*b) (i+k):=
 natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem pow (ha:Bound47 a i) (d:ℕ):Bound47 (a^d) (d*i):=by
 unfold Bound47
 rw[natDegree_pow];exact Nat.mul_le_mul_left _ ha
private theorem deriv (ha:Bound47 a i):Bound47 a.derivative i:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ha)
end Bound47
theorem fix_degree (w:K) (hw:w∈S):(j.fixP w).natDegree≤40000000:=by
 have a:Bound47 (f.a w) 364176:=f.ad w hw
 have b:Bound47 (f.b w) 364176:=f.bd w hw
 have h:Bound47 f.H 2097152:=f.hu
 have t:Bound47 g.t 728352:=g.td
 have M:Bound47 Ndom 2097152:=locator_degree.le
 have μ:Bound47 (C (Ndom.coeff 1)) 0:=(natDegree_C _).le
 have y:Bound47 j.ys 162967:=j.ybound
 have e:Bound47 j.e 172800:=j.ed ⟨w,hw⟩
 have m:Bound47 (j.mz w) 172800:=j.mz_deg w
 have G:Bound47 j.G 714480:=by
  have d:=j.gd
  unfold Bound47 at *
  omega
 have u:=a.mul (h.mul b)
 have d:=(((e.pow 4).mul u.deriv).mul (M.pow 2)).add ((G.pow 4).mul (u.mul M).deriv)
 have z:=(d.pow 2).mul (t.pow 4)
 have c:=((((μ.pow 2).mul (a.pow 4)).mul (G.pow 8)).mul (h.pow 4)).mul (m.pow 4)
 have p:=(e.pow 4).mul (c.add (((u.deriv.mul d).mul (M.pow 2)).mul (t.pow 4)))
 have test:=(y.mul p).add ((M.mul (e.pow 4)).mul z)
 have f0:=(((test.mul y).mul M).mul h).mul (t.pow 4)
 unfold Bound47 at f0
 exact f0.trans (by decide)
end
section
theorem test_row (w z:K) (hz:z∈S) (eq:j.num z*j.den w=j.num w*j.den z):
  denominator (f.a z)∣j.fixP w*f.b z∧denominator (f.a z)∣j.fixP w*f.c z:=by
 let d:=denominator (f.a z)
 let t:=j.test w*j.ys*Ndom
 have b:d∣t*g.t^2*(f.H*f.b z):=
  test_row47 (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z) (j.num w) (j.den w) (f.an z hz) eq
 have f0:j.fixP w=t*g.t^2*f.H*g.t^2:=by change t*f.H*g.t^4=_;ring
 obtain ⟨k,_,ka,_⟩:=deflate47 (f.a z) (f.an z hz)
 have da:d∣f.a z:=⟨k,by rw[mul_comm];exact ka.symm⟩
 have row:=(s.eq_row z hz).1
 rw[g.dn] at row
 rw[f0]
 constructor
 ·rw[show t*g.t^2*f.H*g.t^2*f.b z=t*g.t^2*(f.H*f.b z)*g.t^2 by ring]
  exact dvd_mul_of_dvd_left b _
 ·rw[show t*g.t^2*f.H*g.t^2*f.c z=f.H*(t*g.t^2*(g.t^2*f.c z)) by ring,←row,mul_add (t*g.t^2),
   ←mul_assoc (t*g.t^2) (f.H*f.b z)]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right
   (dvd_mul_of_dvd_left da _) _) (dvd_mul_of_dvd_left b _)) _
include j in
theorem pick (h:f.GHard47) (hq:q=1∨q=2) (hs:10000000000≤ S.card) (wide:f.Wider):
  ∃ U⊆S,500000000≤ U.card∧∃A:K[X],A≠0∧A.natDegree≤ l.cap ∧
    ∀z∈U,∃b0:K[X],f.b z≠0∧f.b z=f.roots52^2*b0∧(f.b z).natDegree≤l.cap ∧
     Trim47 (peak49 f) l.cap A (f.a z) b0 (f.c z):=by
 obtain ⟨T,ts,tc,e⟩:=j.cross h hq hs
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< T.card by omega)
 have deg:=j.fix_degree w (ts hw)
 have pre: f.roots52∣f.a w:=(f.rootRows52 w (ts hw)).1
 have fn:=ne_zero_of_dvd_ne_zero (f.an _ (ts hw)) pre
 have top:=(natDegree_le_of_dvd pre (f.an _ (ts hw))).trans (f.ad _ (ts hw))
 let fixed:=j.fixP w*f.roots52^2
 have pn:fixed≠0:=mul_ne_zero (j.fix_ne w (ts hw)) (pow_ne_zero 2 fn)
 have fd:fixed.natDegree≤41000000:=by
  have bound:=natDegree_mul_le (p:=j.fixP w) (q:=f.roots52^2)
  rw[natDegree_pow] at bound
  unfold fixed
  omega
 obtain ⟨U,ut,uc,A,an,ap,core⟩:=
  h.1.select_gcd ts (fun z hz=> f.an z (ts hz)) fixed pn (by omega)
 have us:=ut.trans ts
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have ad:=(natDegree_le_of_dvd (core x hx).1 (f.an x (us hx))).trans (l.limits x (us hx)).1
 refine ⟨U,us,by omega,A,an,ad,?_⟩
 intro z hz
 obtain ⟨b,c⟩:=j.test_row w z (us hz) (e z (ut hz) w hw)
 have gap:(f.a z).natDegree≤(denominator (f.a z)).natDegree+peak49 f:=by
  have le:(f.a z).natDegree-(denominator (f.a z)).natDegree≤ peak49 f:=
   Finset.le_sup (f:=fun y=>(f.a y).natDegree-(denominator (f.a y)).natDegree) (us hz)
  omega
 obtain ⟨d,σ,v,_,_,be,_⟩:=l.rows z (us hz)
 have non:f.b z≠0:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[be];exact v.input.bn)
 obtain ⟨b0,hb⟩:=(f.rootRows52 _ (us hz)).2.1
 have bb:=(l.limits z (us hz)).2
 have lim:=natDegree_le_of_dvd (show b0∣f.b z by rw[hb];exact dvd_mul_left _ _) non
 refine ⟨b0,non,hb,bb,trim47 (f.an z (us hz)) (l.limits z (us hz)).1
  (lim.trans bb) gap ap (core z hz).1 (core z hz).2 ?_ ?_⟩
 ·unfold fixed
  rw[mul_assoc,←hb]
  exact b
 ·unfold fixed
  rw[mul_right_comm]
  exact dvd_mul_of_dvd_left c _
end
end Square.Frame
end Span47
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
def Prim:Prop:=
 ∀ c:K[X],c∣s.D→(∀i,c∣s.u i)→(∀i,c∣s.v i)→IsUnit c
private theorem drop_deg {c g:K[X]} (cn:c≠0):g.natDegree≤(c*g).natDegree:=by
 by_cases n:g=0
 ·simp[n]
 rw[natDegree_mul cn n]
 omega
theorem primitive (flat: ∀ i,s.T i=0):
  ∃ r:f.Span47,(∀i,r.T i=0)∧r.Prim:=by
 classical
 let pred (n:ℕ):= ∃ t:f.Span47,(∀i,t.T i=0)∧t.D.natDegree=n
 have someP: ∃n,pred n:=⟨_,s,flat,rfl⟩
 obtain ⟨t,tflat,te⟩:=Nat.find_spec someP
 refine ⟨t,tflat,?_⟩
 intro c cd cu cv
 obtain ⟨m,md⟩:=cd
 choose u ue using cu
 choose v ve using cv
 have cn:c≠0:=by intro h;apply t.dn;rw[md,h,zero_mul]
 have mn:m≠0:=by intro h;apply t.dn;rw[md,h,mul_zero]
 let U:=fun i=> m*(f.recv i)^2+f.H^2*u i
 let V:=fun i=> m*(f.recv i)^4+f.H^3*v i
 have eU (i:Fin 2):t.U i=c*U i:=by
  rw[t.ui,ue,md];unfold U;ring
 have eV (i:Fin 2):t.V i=c*V i:=by
  rw[t.vi,ve,md];unfold V;ring
 have mdg:=t.dd
 rw[md,natDegree_mul cn mn] at mdg
 let r:f.Span47:=⟨m,mn,by omega,U,V,u,v,fun i=>
  (drop_deg cn).trans (by rw[←eU];exact t.ud i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.vd i),fun i=>
  (Nat.add_le_add_right (drop_deg cn) _).trans (by rw[←eU];exact t.sharpU i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.sharpV i),fun _=> rfl,fun _=> rfl⟩
 have rf (i:Fin 2):r.T i=0:=by
  have d:=tflat i
  rw[T,md,ue,show c*m*(c*u i)=c^2*(m*u i) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ cn)
 have bd:Nat.find someP≤ m.natDegree:=Nat.find_min' someP ⟨r,rf,rfl⟩
 rw[md,natDegree_mul cn mn] at te
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree cn,show c.natDegree=0 by omega]
 rfl
theorem flat_factor (flat: ∀ i,s.T i=0):
  ∃ d k:K[X],d≠0∧s.D=d*k^2∧∀ i,d∣s.u i:=by
 let g:=EuclideanDomain.gcd s.D s.D.derivative
 have gd:g∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have ge:g∣s.D.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by intro h;rw[h] at gd;exact s.dn (zero_dvd_iff.mp gd)
 have gf:g.derivative=0:=by
  have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab s.D s.D.derivative)
  simp only[derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
  have dg:g∣g.derivative:=by
   change g∣(EuclideanDomain.gcd s.D s.D.derivative).derivative
   rw[eg]
   exact dvd_add (dvd_add (dvd_mul_of_dvd_left ge _) (dvd_mul_of_dvd_left gd _))
    (dvd_mul_of_dvd_left ge _)
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz)
 obtain ⟨k,ke⟩:=(derivative_eq_zero_iff_sq _).mp gf
 obtain ⟨d,de⟩:=gd
 refine ⟨d,k,fun h=> s.dn (by rw[de,h,mul_zero]),by rw[de,ke,mul_comm],?_⟩
 intro i
 have u:=flat i
 rw[T,derivative_mul] at u
 have sv:s.D∣s.D.derivative*s.u i:=by
  rw[(eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)]
  exact dvd_mul_right _ _
 have e:s.D∣g*s.u i:=by
  unfold g
  rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm s.D.derivative]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left sv _)
 rw[de] at e
 exact (mul_dvd_mul_iff_left gn).mp e
end
section
theorem generic_labels {D:K[X]} (dn:D≠0) (F:K→K[X]) (S:Finset K)
  (pair: ∀{z y:K},z≠y → ∀{x:K[X]},x∣D→x∣F z→x∣F y→IsUnit x):
  ∃ U⊆S,S.card≤ U.card+D.natDegree∧∀ z∈U,IsCoprime D (F z):=by
 classical
 let G:K→ K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  apply EuclideanDomain.gcd_isUnit_iff.mp
  have l:EuclideanDomain.gcd (G z) (G y)∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have r:EuclideanDomain.gcd (G z) (G y)∣G y:=EuclideanDomain.gcd_dvd_right _ _
  exact pair h (l.trans (gD z)) (l.trans (gF z)) (r.trans (gF y))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
theorem clean_rows (pr:s.Prim) (hq:q=1∨q=2)
  {d:K[X]} (dn:d≠0) (de:d∣s.D) (du: ∀ i,d∣s.u i):
  ∃ U⊆S,S.card≤ U.card+d.natDegree ∧
   ∀ z∈U,d∣f.a z:=by
 have pair {z y:K} (h:z≠y) {x:K[X]} (xd:x∣d) (xz:x∣s.vz z)
   (xy:x∣s.vz y):IsUnit x:=by
  have dif:IsUnit (zc47 q z^2-zc47 q y^2):=by
   have e:zc47 q z^2-zc47 q y^2=(zc47 q z-zc47 q y)^2:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rw[e]
   exact (zc47_unit hq h).pow _
  have xv:x∣s.v 1:=by
   have d0:=dvd_sub xz xy
   rw[vz,vz,part,part,show s.v 0+zc47 q z^2*s.v 1-(s.v 0+zc47 q y^2*s.v 1)=
    (zc47 q z^2-zc47 q y^2)*s.v 1 by ring] at d0
   obtain ⟨a,e⟩:=dif.exists_right_inv
   exact d0.trans ⟨a,by rw[mul_right_comm,e,one_mul]⟩
  refine pr x (xd.trans de) (fun i=> xd.trans (du i)) ?_
  intro i
  fin_cases i
  ·have h0:=dvd_sub xz (dvd_mul_of_dvd_right xv (zc47 q z^2))
   rw[vz,part,show s.v 0+zc47 q z^2*s.v 1-zc47 q z^2*s.v 1=s.v 0 by ring] at h0
   exact h0
  ·exact xv
 obtain ⟨U,sub,large,good⟩:=generic_labels dn s.vz S pair
 refine ⟨U,sub,large,?_⟩
 intro z hz
 have dv:=de.trans (s.vz_dvd z (sub hz))
 have uz:d∣s.uz z:=dvd_add (du 0) (dvd_mul_of_dvd_right (du 1) _)
 apply (good z hz).dvd_of_dvd_mul_right
 simpa only [add_sub_cancel_right] using dvd_sub dv (dvd_mul_of_dvd_right uz (f.b z))
end
section
theorem cramer_col (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (D:K[X]) (a: ∀ i,D∣A i 0) (b: ∀ i,D∣A i 1)
  (j:Fin 4):D∣A.cramer B j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 by_cases e:j=0
 ·have u:(1:Fin 4)≠j:=by rw[e];decide
  have d:D∣A.updateCol j B (σ 1) 1:=by rw[Matrix.updateCol_ne u];exact b _
  exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
 have d:D∣A.updateCol j B (σ 0) 0:=by rw[Matrix.updateCol_ne (Ne.symm e)];exact a _
 exact d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
theorem cramer_value (A:Matrix (Fin 4) (Fin 4) K[X]) (B V:Fin 4→K[X])
  (D:K[X]) (h: ∀ i,A i ⬝ᵥ V=D*B i) (j:Fin 4):
  A.det*V j=D*A.cramer B j:=by
 have v:A *ᵥ V=D • B:=funext h
 have w:=congrArg (fun x=> A.adjugate *ᵥ x) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul,←Matrix.cramer_eq_adjugate_mulVec] at w
 exact congrFun w j
theorem clear_denom (pr:s.Prim) {E:K[X]}
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D∣E*s.v i):s.D∣E:=by
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair (A:=s.D) (B:=E) (Or.inl s.dn)
 have reduce {x:K[X]} (h:s.D∣E*x):r∣x:=by
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h
 have ru:=pr r (by rw[e];exact dvd_mul_left _ _)
   (fun i=> reduce (du i)) (fun i=> reduce (dv i))
 rw[e,e']
 exact mul_dvd_mul_left _ ru.dvd
theorem clear_denom_times (pr:s.Prim) {E d:K[X]}
  (de:d∣s.D) (sd: ∀i,d∣s.u i)
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D*d∣E*s.v i):s.D*d∣E:=by
 obtain ⟨t,te⟩:=s.clear_denom pr du (fun i=> (dvd_mul_right _ _).trans (dv i))
 have tv (i:Fin 2):d∣t*s.v i:=by
  have h:=dv i
  rw[te,mul_assoc,mul_dvd_mul_iff_left s.dn] at h
  exact h
 obtain ⟨g,r,w,gn,cop,e,e'⟩:=split_pair (A:=d) (B:=t)
  (Or.inl (fun h=> s.dn (zero_dvd_iff.mp (h ▸ de))))
 have rd:r∣d:=by rw[e];exact dvd_mul_left _ _
 have ru:=pr r (rd.trans de) (fun i=> rd.trans (sd i)) (fun i=> by
  have h:=tv i
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h)
 rw[te,e,e']
 exact mul_dvd_mul_left _ (mul_dvd_mul_left _ ru.dvd)
end
section
def localV:Fin 4→K[X]:= ![s.v 0,s.v 1,s.u 0,s.u 1]
def mainV:Fin 4→K[X]:= ![s.V 0,s.V 1,f.H*s.U 0,f.H*s.U 1]
theorem local_dvd (z:K) (hz:z∈S):s.D∣f.row z ⬝ᵥ s.localV:=by
 convert (s.eq_row z hz).2 using 1
 simp[row,localV,part,dotProduct,Fin.sum_univ_four]
 ring
theorem main_eq (z:K) (hz:z∈S):
  f.row z ⬝ᵥ s.mainV=s.D*f.c z:=by
 rw[←(s.eq_row z hz).1]
 simp[row,mainV,part,dotProduct,Fin.sum_univ_four]
 ring
theorem det_cover (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du: ∀i,d∣s.u i)
  (A:Matrix (Fin 4) (Fin 4) K[X])
  (rows: ∀i,∃z∈S,A i=f.row z∧d∣f.a z):s.D*d∣A.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣A i 0:=by rw[(e i).1];exact (e i).2
 have d1 (i:Fin 4):d∣A i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2 (C ((z i)^q)^4)
 have ex (i:Fin 4):s.D∣A i ⬝ᵥ s.localV:=by rw[(e i).1];exact s.local_dvd _ (hz i)
 choose B sol using ex
 have dv (j:Fin 4):s.D*d∣A.det*s.localV j:=by
  rw[cramer_value A B s.localV s.D sol j]
  exact mul_dvd_mul_left _ (cramer_col A B d d0 d1 j)
 apply s.clear_denom_times pr de du
 ·intro i;fin_cases i
  ·exact (dvd_mul_right _ _).trans (dv 2)
  ·exact (dvd_mul_right _ _).trans (dv 3)
 ·intro i;fin_cases i
  ·exact dv 0
  ·exact dv 1
private theorem denSlope71 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  (denominator a).natDegree≤ a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative
 have dvd:h∣a:=EuclideanDomain.gcd_dvd_left _ _
 have he:h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
 exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ an
private theorem tightRows60 (hard:f.Hard) (z:K) (hz:z∈S):
  let l:=2097152-f.H.natDegree
  (f.b z).natDegree+l≤min ((1094522+l)/3) ((3361799+l)/9) ∧
  (f.c z).natDegree+2*l≤4194300+min ((1094522+l)/3) ((3361799+l)/9):=by
 obtain ⟨_,_,r,data⟩:=hard
 obtain ⟨bn,D,σ,a,b,c,h,⟨cap,strong,⟨priced,branches⟩,_⟩,_⟩:=data z hz
 have deg:=degABC D
 have len:=D.n_sum_eq_N
 have hl:=congrArg natDegree h
 rw[loc_deg,nativeHighSites_card] at hl
 have db:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at db
 have dn:(denominator (D.gj 2)).natDegree≤(D.gj 2).natDegree:=by
  exact denSlope71 _ D.g2_ne_zero
 rw[c]
 unfold wY at deg
 unfold N at len
 dsimp only
 omega
open B6407NativeLabelAssembly
private theorem splitNative67 {D:KerD45Data} (σ:KerD45Syzygy D):
  loc (nativeHighSites D)=loc (off σ)*loc (highPlaneSites σ):=by
 have hd:Disjoint (off σ) (highPlaneSites σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:nativeHighSites D=off σ∪highPlaneSites σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[nativeHighSites,off,highPlaneSites,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
private theorem odd_pair73 (l b E n:K[X]) (ln:l≠0) (sf:Squarefree l) (en:E≠0)
 (sq:n^2=l*(b*E)):l∣b*denominator E:=by
 obtain ⟨g,gn,flat,eq⟩:=denominator_factor E en
 have d:g*(l*(b*denominator E))=n^2:=by rw[sq];linear_combination l*b*eq
 have dx:=congrArg derivative d
 rw[derivative_mul,flat,zero_mul,zero_add,derivative_square] at dx
 obtain ⟨m,e⟩:=(derivative_eq_zero_iff_sq _).mp ((mul_eq_zero.mp dx).resolve_left gn)
 have v:l∣m:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,e.symm⟩
 obtain ⟨k,eq⟩:=v
 refine ⟨k^2,mul_left_cancel₀ ln ?_⟩
 rw[e,eq]
 ring
private theorem odd_bound73 {D:KerD45Data} {σ:KerD45Syzygy D} (t:Twin σ):
 (D.gj 2).natDegree+(denominator t.E).natDegree≤
 (denominator (D.gj 2)).natDegree+t.E.natDegree:=by
 let i:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map i).roots.toFinset ∪ (t.E.map i).roots.toFinset
 have odd (a:K[X]) (n:a≠0) (sub:(a.map i).roots.toFinset⊆M):
     (∑x∈M,v4 i x a%2)=((denominator a).natDegree:ℤ):=by
  rw[reduced_leading_degree_eq_odd_sum i a n M sub,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have pt (x:AlgebraicClosure K):
   v4 i x (D.gj 2)+v4 i x t.E%2≤v4 i x (D.gj 2)%2+v4 i x t.E:=by
  have:=t.valuation60 i x
  omega
 have h:=Finset.sum_le_sum (s:=M) (fun x _=>pt x)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,odd _ D.g2_ne_zero Finset.subset_union_left,
    odd _ t.en Finset.subset_union_right,vFull i _ M Finset.subset_union_left,
    vFull i _ M Finset.subset_union_right] at h
 omega
private theorem ab_price73 {D:KerD45Data} {σ:KerD45Syzygy D} (h:AbInput47 σ):
  1000000*(cost D:ℤ)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-
  75293*((denominator (D.gj 2)).natDegree:ℤ)<293570000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold CrossObjective6430
 iterate 7 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
 omega
private theorem ab_pair_gap67 (t n m v d e:ℤ)
  (nn:0≤n) (mn:0≤m) (vn:0≤v) (high:3*v≤e)
  (even:t-d+2097166+11*v≤7*t+8*(n+m))
  (raw:e+2097166+8*v≤7*t+8*(n+m)) (dt:d≤t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<293570000000):
  t+2*(n+m)+e<2*d:=by
 linarith
open AlphaTerminalLog6430 BetaKernel.Table
-- If a cube divides the product, the odd part of the second layer
-- supplies the remaining copy. Keep the fourth-power denominator
-- during cancellation, so no coprimality with the locator is needed.
private theorem cubeFourth72 (A U W:K[X]) (z₀:RatK) (P:K[X]) (sf:Squarefree A)
 (sep:Squarefree W) (pn:P≠0) (eq:planeMap P=z₀^4*planeMap (W*U^2))
 (dv:A^3∣P) : A^4∣P*U:=by
 obtain ⟨x,y,yn,ex⟩:=Square.Frame.scaled_fourth47 eq
 have e:P*U^2*y^4=(x*U)^4*W:=by
  rw[show P*U^2*y^4=P*y^4*U^2 by ring,ex];ring
 have div:(A*y)^4∣(x*U)^4*(A*W):=by
  rw[show (x*U)^4*(A*W)=A*(P*U^2*y^4) by rw[e];ring]
  obtain ⟨u,hu⟩:=dv
  exact ⟨u*U^2,by rw[hu];ring⟩
 obtain ⟨g,r,t,gn,cop,eg,et⟩:=split_pair (A:=A*y) (B:=x*U)
   (Or.inl (mul_ne_zero sf.ne_zero yn))
 rw[eg,et,mul_pow,mul_pow,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero 4 gn)] at div
 have rd:r^4∣A*W:=cop.pow_left.pow_right.dvd_of_dvd_mul_left div
 have unit:IsUnit r:=by
  apply sep r
  apply sf.dvd_of_squarefree_of_mul_dvd_mul_right
  rw[show r*r*(r*r)=r^4 by ring]
  exact rd
 have div2:A*y∣x*U:=by rw[eg,et];exact mul_dvd_mul_left _ unit.dvd
 have div4:A^4∣P*U^2:=by
  have h:=(pow_dvd_pow_of_dvd div2 4).trans (dvd_mul_right _ W)
  rw[←e,mul_pow,mul_dvd_mul_iff_right (pow_ne_zero 4 yn)] at h
  exact h
 obtain ⟨d,hd⟩:=dv
 rw[hd,mul_assoc,show A^4=A^3*A by ring,mul_dvd_mul_iff_left (pow_ne_zero 3 sf.ne_zero)] at div4 ⊢
 apply (sf.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact div4.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) (dvd_refl _))
private theorem lowR72 {x:ℕ→ℚ} (r:DegreeRows x):
  524293≤2*x 1+x 14+3*(x 4+x 5):=by
 have a:=r.p8
 have b:=r.p11
 have c:=r.p14
 have d:=r.s
 have e:=r.n3
 have f:=r.n1
 unfold terminalSmall.Predicate8 at a
 unfold terminalSmall.Predicate11 at b
 unfold terminalSmall.Predicate14 at c
 unfold sRow qDegree at d
 unfold terminalSmall.Predicate2 at e
 unfold terminalSmall.Predicate1 at f
 linarith only[a,b,c,d,e,f]
private theorem noTriple72 {D:KerD45Data} {σ:KerD45Syzygy D}
 (inp:GInput47 σ) (b l H:K[X]) (hb:H*b=D.gj 1) (hl:H*l=Ndom)
 (ul:l.natDegree=2097152-H.natDegree)
 (len:H.natDegree+(D.n0+D.n1)=2097152) (bn:b≠0):
 ¬ (denominator (D.gj 2))^3∣D.gj 2*b*l^3:=by
 intro dv
 obtain ⟨v⟩:=grecord47 inp
 let U:=alphaY (C v.A.eta) v.B.num v.B.den
 have un:U≠0:=(alphaY_separable v.B.coprime).ne_zero
 have ws:Squarefree v.A.Y:=(alphaY_separable v.A.layer.coprime).squarefree
 let A:=denominator (D.gj 2)
 have sf:Squarefree A:=by
  have cop:=reduced_coprime (D.gj 2) D.g2_ne_zero
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by change A=_;rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   change A.derivative=_
   rw[show A=x^2*y by rw[e];ring,derivative_mul,derivative_square]
   ring
 have ln:l≠0:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have hn:H≠0:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have pn:=mul_ne_zero (mul_ne_zero D.g2_ne_zero bn) (pow_ne_zero 3 ln)
 have eq:planeMap (D.gj 2*b*l^3)=(v.B.next*planeMap l)^4*planeMap (v.A.Y*U^2):=by
  have a:nativeBetaCoefficient D=v.A.layer.next^2*planeMap v.A.Y:=v.A.layer.factor
  have b':v.A.layer.next=v.B.next^2*planeMap U:=v.B.factor
  rw[b'] at a
  calc
   _=nativeBetaCoefficient D*(planeMap l)^4:=by
    unfold nativeBetaCoefficient
    rw[←hb,←hl,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow]
    field_simp[plane_ne hn,plane_ne ln]
   _=_:=by
    conv_lhs => rw[a]
    rw[map_mul,map_pow];ring
 have big:=cubeFourth72 A U v.A.Y (v.B.next*planeMap l) _ sf ws pn eq dv
 have paid:=natDegree_le_of_dvd big (mul_ne_zero pn un)
 rw[natDegree_pow,natDegree_mul pn un,natDegree_mul (mul_ne_zero D.g2_ne_zero bn) (pow_ne_zero 3 ln),
  natDegree_mul D.g2_ne_zero bn,natDegree_pow] at paid
 have raw:=lowR72 (native_degree_rows v.data v.input)
 simp only [terminalCoordinates] at raw
 have lower:(524293:ℤ)≤2*((D.W_F:ℤ)-5242874)+spatialDegree v.R+3*((D.n0:ℤ)+D.n1):=by
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at raw ⊢
  exact raw
 have vol:=v.volume
 have db:=congrArg natDegree hb
 rw[natDegree_mul hn bn] at db
 have deg:=degABC D
 have lo:=D.hWF_lo
 have bd:=inp.weighted52
 unfold cost wY at deg
 unfold wY at lo
 unfold A U at paid
 clear * - ul len paid vol db deg lo bd lower
 omega
private theorem gapRows60 (hard:f.Hard) (cases60:f.GHard47∨f.AbHard47) (z:K) (hz:z∈S)
 (u:f.Rich):DegreeGap67 (f.a z) (f.b z) u.l (denominator (f.a z)):=by
 have ul:u.l.natDegree=2097152-f.H.natDegree:=by
  have a:=congrArg natDegree u.hl
  have n:u.l≠0:=by intro e;exact ndomN (by rw[←u.hl,e,mul_zero])
  rw[natDegree_mul f.hn n,locator_degree] at a
  omega
 rcases cases60 with h|h
 ·left
  obtain ⟨_,_,r,κ,w⟩:=h
  obtain ⟨D,σ,inp,_,a,b,_,_,ld,_⟩:=w z hz
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have len:=congrArg natDegree r.hl
  have ln:r.l≠0:=by intro e;exact ndomN (by rw[←r.hl,e,mul_zero])
  rw[natDegree_mul f.hn ln,locator_degree,ld] at len
  rw[a]
  exact noTriple72 inp (f.b z) u.l f.H b u.hl ul len bn
 ·obtain ⟨_,_,r,wt,orders,w⟩:=h
  obtain ⟨D,σ,inp,_,_,a,b,_,_,_,_,_,_,hh⟩:=w z hz
  have lo65:=ab_price73 inp
  have dd65:=inp.low65.1
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  obtain ⟨twin,flat,_⟩:=inp
  obtain ⟨cool⟩:=twin.cool flat
  have ho:=hh.trans (splitNative67 σ)
  have lh:u.l=loc (low D):=by
   apply mul_left_cancel₀ f.hn
   rw[u.hl,loc_split σ,ho]
   ring
  have mm:twin.m=f.b z*u.l:=by
   apply mul_left_cancel₀ ndomN
   rw[←twin.mm,←b,←lh,←u.hl]
   ring
  have sq:cool.n^2=u.l*(f.b z*twin.E):=by rw[cool.m2,mm];ring
  have sf:Squarefree u.l:=by rw[lh];exact loc_squarefree47 _
  have ln:u.l≠0:=by rw[lh];exact loc_nonzero _
  have div:=odd_pair73 _ _ _ _ ln sf twin.en sq
  have denE:=(denominator_nonzero_and_relation _ twin.en).1
  have odd:=odd_bound73 twin
  refine Or.inr (Or.inr ⟨denominator twin.E,denE,div,?_⟩)
  have raw:=twin.cap.raw
  have sy:=twin.cap.syz
  rw[loc_deg,low_card] at raw sy
  have pairGap:=ab_pair_gap67 (cost D) D.n0 D.n1 D.n3 _ twin.E.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) twin.cap.high twin.even67 (by omega) (by omega) lo65
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have deg:=degABC D
  have hlen:=congrArg natDegree hh
  rw[loc_deg,nativeHighSites_card] at hlen
  have nsum:=D.n_sum_eq_N
  unfold N at nsum
  unfold wY at deg
  rw[a]
  omega
theorem mass60 (hard:f.Hard) (cases60:f.GHard47∨f.AbHard47) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D.natDegree+4*f.roots52.natDegree≤A.det.natDegree):s.Mass60:=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 let l:=2097152-f.H.natDegree
 have hd:=f.hd
 have hu:=f.hu
 have le:l≤95486:=by unfold l;omega
 -- The root square survives in the local right hand side. Four
 -- copies are now available for both determinant and Cramer bounds.
 let w:=f.roots52.natDegree
 change s.D.natDegree+4*w≤A.det.natDegree at div
 let ca:=(3230790-3*l)/10
 let cb:=min ((3361799+l)/9) ((min 323079 (315050+21*w/100))+w+l)
 have sum:ca+cb≤684200+w:=by
  clear * - le
  have hi:cb≤(3361799+l)/9:=min_le_left _ _
  have low:cb≤(min 323079 (315050+21*w/100))+w+l:=min_le_right _ _
  have low' : cb≤315050+21*w/100+w+l:=by omega
  clear low
  unfold ca
  omega
 have al:294433≤ca:=by clear * - le;unfold ca;omega
 have bl:315050≤cb:=by clear * -;unfold cb;omega
 have cols (i:Fin 4):(f.b (z i)).natDegree+l≤cb ∧ (B i).natDegree+2*l≤4194300+cb:=by
  obtain ⟨m,n⟩:=tightRows60 hard _ (hz i)
  have p:=(f.rootRows52 _ (hz i)).2.2.2
  have t:=f.cf60 _ (hz i)
  unfold cb w l B
  omega
 let colCap (u:Fin 4):ℕ := if u.val < 2 then ca+w-l else cb-l
 have db (i j:Fin 4):(A i j).natDegree≤colCap j:=by
  have mid:(f.b (z i)).natDegree+l≤cb:=(cols i).1
  have up:(f.a (z i)).natDegree + l ≤ ca+w:=by
   have y:=(f.tight70 _ (hz i) (Nat.zero_le _)).1
   unfold ca l w
   omega
  rw[e i]
  have aux (n:ℕ) {p:K[X]} {m:ℕ} (a:p.natDegree≤m):
    (C ((z i)^q)^n*p).natDegree≤m:=by
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   exact a
  fin_cases j <;> norm_num [colCap]
  · change (f.a (z i)).natDegree ≤ _; omega
  · exact aux 4 (by omega)
  · change (f.b (z i)).natDegree ≤ _; omega
  · exact aux 2 (by omega)
 have dd:=det_degree A colCap db
 norm_num[colCap,Fin.sum_univ_four] at dd
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have bound (j:Fin 4):(s.mainV j).natDegree+5*l ≤ if j.val < 2 then 5562700+l else 5562700:=by
  let load:Fin 4→ℕ:=fun u=> if u=j then (if j.val < 2 then 4194300+ca+w-l else 4194300+cb-2*l) else colCap u
  have b (i u:Fin 4):((A.updateCol j B) i u).natDegree≤load u:=by
   by_cases eq:u=j
   ·subst u
    rw[Matrix.updateCol_self]
    have nn:(B i).natDegree+2*l≤4194300+cb:=(cols i).2
    have hcf:(B i).natDegree+l≤4194300+ca+w:=by
     have y:=(f.tight70 _ (hz i) (Nat.zero_le _)).2
     unfold B ca l w
     omega
    have eq:l+f.H.natDegree=2097152:=by unfold l;omega
    simp only[load,if_true]
    split<;>omega
   rw[Matrix.updateCol_ne eq]
   simp only[load,if_neg eq]
   exact db i u
  have md:(A.cramer B j).natDegree+5*l ≤ if j.val < 2 then 5562700+l+4*w else 5562700+4*w:=by
   rw[Matrix.cramer_apply]
   have v:=det_degree _ load b
   fin_cases j<;>simp[load,colCap,Fin.sum_univ_four] at v ⊢<;>omega
  by_cases n:s.mainV j=0
  ·rw[n,natDegree_zero];fin_cases j<;>simp<;>omega
  have d:=natDegree_mul_le (p:=s.D) (q:=A.cramer B j)
  rw[←cramer_value A B s.mainV s.D m j,natDegree_mul an n] at d
  fin_cases j<;>simp at d md ⊢<;>omega
 have aux (p:K[X]) (b:(f.H*p).natDegree+5*l≤5562700):p.natDegree+4*l≤3465548:=by
  by_cases n:p=0
  ·rw[n,natDegree_zero];omega
  rw[natDegree_mul f.hn n] at b
  unfold l at *
  omega
 refine ⟨?_,?_,?_,gapRows60 hard cases60⟩
 ·change s.D.natDegree+4*l≤1368400;omega
 ·intro i
  fin_cases i
  ·exact aux _ (by simpa [Span47.mainV] using bound 2)
  ·exact aux _ (by simpa [Span47.mainV] using bound 3)
 ·intro i
  fin_cases i
  ·change (s.V 0).natDegree+4*l≤5562700;have h:=bound 0;norm_num [Span47.mainV] at h;omega
  ·change (s.V 1).natDegree+4*l≤5562700;have h:=bound 1;norm_num [Span47.mainV] at h;omega
theorem det_bounds {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D*d∣A.det):
  (s.D*d).natDegree≤1456704 ∧
  (∀ i,(d*s.U i).natDegree≤3553852)∧(∀ i,(d*s.V i).natDegree≤5651004) ∧
  (∀ i,(d*s.U i).natDegree+4194304≤3553852+2*f.H.natDegree)∧
  (∀ i,(d*s.V i).natDegree≤3553852+f.H.natDegree):=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have bd (i j:Fin 4):(A i j).natDegree≤364176:=by rw[e i];exact f.row_degree _ (hz i) _
 have col (i j:Fin 4) (low:j=0∨j=1):
   (A i j).natDegree≤f.H.natDegree-1732976:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree≤_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2∨j=3):
   (A.cramer B j).natDegree+4194304≤3553852+3*f.H.natDegree:=by
  let load:Fin 4→ℕ:=fun l=> if l=j then 2461324+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree-1732976 else 364176
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq]
   dsimp only[load]
   rw[if_neg eq]
   split
   ·exact col _ _ (by assumption)
   ·exact bd _ _
  rw[Matrix.cramer_apply]
  have v:=det_degree _ load db
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[load,Fin.sum_univ_four] at v<;>omega
 have u:=cramer_degree f.H.natDegree A B
  (fun i j=> by rw[e i];exact f.row_degree _ (hz i) _)
  (fun i=> f.cf _ (hz i))
 refine ⟨(natDegree_le_of_dvd div an).trans u.1,?_⟩
 obtain ⟨r,re⟩:=div
 have rn:r≠0:=by intro h;rw[re,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.mainV j).natDegree≤3553852+f.H.natDegree:=by
  have g:=cramer_value A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=u.2 j
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·simp[h]
  rw[natDegree_mul rn h] at dg
  omega
 have strict (j:Fin 4) (hj:j=2∨j=3):(d*s.mainV j).natDegree+4194304≤3553852+3*f.H.natDegree:=by
  have g:=cramer_value A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=uc j hj
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·rw[h,natDegree_zero];have:=f.hd;omega
  rw[natDegree_mul rn h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+4194304≤3553852+3*f.H.natDegree):
    (d*p).natDegree+4194304≤3553852+2*f.H.natDegree:=by
  have:=f.hd
  by_cases n:d*p=0
  ·rw[n,natDegree_zero];omega
  rw[mul_left_comm,natDegree_mul f.hn n] at h
  omega
 have hu (i:Fin 2):(d*s.U i).natDegree+4194304≤3553852+2*f.H.natDegree:=by
  fin_cases i
  ·exact low _ (strict 2 (.inl rfl))
  ·exact low _ (strict 3 (.inr rfl))
 have hv (i:Fin 2):(d*s.V i).natDegree≤3553852+f.H.natDegree:=by
  fin_cases i
  ·exact deg 0
  ·exact deg 1
 refine ⟨?_,?_,hu,hv⟩
 ·intro i;have:=f.hu;have:=hu i;omega
 ·intro i;have:=f.hu;have:=hv i;omega
end
section
private theorem split_four47 (x:Fin 4 → K[X]) :
  ∏i,x i=x 0*x 1*(x 2*x 3):=by
 rw[Fin.prod_univ_four];ring
theorem cramer_both (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 → K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) (j:Fin 4) :
  a*b∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[split_four47]
 apply mul_dvd_mul
 ·by_cases h:j=0
  ·have h1:(1:Fin 4)≠j:=by rw[h];decide
   rw[Matrix.updateCol_ne h1]
   exact dvd_mul_of_dvd_right (d1 _) _
  rw[Matrix.updateCol_ne (Ne.symm h)]
  exact dvd_mul_of_dvd_left (d0 _) _
 ·by_cases h:j=2
  ·have h3:(3:Fin 4)≠j:=by rw[h];decide
   rw[Matrix.updateCol_ne h3]
   exact dvd_mul_of_dvd_right (d3 _) _
  rw[Matrix.updateCol_ne (Ne.symm h)]
  exact dvd_mul_of_dvd_left (d2 _) _
theorem det_both (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (_d3:∀ i,b∣M i 3) :
  a^2*b∣M.det:=by
 rw[Matrix.det_apply',pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[split_four47]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (dvd_mul_of_dvd_left (d2 _) _)
theorem local_four73 (z:K) (hz:z∈S):
    s.D*f.roots52^2∣f.row z ⬝ᵥ s.localV:=by
 obtain ⟨J,fit⟩:=f.fit67 z hz
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*f.roots52^2*J):=by
  unfold R r
  rw[s.u_part,s.v_part]
  linear_combination s.D*fit
 have eq:R=s.D*f.c z:=(s.eq_row z hz).1
 rw[eq,CharTwo.add_self_eq_zero] at e
 have ev:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 3 f.hn)
 have a:f.row z ⬝ᵥ s.localV=r:=by
  simp[row,localV,part,dotProduct,Fin.sum_univ_four,r]
  ring
 rw[a]
 exact ⟨J,(eq_neg_of_add_eq_zero_left ev).trans (CharTwo.neg_eq _)⟩
theorem det_both73 (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) :
  a^2*b^2∣M.det:=by
 rw[Matrix.det_apply',pow_two,pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[split_four47]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (mul_dvd_mul (d2 _) (d3 _))
theorem det_extra (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀i,d∣s.u i)
  (M:Matrix (Fin 4) (Fin 4) K[X]) (B P:K[X]) (hb:B=f.roots52^2)
  (rows:∀i,∃z∈S,M i=f.row z∧d∣f.a z∧B∣f.b z∧P∣f.a z)
  (cp:IsCoprime (s.D*d) P):s.D*d*B^2*P^2∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have p0 (i:Fin 4):P∣M i 0:=by rw[(e i).1];exact (e i).2.2.2
 have p1 (i:Fin 4):P∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 obtain ⟨r,re⟩:=det_both73 M P B p0 p1 b2 b3
 by_cases bn:B=0
 ·simp[bn,re]
 let E:=P^2*r
 have me:M.det=B^2*E:=by rw[re];unfold E;ring
 have ex (i:Fin 4):s.D*B∣M i ⬝ᵥ s.localV:=by rw[(e i).1,hb];exact s.local_four73 _ (hz i)
 choose k sol using ex
 have dv (j:Fin 4):s.D*d∣E*s.localV j:=by
  obtain ⟨x,xe⟩:=cramer_both M k d B d0 d1 b2 b3 j
  have eq:=cramer_value M k s.localV (s.D*B) sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 bn)
  linear_combination eq
 have div:s.D*d∣E:=by
  apply s.clear_denom_times pr de du
  ·intro i; fin_cases i
   ·exact (dvd_mul_right _ _).trans (dv 2)
   ·exact (dvd_mul_right _ _).trans (dv 3)
  ·intro i; fin_cases i
   ·exact dv 0
   ·exact dv 1
 have dr:s.D*d∣r:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_left div
 rw[re,show s.D*d*B^2*P^2=P^2*B^2*(s.D*d) by ring]
 exact mul_dvd_mul_left _ dr
theorem normalizeSquare (hard:f.Hard) (gready:f.GHard47) (hq:q=1∨q=2) (hs:1000000000≤ S.card)
  (flat: ∀i,s.T i=0):
  (∃U:Finset K,∃sub:U⊆S,600000000≤ U.card∧(f.restrict sub).Dependent) ∨
  ∃s':f.Span47,∃T:K[X],s'.Mass60∧s'.D=T^2∧(∀i,s'.T i=0)∧
   (∀b:ℕ,(∀z∈S,(f.a z).natDegree≤b∧(f.b z).natDegree≤b)→s'.D.natDegree+2*f.roots52.natDegree≤4*b):=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.flat_factor rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.clean_rows rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).select_rows e
 have full (i:Fin 4): ∃z∈S,A i=f.row z∧d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.det_cover rp de du A full
 have bd:=r.det_bounds A an (fun i=> by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.Span47:=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i=> d*r.U i,fun i=> d*r.V i,
   fun i=> d*r.u i,fun i=> d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i=> by rw[r.ui];ring,fun i=> by rw[r.vi];ring⟩
 have lower (b:ℕ) (lim:∀z∈S,(f.a z).natDegree≤b∧(f.b z).natDegree≤b):
   t.D.natDegree+2*f.roots52.natDegree≤4*b:=by
  have db (i j:Fin 4):(A i j).natDegree≤b:=by
   obtain ⟨z,hz,ze,_⟩:=full i
   rw[ze]
   have aux (n:ℕ) {p:K[X]} (a:p.natDegree≤b):
     (C (z^q)^n*p).natDegree≤b:=by
    apply natDegree_mul_le.trans
    rw[←map_pow,natDegree_C,zero_add]
    exact a
   fin_cases j
   ·exact (lim z hz).1
   ·exact aux 4 (lim z hz).1
   ·exact (lim z hz).2
   ·exact aux 2 (lim z hz).2
  have h:=det_degree A (fun _=>b) db
  simp only[Fin.sum_univ_four] at h
  have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
   obtain ⟨z,hz,e,u⟩:=full i
   exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
  have strong:=r.det_extra rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
  rw[one_pow,mul_one] at strong
  have rn:=ne_zero_of_dvd_ne_zero an strong
  have hi:=natDegree_le_of_dvd strong an
  rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
  change (r.D*d).natDegree+2*f.roots52.natDegree≤4*b
  omega
 have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.det_extra rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
 rw[show 2*(2*f.roots52.natDegree)=4*f.roots52.natDegree by omega] at hi
 have mass:=t.mass60 hard (.inl gready) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 refine ⟨t,d*k,mass,?_,?_,lower⟩
 ·change r.D*d=(d*k)^2
  rw[eq];ring
 intro i
 change (r.D*d*(d*r.u i)).derivative=0
 have h:(r.D*r.u i).derivative=0:=rf i
 rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
    derivative_square,h,zero_mul,mul_zero,zero_add]
end
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
theorem trimmed_cramer47 {U:Finset K} (sub:U⊆S) (nd: ¬(f.restrict sub).Dependent)
  {width k:ℕ} (A:K[X]) (cut: ∀z∈U,∃b0:K[X],f.b z≠0∧f.b z=f.roots52^2*b0∧(f.b z).natDegree≤k ∧
    Trim47 width k A (f.a z) b0 (f.c z)):
  ∃D:K[X],D≠0∧D.natDegree+2*f.roots52.natDegree≤2*k+2*min width (k-A.natDegree) ∧
    (∀ i,s.D∣D*(A*s.V i))∧(∀i,s.D∣D*(f.H*s.U i)):=by
 obtain ⟨M,mn,row0⟩:=(f.restrict sub).select_rows nd
 change ∀i,∃z∈U,M i=f.row z at row0
 choose z hz e using row0
 have cut' (i:Fin 4):=cut _ (hz i)
 choose b0 non fb fbdeg tr using cut'
 unfold Trim47 at tr
 choose u a b c un ae be ce ad bd using tr
 let t (i:Fin 4):=C ((z i)^q)
 let B:Matrix (Fin 4) (Fin 4) K[X]:=Matrix.of fun i=>
  ![a i,t i^4*a i,b i,t i^2*b i]
 let d:Fin 4→K[X]:= ![A,A,f.roots52^2,f.roots52^2]
 have mat:M=diagonal u*B*diagonal d:=by
  ext i j:2
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul,e i]
  fin_cases j<;>simp[row,d,B,t,ae i,fb i,be i]<;>ring
 have bn:B.det≠0:=by
  intro n
  exact mn (by rw[mat,Matrix.det_mul,Matrix.det_mul,n,mul_zero,zero_mul])
 have rn:f.roots52≠0:=ne_zero_of_dvd_ne_zero (f.an _ (sub (hz 0))) (f.rootRows52 _ (sub (hz 0))).1
 have shr (i:Fin 4):(b i).natDegree+2*f.roots52.natDegree≤k:=by
  have h:=fbdeg i
  have nz:=non i
  rw[fb i,be i] at h nz
  have ni:=right_ne_zero_of_mul (right_ne_zero_of_mul nz)
  rw[natDegree_mul (pow_ne_zero _ rn) (mul_ne_zero (un i) ni),
    natDegree_mul (un i) ni,natDegree_pow] at h
  omega
 have dg:B.det.natDegree+4*f.roots52.natDegree≤2*k+2*min width (k-A.natDegree):=by
  let r:=min width (k-A.natDegree)
  let m:=k-2*f.roots52.natDegree
  have bs:=shr 0
  suffices bound:B.det.natDegree≤∑j:Fin 4,(![r,r,m,m] j) by
   simp[Fin.sum_univ_four,r,m] at bound
   omega
  apply det_degree
  intro i j
  have low (m:ℕ) (p:K[X]) (k:ℕ) (pd:p.natDegree≤ k):
    (t i^m*p).natDegree≤ k:=by
   apply natDegree_mul_le.trans
   unfold t
   rw[←map_pow,natDegree_C,zero_add];exact pd
  fin_cases j
  ·exact ad i
  ·exact low 4 _ _ (ad i)
  ·have:=shr i
   exact show (b i).natDegree≤m by unfold m;omega
  ·have:=shr i
   exact low 2 _ m (by unfold m;omega)
 let V:Fin 4→K[X]:= ![A*s.V 0,A*s.V 1,f.roots52^2*(f.H*s.U 0),f.roots52^2*(f.H*s.U 1)]
 have eq (i:Fin 4):B i ⬝ᵥ V=s.D*c i:=by
  have r:=(s.eq_row (z i) (sub (hz i))).1
  rw[ae i,fb i,be i,ce i] at r
  simp only[part] at r
  simp[B,V,t,dotProduct,Fin.sum_univ_four,-map_pow]
  apply mul_left_cancel₀ (un i)
  linear_combination r
 have dv (j:Fin 4):s.D∣B.det*V j:=⟨_,cramer_value B c V s.D eq j⟩
 refine ⟨B.det*f.roots52^2,mul_ne_zero bn (pow_ne_zero _ rn),?_,?_,?_⟩
 ·rw[natDegree_mul bn (pow_ne_zero _ rn),natDegree_pow]
  omega
 ·intro i
  rw[mul_right_comm]
  apply dvd_mul_of_dvd_left
  fin_cases i
  ·exact dv 0
  ·exact dv 1
 ·intro i
  rw[mul_assoc]
  fin_cases i
  ·exact dv 2
  ·exact dv 3
end
section
open AlphaTerminalLog6430
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
theorem final_bound (z:K) (D:K[X]) (du: ∀i,s.D∣D*(f.H*s.U i)):
  g.t^2∣D*j.ys^3*(j.mz z)^4:=by
 have w0:=s.pay60 z D du
 rw[g.dn] at w0
 have w:g.t^2∣D*j.ys*(j.mz z)^4*f.H^2:=by
  refine w0.trans ⟨r.l,?_⟩
  have e:=j.mw z
  linear_combination -D*f.H^2*e
 have u:=l.p.aadv g z
 rw[j.az] at u
 have a:=pow_dvd_pow_of_dvd u 2
 rw[←pow_mul,mul_pow] at a
 have y:=cut60 (e:=j.e) f.hs r.hl w (G:=j.G) a
 change g.t^2∣D*j.ys*(j.mz z)^4*j.ys^2 at y
 convert y using 1
 ring
private theorem final_arith67 (T D M Y₀ B P A G:ℕ) (b:4*T≤2*D+6*M+2*B+8*Y₀) (peak:A-G≤P) (deg:G+B=A):
 4*T≤2*D+6*M+2*P+8*Y₀:=by omega
set_option maxHeartbeats 1550000 in
include j in
private theorem final_degree67 (z:K) (hz:z∈S) (D:K[X]) (dn:D≠0)
 (du:∀i,s.D∣D*(f.H*s.U i)):
 4*g.t.natDegree≤2*D.natDegree+6*(j.mz z).natDegree+2*peak49 f+8*j.ys.natDegree:=by
 have w:=s.wz_eq z
 have loc:=s.vz_dvd z hz
 rw[g.dn] at w loc
 have line (i:Fin 2):s.D∣D*f.H^3*s.u i:=by
  have t:=du i
  rw[s.ui,mul_add,mul_add] at t
  have d:s.D∣D*(f.H*(s.D*(f.recv i)^2)):=
   dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have rest := (dvd_add_right d).mp t
  rw[show D*f.H^3*s.u i=D*(f.H*(f.H^2*s.u i)) by ring]
  exact rest
 have use0:g.t^2∣D*f.H^3*s.uz z:=by
  rw[←g.dn,uz,part,mul_add,mul_left_comm _ (zc47 q z)]
  exact dvd_add (line 0) (dvd_mul_of_dvd_right (line 1) _)
 have u:=l.p.aadv g z
 rw[j.az] at u
 have unit:IsUnit Ndom.derivative:=by
  rw[locator_structure.1,isUnit_C,isUnit_iff_ne_zero]
  exact locator_structure.2.1
 have ln:r.l≠0:=Prepared.ln (r:=r)
 have b:=RootBudget67.degree (F:=K) (T:=g.t) (H:=f.H) (a:=f.a z) (b:=f.b z)
     (D:=D) (u:=s.uz z) (v:=s.vz z) (W:=s.wz z) (M:=j.mz z)
     (y0:=j.ys) (G:=j.G) (l:=r.l) (e:=j.e) (N:=Ndom)
     g.tn f.hn dn (f.an z hz) (j.mz_ne z hz) j.yn j.gn ln
     w loc use0 (j.mw z) r.hl (show j.ys=j.G^4+Ndom*j.e^4 from rfl) u unit
 have peak:(f.a z).natDegree-(denominator (f.a z)).natDegree≤peak49 f:=
  Finset.le_sup (f:=fun k=>(f.a k).natDegree-(denominator (f.a k)).natDegree) hz
 have deg:=Twin.deggcd47 _ (f.an z hz)
 exact final_arith67 _ _ _ _ (Twin.core47 (f.a z)).natDegree _ _ _ b peak deg
include j in
theorem close (td:g.t.natDegree+f.roots52.natDegree≤2*l.cap) (D A:K[X]) (dn:D≠0) (an:A≠0) (dd:D.natDegree+2*f.roots52.natDegree≤2*l.cap+2*min (peak49 f) (l.cap-A.natDegree))
  (ad:A.natDegree≤ l.cap) (dv: ∀ i,s.D∣D*(A*s.V i)) (du: ∀i,s.D∣D*(f.H*s.U i)):
  False:=by
 obtain ⟨z,hz,_,b⟩:=j.volume
 rcases b with b|b
 case inr =>
  have deg:=j.final_degree67 z hz D dn du
  change 8*l.cap+6*peak49 f+6*(j.mz z).natDegree+8*j.ys.natDegree+1≤6*g.t.natDegree+6*f.roots52.natDegree at b
  clear * - dd td b deg
  omega
 have n:=j.mz_ne z hz
 have y3:=pow_ne_zero 3 (show j.ys≠0 from j.yn)
 have d:=natDegree_le_of_dvd (j.final_bound z D du)
  (mul_ne_zero (mul_ne_zero dn y3) (pow_ne_zero 4 n))
 rw[natDegree_mul (mul_ne_zero dn y3) (pow_ne_zero 4 n),
   natDegree_mul dn y3,natDegree_pow,natDegree_pow,natDegree_pow] at d
 change 12*l.cap+4*peak49 f+6*j.ys.natDegree+4194304+8*(j.mz z).natDegree≤4194303+8*g.t.natDegree+8*f.roots52.natDegree at b
 omega
end Square.Frame
end
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthGClose47

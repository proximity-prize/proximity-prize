import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGQuot47
set_option linter.all false
set_option Elab.async false
section
section UnitGroupOfFourthGClose47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem uAjH {a b:K[X]} {x:L₀}
  (eq:rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
  ord x (ucl.lift47 a)=ord x (ucl.lift47 b):=by
 rw[uAF5,uAF5,eq]
theorem uBjM {P Q:K→K[X]} {G:K[X]}
  (hs:10000000000≤ S.card) (gd:G.natDegree≤714480)
  (pn: ∀z∈S,P z≠0) (qn: ∀z∈S,Q z≠0)
  (par:ueG S 344 P) (qar:ueG S 344 Q)
  (pr: ∀z∈S,u3h G (ucl.lift47 (P z)/ucl.lift47 (Q z))):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,P z*Q w=P w*Q z:=by
 by_cases n: ∃z∈S,P z+Q z≠0
 swap
 ·push Not at n
  refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro z hz w hw
  have e (x:K) (h:x∈S):P x=Q x:=add_right_cancel ((n x h).trans (CharTwo.add_self_eq_zero _).symm)
  rw[e z hz,e w hw,mul_comm]
 have sum:ueG S 344 (fun z=>P z+Q z):=par.add qar
 obtain ⟨A,asub,ad,an⟩:=sum.uDKr (T:=S) Finset.Subset.rfl n
 obtain ⟨B,ba,bd,be⟩:=par.uAlf asub (Finset.card_pos.mp (by omega))
 have bs:=ba.trans asub
 obtain ⟨D,db,dd,de⟩:=qar.uAlf bs (Finset.card_pos.mp (by omega))
 have ds:=db.trans bs
 obtain ⟨E,ed,eh,ep⟩:=par.uAWz ds (Finset.card_pos.mp (by omega)) (fun z h=>pn z (ds h)) G
 have es:=ed.trans ds
 obtain ⟨F,fe,fh,fq⟩:=qar.uAWz es (Finset.card_pos.mp (by omega)) (fun z h=>qn z (es h)) G
 have fa:=fe.trans (ed.trans (db.trans ba))
 obtain ⟨U,uf,uh,us⟩:=sum.uAWz (fa.trans asub) (Finset.card_pos.mp (by omega))
  (fun z h=>an z (fa h)) G
 have ua:=uf.trans fa
 have sub:=ua.trans asub
 have ue:=uf.trans fe
 have ud:=ue.trans ed
 have ub:=ud.trans db
 refine ⟨U,sub,by omega,?_⟩
 have plus (z:K) (hz:z∈U):ucl.lift47 (P z)/ucl.lift47 (Q z)+1=ucl.lift47 (P z+Q z)/ucl.lift47 (Q z):=by
  rw[map_add,add_div,div_self (uqI (qn z (sub hz)))]
 have non (z:K) (hz:z∈U):ucl.lift47 (P z)/ucl.lift47 (Q z)+1≠0:=by
  rw[plus z hz]
  exact div_ne_zero (uqI (an z (ua hz))) (uqI (qn z (sub hz)))
 intro z hz w hw
 have pz:=pn z (sub hz)
 have qz:=qn z (sub hz)
 have pw:=pn w (sub hw)
 have qw:=qn w (sub hw)
 apply uA2z
 rw[map_mul,map_mul]
 apply (div_eq_div_iff (uqI qz) (uqI qw)).mp
 apply uCHn (pr z (sub hz)) (pr w (sub hw))
 ·rw[ufz (uqI pz) (uqI qz),
    ufz (uqI pw) (uqI qw),uAUe _ pz,uAUe _ qz,
    uAUe _ pw,uAUe _ qw,be z (ub hz) w (ub hw),de z (ud hz) w (ud hw)]
 ·exact iff_of_false (non z hz) (non w hw)
 ·intro x nx
  change ord x (ucl.lift47 G)≠0 at nx
  have rx:x∈u5Q G:=by
   apply Multiset.mem_toFinset.mpr
   by_contra notin
   apply nx
   rw[uAF5,←count_roots,Multiset.count_eq_zero.mpr notin,Int.natCast_zero]
  rw[plus z hz,plus w hw,ord_div _ (uqI pz) (uqI qz),
    ord_div _ (uqI pw) (uqI qw),ord_div _ (uqI (an z (ua hz))) (uqI qz),
    ord_div _ (uqI (an w (ua hw))) (uqI qw),
    uAjH (ep z (ue hz) w (ue hw) x rx),uAjH (fq z (uf hz) w (uf hw) x rx),
    uAjH (us z hz w hw x rx)]
  exact ⟨rfl,rfl⟩
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
private theorem uBFc {p q:K[X]} {v:RatK}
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
private theorem uD1c {G e p q:K[X]} {v:RatK}
  (gn:G≠0) (en:e≠0) (qn:q≠0) (eq:planeMap p=v^4*planeMap q):
  (G^4+Ndom*e^4)*p+Ndom*e^4*q≠0:=by
 obtain ⟨a,b,bn,f⟩:=uBFc eq
 intro u
 have y:G^4*a^4+Ndom*e^4*(a^4+b^4)=0:=by
  apply mul_right_cancel₀ qn
  rw[zero_mul]
  linear_combination b^4*u-(G^4+Ndom*e^4)*f
 have d:=congrArg derivative y
 simp only[derivative_add,derivative_mul,ufG,zero_mul,mul_zero,
  zero_add,add_zero,derivative_zero] at d
 have dn:Ndom.derivative≠0:=by
  rw[ue4.1];exact C_ne_zero.mpr ue4.2.1
 have h:=(mul_eq_zero.mp d).resolve_left (mul_ne_zero dn (pow_ne_zero _ en))
 rw[h,mul_zero,add_zero] at y
 have a0:=(mul_eq_zero.mp y).resolve_left (pow_ne_zero 4 gn)
 rw[a0,zero_add] at h
 exact pow_ne_zero 4 bn h
def test (w:K):=j.ys*j.num w+Ndom*j.e^4*j.den w
def fixP (w:K):=j.test w*j.ys*Ndom*f.H*g.t^4
theorem test_ne (w:K) (hw:w∈S):j.test w≠0:=by
 obtain ⟨qn,_,v,eq⟩:=j.weight w hw
 exact uD1c j.gn j.en qn eq
theorem fix_ne (w:K) (hw:w∈S):j.fixP w≠0:=by
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (j.test_ne w hw) j.yn)
   ndomN) f.hn) (pow_ne_zero 4 g.tn)
theorem cross (h:f.urN) (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃ U⊆S,9000000000≤ U.card∧∀z∈U,∀w∈U,j.num z*j.den w=j.num w*j.den z:=by
 have ed:=j.ed (Finset.card_pos.mp (by omega))
 have gd:=j.gd
 obtain ⟨pn,qn⟩:=j.param h hq
 exact uBjM hs (G:=j.G) (by omega) j.num_ne j.den_ne pn qn
  (fun z hz=> (j.weight z hz).2.1)
end Square.Frame
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
theorem uAS3 (a b G e:K[X]):
  den47 a b G e=Ndom*(G^4+Ndom*e^4)*(a*b).derivative+Ndom.derivative*G^4*a*b:=by
 unfold den47
 rw[derivative_mul (f:=a*b)]
 ring
private theorem uBFX {a d A:K[X]} (f0:d*A=a)
  (gd:d*A.derivative=a.derivative) (b G e:K[X]):
  den47 a b G e=d*den47 A b G e:=by
 rw[uAS3,uAS3,derivative_mul,derivative_mul]
 rw[←gd,←f0]
 ring
private theorem uDiM (a b G e h t m:K[X]) {d A:K[X]}
  (f0:d*A=a) (gd:d*A.derivative=a.derivative):
  d^2*A∣(G^4+Ndom*e^4)*qnum47 a b G e h t m+Ndom*e^4*qden47 a b G e t:=by
 let y:=G^4+Ndom*e^4
 let r:=den47 a b G e
 have adj:y*(a*b).derivative*Ndom+r=Ndom.derivative*G^4*a*b:=by
  have u:r=Ndom*y*(a*b).derivative+Ndom.derivative*G^4*a*b:=uAS3 a b G e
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
 have rd:r=d*den47 A b G e:=uBFX f0 gd _ _ _
 rw[rd,←f0]
 exact ⟨e^4*(y*d^2*A^3*m0+den47 A b G e*Ndom*t^4*(Ndom.derivative*G^4*b)),by ring⟩
private theorem uDiP (a b G e h t m p q:K[X]) {d A:K[X]}
  (dn:d≠0) (f0:d*A=a) (gd:d*A.derivative=a.derivative)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  A∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*den47 A b G e^2*t^4:=by
 obtain ⟨k,ke⟩:=uDiM a b G e h t m f0 gd
 have factor:qden47 a b G e t=d^2*den47 A b G e^2*t^4:=by
  rw[qden47,uBFX f0 gd,mul_pow]
 refine ⟨k*q,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 2 dn)
 rw[factor] at eq ke
 linear_combination q*ke-(G^4+Ndom*e^4)*eq
theorem uAcs {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0):
  ∃d:F[X],d≠0∧d*denominator a=a∧d*(denominator a).derivative=a.derivative:=by
 let d:=EuclideanDomain.gcd a a.derivative
 have da:d∣a:=EuclideanDomain.gcd_dvd_left _ _
 have dn:=ne_zero_of_dvd_ne_zero an da
 have f0:d*denominator a=a:=EuclideanDomain.mul_div_cancel' dn da
 obtain ⟨an0,rel⟩:=uta a an
 refine ⟨d,dn,f0,?_⟩
 apply mul_left_cancel₀ an0
 calc
  _=(denominator a).derivative*(d*denominator a):=by ring
  _=_:=by rw[f0,rel]
private theorem uDiN (A b G e t u:K[X]) (cp:IsCoprime A A.derivative)
  (tr:A∣u*den47 A b G e^2*t^4):
  A∣u*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 have sq:Squarefree A:=(show A.Separable from cp).squarefree
 let y:=G^4+Ndom*e^4
 have dv:A∣u*t^2*den47 A b G e:=by
  apply (sq.dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[show (u*t^2*den47 A b G e)^2=u*den47 A b G e^2*t^4*u by ring]
  exact dvd_mul_of_dvd_left tr _
 rw[uAS3,derivative_mul] at dv
 apply cp.dvd_of_dvd_mul_right
 change A∣u*y*Ndom*t^2*b*A.derivative
 have tmp:A∣u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b):=
  ⟨u*t^2*(Ndom*y*b.derivative+Ndom.derivative*G^4*b),by ring⟩
 have d0:=dvd_sub dv tmp
 rw[show u*t^2*(Ndom*(G^4+Ndom*e^4)*(A.derivative*b+A*b.derivative)+Ndom.derivative*G^4*A*b)-
     u*t^2*(Ndom*y*(A*b.derivative)+Ndom.derivative*G^4*A*b)=u*y*Ndom*t^2*b*A.derivative
   by unfold y;ring] at d0
 exact d0
theorem uDiO (a b G e h t m p q:K[X]) (an:a≠0)
  (eq:qnum47 a b G e h t m*q=p*qden47 a b G e t):
  denominator a∣((G^4+Ndom*e^4)*p+Ndom*e^4*q)*(G^4+Ndom*e^4)*Ndom*t^2*b:=by
 obtain ⟨d,dn,f0,gd⟩:=uAcs a an
 exact uDiN _ b G e t _ (ueT _ an)
  (uDiP a b G e h t m p q dn f0 gd eq)
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
set_option maxHeartbeats 260000 in
theorem uAuL {p a b j:K[X]} (pn:p≠0) (an:a≠0) (jp:j∣p) (ja:j∣a)
  (same: ∀x∈u5Q p,rootMultiplicity x (a.map ι₀)=rootMultiplicity x (b.map ι₀)):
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
 by_cases hx:x∈u5Q p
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
theorem ueG.select_gcd {u:K→ K[X]} {i:ℕ} {T:Finset K}
  (hu:ueG S i u) (sub:T⊆S) (n: ∀z∈T,u z≠0) (p:K[X]) (pn:p≠0)
  (many:p.natDegree*i< T.card):
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∃A:K[X],A≠0∧A∣p ∧
   ∀z∈U,A∣u z∧∀b:K[X],b∣p→b∣u z→b∣A:=by
 obtain ⟨U,us,cap,e⟩:=hu.uAWz sub (Finset.card_pos.mp (by omega)) n p
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 let A:=gcd p (u w)
 have ap:A∣p:=gcd_dvd_left _ _
 refine ⟨U,us,cap,A,ne_zero_of_dvd_ne_zero pn ap,ap,?_⟩
 intro z hz
 refine ⟨uAuL pn (n w (us hw)) ap (gcd_dvd_right _ _) (e w hw z hz),?_⟩
 intro b bp bz
 exact dvd_gcd bp (uAuL pn (n z (us hz)) bp bz (e z hz w hw))
end udK
end
end ubr
end
section
set_option maxHeartbeats 350000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
private theorem uBPM {a b d p:K[X]} (f0:d∣p*a) (f1:d∣p*b):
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
 obtain ⟨h,_,he,_⟩:=uAcs a an
 have da:d∣a:=⟨h,by rw[mul_comm];exact he.symm⟩
 have dr:d∣p*r:=da.trans (by rw[ar];exact mul_dvd_mul_right ap _)
 have dp:d∣p*u:=uBPM dr (uBPM ab ac)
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
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
open ucl
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
section
private def ulp (a:K[X]) (k:ℕ):=a.natDegree≤ k
namespace ulp
variable {a b:K[X]} {i k:ℕ}
private theorem add (ha:ulp a i) (hb:ulp b k):ulp (a+b) (max i k):=
 (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem mul (ha:ulp a i) (hb:ulp b k):ulp (a*b) (i+k):=
 natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem pow (ha:ulp a i) (d:ℕ):ulp (a^d) (d*i):=by
 unfold ulp
 rw[natDegree_pow];exact Nat.mul_le_mul_left _ ha
private theorem deriv (ha:ulp a i):ulp a.derivative i:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ha)
end ulp
theorem fix_degree (w:K) (hw:w∈S):(j.fixP w).natDegree≤40000000:=by
 have a:ulp (f.a w) 366488:=f.ad w hw
 have b:ulp (f.b w) 366488:=f.bd w hw
 have h:ulp f.H 2097152:=f.hu
 have t:ulp g.t 728352:=g.td
 have M:ulp Ndom 2097152:=udu.le
 have μ:ulp (C (Ndom.coeff 1)) 0:=(natDegree_C _).le
 have y:ulp j.ys 162967:=j.ybound
 have e:ulp j.e 172800:=j.ed ⟨w,hw⟩
 have m:ulp (j.mz w) 172800:=j.mz_deg w
 have G:ulp j.G 714480:=by
  have d:=j.gd
  unfold ulp at *
  omega
 have u:=a.mul (h.mul b)
 have d:=(((e.pow 4).mul u.deriv).mul (M.pow 2)).add ((G.pow 4).mul (u.mul M).deriv)
 have z:=(d.pow 2).mul (t.pow 4)
 have c:=((((μ.pow 2).mul (a.pow 4)).mul (G.pow 8)).mul (h.pow 4)).mul (m.pow 4)
 have p:=(e.pow 4).mul (c.add (((u.deriv.mul d).mul (M.pow 2)).mul (t.pow 4)))
 have test:=(y.mul p).add ((M.mul (e.pow 4)).mul z)
 have f0:=(((test.mul y).mul M).mul h).mul (t.pow 4)
 unfold ulp at f0
 exact f0.trans (by decide)
end
section
theorem test_row (w z:K) (hz:z∈S) (eq:j.num z*j.den w=j.num w*j.den z):
  denominator (f.a z)∣j.fixP w*f.b z∧denominator (f.a z)∣j.fixP w*f.c z:=by
 let d:=denominator (f.a z)
 let t:=j.test w*j.ys*Ndom
 have b:d∣t*g.t^2*(f.H*f.b z):=
  uDiO (f.a z) (f.H*f.b z) j.G j.e f.H g.t (j.mz z) (j.num w) (j.den w) (f.an z hz) eq
 have f0:j.fixP w=t*g.t^2*f.H*g.t^2:=by change t*f.H*g.t^4=_;ring
 obtain ⟨k,_,ka,_⟩:=uAcs (f.a z) (f.an z hz)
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
theorem pick (h:f.urN) (hq:q=1∨q=2) (hs:10000000000≤ S.card) (wide:f.Wider):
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
end udK
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
def Prim:Prop:=
 ∀ c:K[X],c∣s.D→(∀i,c∣s.u i)→(∀i,c∣s.v i)→IsUnit c
private theorem drop_deg {c g:K[X]} (cn:c≠0):g.natDegree≤(c*g).natDegree:=by
 by_cases n:g=0
 ·simp[n]
 rw[natDegree_mul cn n]
 omega
theorem primitive (flat: ∀ i,s.T i=0):
  ∃ r:f.udK,(∀i,r.T i=0)∧r.Prim:=by
 classical
 let pred (n:ℕ):= ∃ t:f.udK,(∀i,t.T i=0)∧t.D.natDegree=n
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
 let r:f.udK:=⟨m,mn,by omega,U,V,u,v,fun i=>
  (drop_deg cn).trans (by rw[←eU];exact t.ud i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.vd i),fun i=>
  (Nat.add_le_add_right (drop_deg cn) _).trans (by rw[←eU];exact t.sharpU i),fun i=>
  (drop_deg cn).trans (by rw[←eV];exact t.sharpV i),fun _=> rfl,fun _=> rfl⟩
 have rf (i:Fin 2):r.T i=0:=by
  have d:=tflat i
  rw[T,md,ue,show c*m*(c*u i)=c^2*(m*u i) by ring,derivative_mul,
    uc9,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero _ cn)
 have bd:Nat.find someP≤ m.natDegree:=Nat.find_min' someP ⟨r,rf,rfl⟩
 rw[md,natDegree_mul cn mn] at te
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree cn,show c.natDegree=0 by omega]
 rfl
theorem uAvE (flat: ∀ i,s.T i=0):
  ∃ d k:K[X],d≠0∧s.D=d*k^2∧∀ i,d∣s.u i:=by
 let g:=EuclideanDomain.gcd s.D s.D.derivative
 have gd:g∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have ge:g∣s.D.derivative:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by intro h;rw[h] at gd;exact s.dn (zero_dvd_iff.mp gd)
 have gf:g.derivative=0:=by
  have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab s.D s.D.derivative)
  simp only[derivative_add,derivative_mul,ukK,zero_mul,zero_add] at eg
  have dg:g∣g.derivative:=by
   change g∣(EuclideanDomain.gcd s.D s.D.derivative).derivative
   rw[eg]
   exact dvd_add (dvd_add (dvd_mul_of_dvd_left ge _) (dvd_mul_of_dvd_left gd _))
    (dvd_mul_of_dvd_left ge _)
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz)
 obtain ⟨k,ke⟩:=(uiP _).mp gf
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
theorem uAwL {D:K[X]} (dn:D≠0) (F:K→K[X]) (S:Finset K)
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
   exact (uoh hq h).pow _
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
 obtain ⟨U,sub,large,good⟩:=uAwL dn s.vz S pair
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
theorem u1r (A:Matrix (Fin 4) (Fin 4) K[X]) (B V:Fin 4→K[X])
  (D:K[X]) (h: ∀ i,A i ⬝ᵥ V=D*B i) (j:Fin 4):
  A.det*V j=D*A.cramer B j:=by
 have v:A *ᵥ V=D • B:=funext h
 have w:=congrArg (fun x=> A.adjugate *ᵥ x) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul,←Matrix.cramer_eq_adjugate_mulVec] at w
 exact congrFun w j
theorem uBdh (pr:s.Prim) {E:K[X]}
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D∣E*s.v i):s.D∣E:=by
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair (A:=s.D) (B:=E) (Or.inl s.dn)
 have reduce {x:K[X]} (h:s.D∣E*x):r∣x:=by
  rw[e,e',mul_assoc,mul_dvd_mul_iff_left gn] at h
  exact cop.dvd_of_dvd_mul_left h
 have ru:=pr r (by rw[e];exact dvd_mul_left _ _)
   (fun i=> reduce (du i)) (fun i=> reduce (dv i))
 rw[e,e']
 exact mul_dvd_mul_left _ ru.dvd
theorem uAal (pr:s.Prim) {E d:K[X]}
  (de:d∣s.D) (sd: ∀i,d∣s.u i)
  (du: ∀i,s.D∣E*s.u i) (dv: ∀i,s.D*d∣E*s.v i):s.D*d∣E:=by
 obtain ⟨t,te⟩:=s.uBdh pr du (fun i=> (dvd_mul_right _ _).trans (dv i))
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
  rw[u1r A B s.localV s.D sol j]
  exact mul_dvd_mul_left _ (cramer_col A B d d0 d1 j)
 apply s.uAal pr de du
 ·intro i;fin_cases i
  ·exact (dvd_mul_right _ _).trans (dv 2)
  ·exact (dvd_mul_right _ _).trans (dv 3)
 ·intro i;fin_cases i
  ·exact dv 0
  ·exact dv 1
private theorem uBk4 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  (denominator a).natDegree≤ a.natDegree:=by
 let h:=EuclideanDomain.gcd a a.derivative
 have dvd:h∣a:=EuclideanDomain.gcd_dvd_left _ _
 have he:h*denominator a=a:=EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero an dvd) dvd
 exact natDegree_le_of_dvd ⟨h,by rw[mul_comm];exact he.symm⟩ an
private theorem uDiu (hard:f.Hard) (z:K) (hz:z∈S):
  let l:=2097152-f.H.natDegree
  (f.b z).natDegree+l≤min 384664 (min ((1101568+l)/3) ((3386742+l)/9)) ∧
  (f.c z).natDegree+2*l≤4194300+min 384664 (min ((1101568+l)/3) ((3386742+l)/9)):=by
 obtain ⟨_,_,r,data⟩:=hard
 obtain ⟨bn,D,σ,a,b,c,h,⟨cap,strong,⟨priced,branches⟩,_⟩,_⟩:=data z hz
 have deg:=degABC D
 have len:=D.n_sum_eq_N
 have hl:=congrArg natDegree h
 rw[loc_deg,uk0] at hl
 have db:=congrArg natDegree b
 rw[natDegree_mul f.hn bn] at db
 have dn:(denominator (D.gj 2)).natDegree≤(D.gj 2).natDegree:=by
  exact uBk4 _ D.ucc
 rw[c]
 unfold wY at deg
 unfold N at len
 dsimp only
 omega
open ucb
private theorem uDdT {D:ubN} (σ:ubh D):
  loc (ugY D)=loc (off σ)*loc (ueL σ):=by
 have hd:Disjoint (off σ) (ueL σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:ugY D=off σ∪ueL σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[ugY,off,ueL,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
private theorem uCcD (l b E n:K[X]) (ln:l≠0) (sf:Squarefree l) (en:E≠0)
 (sq:n^2=l*(b*E)):l∣b*denominator E:=by
 obtain ⟨g,gn,flat,eq⟩:=u6m E en
 have d:g*(l*(b*denominator E))=n^2:=by rw[sq];linear_combination l*b*eq
 have dx:=congrArg derivative d
 rw[derivative_mul,flat,zero_mul,zero_add,uc9] at dx
 obtain ⟨m,e⟩:=(uiP _).mp ((mul_eq_zero.mp dx).resolve_left gn)
 have v:l∣m:=(sf.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,e.symm⟩
 obtain ⟨k,eq⟩:=v
 refine ⟨k^2,mul_left_cancel₀ ln ?_⟩
 rw[e,eq]
 ring
private theorem uCcA {D:ubN} {σ:ubh D} (t:Twin σ):
 (D.gj 2).natDegree+(denominator t.E).natDegree≤
 (denominator (D.gj 2)).natDegree+t.E.natDegree:=by
 let i:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map i).roots.toFinset ∪ (t.E.map i).roots.toFinset
 have odd (a:K[X]) (n:a≠0) (sub:(a.map i).roots.toFinset⊆M):
     (∑x∈M,v4 i x a%2)=((denominator a).natDegree:ℤ):=by
  rw[unq i a n M sub,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have pt (x:AlgebraicClosure K):
   v4 i x (D.gj 2)+v4 i x t.E%2≤v4 i x (D.gj 2)%2+v4 i x t.E:=by
  have:=t.uAX1 i x
  omega
 have h:=Finset.sum_le_sum (s:=M) (fun x _=>pt x)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,odd _ D.ucc Finset.subset_union_left,
    odd _ t.en Finset.subset_union_right,vFull i _ M Finset.subset_union_left,
    vFull i _ M Finset.subset_union_right] at h
 omega
private theorem uBS2 {D:ubN} {σ:ubh D} (h:ui1 σ):
  1000000*(cost D:ℤ)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-
  75293*((denominator (D.gj 2)).natDegree:ℤ)<294159000000:=by
 obtain ⟨_,_,bad,_⟩:=h
 by_contra paid
 apply bad
 unfold ujH
 iterate 7 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
 omega
private theorem uBS1 (t n m v d e:ℤ)
  (nn:0≤n) (mn:0≤m) (vn:0≤v) (high:3*v≤e)
  (even:t-d+2097166+11*v≤7*t+8*(n+m))
  (raw:e+2097166+8*v≤7*t+8*(n+m)) (dt:d≤t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<294159000000):
  t+2*(n+m)+e<2*d ∨ t+3*e<2*d:=by
 by_contra h
 push Not at h
 linarith only[nn,mn,vn,high,even,raw,dt,low,h.1,h.2]
open ucl BetaKernel.Table
-- If a cube divides the product, the odd part of the second layer
-- supplies the remaining copy. Keep the fourth-power denominator
-- during cancellation, so no coprimality with the locator is needed.
private theorem uBjt (A U W:K[X]) (z₀:RatK) (P:K[X]) (sf:Squarefree A)
 (sep:Squarefree W) (pn:P≠0) (eq:planeMap P=z₀^4*planeMap (W*U^2))
 (dv:A^3∣P) : A^4∣P*U:=by
 obtain ⟨x,y,yn,ex⟩:=Square.Frame.uBFc eq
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
 unfold terminalSmall.uhN at a
 unfold terminalSmall.uhP at b
 unfold terminalSmall.uhY at c
 unfold sRow qDegree at d
 unfold terminalSmall.uhZ at e
 unfold terminalSmall.uhV at f
 linarith only[a,b,c,d,e,f]
private theorem uCbV {D:ubN} {σ:ubh D}
 (inp:uqd σ) (b l H:K[X]) (hb:H*b=D.gj 1) (hl:H*l=Ndom)
 (ul:l.natDegree=2097152-H.natDegree)
 (len:H.natDegree+(D.n0+D.n1)=2097152) (bn:b≠0):
 ¬ (denominator (D.gj 2))^3∣D.gj 2*b*l^3:=by
 intro dv
 obtain ⟨v⟩:=uAzd inp
 let U:=alphaY (C v.A.eta) v.B.num v.B.den
 have un:U≠0:=(uic v.B.coprime).ne_zero
 have ws:Squarefree v.A.Y:=(uic v.A.layer.coprime).squarefree
 let A:=denominator (D.gj 2)
 have sf:Squarefree A:=by
  have cop:=ueT (D.gj 2) D.ucc
  intro x h
  obtain ⟨y,e⟩:=h
  apply cop.isUnit_of_dvd'
  ·exact ⟨x*y,by change A=_;rw[e];ring⟩
  ·refine ⟨x*y.derivative,?_⟩
   change A.derivative=_
   rw[show A=x^2*y by rw[e];ring,derivative_mul,uc9]
   ring
 have ln:l≠0:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have hn:H≠0:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have pn:=mul_ne_zero (mul_ne_zero D.ucc bn) (pow_ne_zero 3 ln)
 have eq:planeMap (D.gj 2*b*l^3)=(v.B.next*planeMap l)^4*planeMap (v.A.Y*U^2):=by
  have a:udN D=v.A.layer.next^2*planeMap v.A.Y:=v.A.layer.factor
  have b':v.A.layer.next=v.B.next^2*planeMap U:=v.B.factor
  rw[b'] at a
  calc
   _=udN D*(planeMap l)^4:=by
    unfold udN
    rw[←hb,←hl,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow]
    field_simp[plane_ne hn,plane_ne ln]
   _=_:=by
    conv_lhs => rw[a]
    rw[map_mul,map_pow];ring
 have big:=uBjt A U v.A.Y (v.B.next*planeMap l) _ sf ws pn eq dv
 have paid:=natDegree_le_of_dvd big (mul_ne_zero pn un)
 rw[natDegree_pow,natDegree_mul pn un,natDegree_mul (mul_ne_zero D.ucc bn) (pow_ne_zero 3 ln),
  natDegree_mul D.ucc bn,natDegree_pow] at paid
 have raw:=lowR72 (u7r v.data v.input)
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
 have bd:=inp.uu3
 unfold cost wY at deg
 unfold wY at lo
 unfold A U at paid
 clear * - ul len paid vol db deg lo bd lower
 omega
private theorem uCHx (hard:f.Hard) (cases60:f.urN∨f.utM) (z:K) (hz:z∈S)
 (u:f.Rich):uAC9 (f.a z) (f.b z) u.l (denominator (f.a z)):=by
 have ul:u.l.natDegree=2097152-f.H.natDegree:=by
  have a:=congrArg natDegree u.hl
  have n:u.l≠0:=by intro e;exact ndomN (by rw[←u.hl,e,mul_zero])
  rw[natDegree_mul f.hn n,udu] at a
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
  rw[natDegree_mul f.hn ln,udu,ld] at len
  rw[a]
  exact uCbV inp (f.b z) u.l f.H b u.hl ul len bn
 ·obtain ⟨_,_,r,wt,orders,w⟩:=h
  obtain ⟨D,σ,inp,_,_,a,b,_,_,_,_,_,_,hh⟩:=w z hz
  have lo65:=uBS2 inp
  have dd65:=inp.low65.1
  have bn:=right_ne_zero_of_mul (show f.H*f.b z≠0 by rw[b];exact inp.nonzero)
  obtain ⟨twin,flat,_⟩:=inp
  obtain ⟨cool⟩:=twin.cool flat
  have ho:=hh.trans (uDdT σ)
  have lh:u.l=loc (low D):=by
   apply mul_left_cancel₀ f.hn
   rw[u.hl,loc_split σ,ho]
   ring
  have mm:twin.m=f.b z*u.l:=by
   apply mul_left_cancel₀ ndomN
   rw[←twin.mm,←b,←lh,←u.hl]
   ring
  have sq:cool.n^2=u.l*(f.b z*twin.E):=by rw[cool.m2,mm];ring
  have sf:Squarefree u.l:=by rw[lh];exact uAGD _
  have ln:u.l≠0:=by rw[lh];exact udS _
  have div:=uCcD _ _ _ _ ln sf twin.en sq
  have denE:=(uta _ twin.en).1
  have odd:=uCcA twin
  refine Or.inr (Or.inr ⟨denominator twin.E,denE,div,?_⟩)
  have raw:=twin.cap.raw
  have sy:=twin.cap.syz
  rw[loc_deg,low_card] at raw sy
  have pairGap:=uBS1 (cost D) D.n0 D.n1 D.n3 _ twin.E.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) twin.cap.high twin.even67 (by omega) (by omega) lo65
  have db:=congrArg natDegree b
  rw[natDegree_mul f.hn bn] at db
  have deg:=degABC D
  have hlen:=congrArg natDegree hh
  rw[loc_deg,uk0] at hlen
  have nsum:=D.n_sum_eq_N
  unfold N at nsum
  unfold wY at deg
  have ldeg:u.l.natDegree=D.n0+D.n1:=by rw[lh,loc_deg,low_card]
  have eodd:=(Twin.unP _ twin.en)
  rw[a]
  clear * - pairGap db deg hlen nsum odd eodd ldeg
  rcases pairGap with pg|pg
  ·left;omega
  ·right;omega
theorem mass60 (hard:f.Hard) (cases60:f.urN∨f.utM) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D.natDegree+4*f.roots52.natDegree≤A.det.natDegree):s.Mass60:=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 let l:=2097152-f.H.natDegree
 have hd:=f.hd
 have hu:=f.hu
 have le:l≤98659:=by unfold l;omega
 -- The root square survives in the local right hand side. Four
 -- copies are now available for both determinant and Cramer bounds.
 let w:=f.roots52.natDegree
 change s.D.natDegree+4*w≤A.det.natDegree at div
 let ca:=min ((3239197-3*l)/10) ((315615000-278*l+210*w)/1000)
 let cb:=min 384664 (ca+w+l)
 have sum:ca+cb≤673692+w:=by
  clear * - le
  have h1:ca≤(3239197-3*l)/10:=min_le_left _ _
  have h2:ca≤(315615000-278*l+210*w)/1000:=min_le_right _ _
  have hi:cb≤384664:=min_le_left _ _
  have low:cb≤ca+w+l:=min_le_right _ _
  omega
 have al:288187≤ca:=by clear * - le;unfold ca;omega
 have bl:288187≤cb:=by clear * - al;unfold cb;omega
 have cols (i:Fin 4):(f.b (z i)).natDegree+l≤cb ∧ (B i).natDegree+2*l≤4194300+cb:=by
  obtain ⟨m,n⟩:=uDiu hard _ (hz i)
  have t:=f.tight70 _ (hz i) (Nat.zero_le _)
  unfold cb ca w l B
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
 have bound (j:Fin 4):(s.mainV j).natDegree+5*l ≤ if j.val < 2 then 5541684+l else 5541684:=by
  let load:Fin 4→ℕ:=fun u=> if u=j then (if j.val < 2 then 4194300+ca+w-l else 4194300+cb-2*l) else colCap u
  have b (i u:Fin 4):((A.updateCol j B) i u).natDegree≤load u:=by
   by_cases eq:u=j
   ·subst u
    rw[Matrix.updateCol_self]
    have nn:(B i).natDegree+2*l≤4194300+cb:=(cols i).2
    have hcf:(B i).natDegree+l≤4194300+ca+w:=by
     have y:=(f.tight70 _ (hz i) (Nat.zero_le _)).2.1
     unfold B ca l w
     omega
    have eq:l+f.H.natDegree=2097152:=by unfold l;omega
    simp only[load,if_true]
    split<;>omega
   rw[Matrix.updateCol_ne eq]
   simp only[load,if_neg eq]
   exact db i u
  have md:(A.cramer B j).natDegree+5*l ≤ if j.val < 2 then 5541684+l+4*w else 5541684+4*w:=by
   rw[Matrix.cramer_apply]
   have v:=det_degree _ load b
   fin_cases j<;>simp[load,colCap,Fin.sum_univ_four] at v ⊢<;>omega
  by_cases n:s.mainV j=0
  ·rw[n,natDegree_zero];fin_cases j<;>simp<;>omega
  have d:=natDegree_mul_le (p:=s.D) (q:=A.cramer B j)
  rw[←u1r A B s.mainV s.D m j,natDegree_mul an n] at d
  fin_cases j<;>simp at d md ⊢<;>omega
 have aux (p:K[X]) (b:(f.H*p).natDegree+5*l≤5541684):p.natDegree+4*l≤3444532:=by
  by_cases n:p=0
  ·rw[n,natDegree_zero];omega
  rw[natDegree_mul f.hn n] at b
  unfold l at *
  omega
 refine ⟨?_,?_,?_,uCHx hard cases60⟩
 ·change s.D.natDegree+4*l≤1347384;omega
 ·intro i
  fin_cases i
  ·exact aux _ (by simpa [udK.mainV] using bound 2)
  ·exact aux _ (by simpa [udK.mainV] using bound 3)
 ·intro i
  fin_cases i
  ·change (s.V 0).natDegree+4*l≤5541684;have h:=bound 0;norm_num [udK.mainV] at h;omega
  ·change (s.V 1).natDegree+4*l≤5541684;have h:=bound 1;norm_num [udK.mainV] at h;omega
theorem det_bounds {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows: ∀i,∃z∈S,A i=f.row z) (div:s.D*d∣A.det):
  (s.D*d).natDegree≤1465952 ∧
  (∀ i,(d*s.U i).natDegree≤3563100)∧(∀ i,(d*s.V i).natDegree≤5660252) ∧
  (∀ i,(d*s.U i).natDegree+4194304≤3563100+2*f.H.natDegree)∧
  (∀ i,(d*s.V i).natDegree≤3563100+f.H.natDegree):=by
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have bd (i j:Fin 4):(A i j).natDegree≤366488:=by rw[e i];exact f.row_degree _ (hz i) _
 have col (i j:Fin 4) (low:j=0∨j=1):
   (A i j).natDegree≤f.H.natDegree-1730664:=by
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
   (A.cramer B j).natDegree+4194304≤3563100+3*f.H.natDegree:=by
  let load:Fin 4→ℕ:=fun l=> if l=j then 2463636+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree-1730664 else 366488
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
 have u:=uAsg f.H.natDegree A B
  (fun i j=> by rw[e i];exact f.row_degree _ (hz i) _)
  (fun i=> f.cf _ (hz i))
 refine ⟨(natDegree_le_of_dvd div an).trans u.1,?_⟩
 obtain ⟨r,re⟩:=div
 have rn:r≠0:=by intro h;rw[re,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.mainV j).natDegree≤3563100+f.H.natDegree:=by
  have g:=u1r A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=u.2 j
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·simp[h]
  rw[natDegree_mul rn h] at dg
  omega
 have strict (j:Fin 4) (hj:j=2∨j=3):(d*s.mainV j).natDegree+4194304≤3563100+3*f.H.natDegree:=by
  have g:=u1r A B s.mainV s.D m j
  rw[re,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=uc j hj
  rw[←g,show d*r*s.mainV j=r*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·rw[h,natDegree_zero];have:=f.hd;omega
  rw[natDegree_mul rn h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+4194304≤3563100+3*f.H.natDegree):
    (d*p).natDegree+4194304≤3563100+2*f.H.natDegree:=by
  have:=f.hd
  by_cases n:d*p=0
  ·rw[n,natDegree_zero];omega
  rw[mul_left_comm,natDegree_mul f.hn n] at h
  omega
 have hu (i:Fin 2):(d*s.U i).natDegree+4194304≤3563100+2*f.H.natDegree:=by
  fin_cases i
  ·exact low _ (strict 2 (.inl rfl))
  ·exact low _ (strict 3 (.inr rfl))
 have hv (i:Fin 2):(d*s.V i).natDegree≤3563100+f.H.natDegree:=by
  fin_cases i
  ·exact deg 0
  ·exact deg 1
 refine ⟨?_,?_,hu,hv⟩
 ·intro i;have:=f.hu;have:=hu i;omega
 ·intro i;have:=f.hu;have:=hv i;omega
end
section
private theorem uAmS (x:Fin 4 → K[X]) :
  ∏i,x i=x 0*x 1*(x 2*x 3):=by
 rw[Fin.prod_univ_four];ring
theorem uBi7 (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 → K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) (j:Fin 4) :
  a*b∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[uAmS]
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
 rw[uAmS]
 exact mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (dvd_mul_of_dvd_left (d2 _) _)
theorem uCTe (z:K) (hz:z∈S):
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
theorem uBlT (M:Matrix (Fin 4) (Fin 4) K[X])
  (a b:K[X]) (d0:∀ i,a∣M i 0) (d1:∀ i,a∣M i 1)
  (d2:∀ i,b∣M i 2) (d3:∀ i,b∣M i 3) :
  a^2*b^2∣M.det:=by
 rw[Matrix.det_apply',pow_two,pow_two]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[uAmS]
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
 obtain ⟨r,re⟩:=uBlT M P B p0 p1 b2 b3
 by_cases bn:B=0
 ·simp[bn,re]
 let E:=P^2*r
 have me:M.det=B^2*E:=by rw[re];unfold E;ring
 have ex (i:Fin 4):s.D*B∣M i ⬝ᵥ s.localV:=by rw[(e i).1,hb];exact s.uCTe _ (hz i)
 choose k sol using ex
 have dv (j:Fin 4):s.D*d∣E*s.localV j:=by
  obtain ⟨x,xe⟩:=uBi7 M k d B d0 d1 b2 b3 j
  have eq:=u1r M k s.localV (s.D*B) sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 bn)
  linear_combination eq
 have div:s.D*d∣E:=by
  apply s.uAal pr de du
  ·intro i; fin_cases i
   ·exact (dvd_mul_right _ _).trans (dv 2)
   ·exact (dvd_mul_right _ _).trans (dv 3)
  ·intro i; fin_cases i
   ·exact dv 0
   ·exact dv 1
 have dr:s.D*d∣r:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_left div
 rw[re,show s.D*d*B^2*P^2=P^2*B^2*(s.D*d) by ring]
 exact mul_dvd_mul_left _ dr
theorem normalizeSquare (hard:f.Hard) (gready:f.urN) (hq:q=1∨q=2) (hs:1000000000≤ S.card)
  (flat: ∀i,s.T i=0):
  (∃U:Finset K,∃sub:U⊆S,600000000≤ U.card∧(f.restrict sub).Dependent) ∨
  ∃s':f.udK,∃T:K[X],s'.Mass60∧s'.D=T^2∧(∀i,s'.T i=0)∧
   (∀b:ℕ,(∀z∈S,(f.a z).natDegree≤b∧(f.b z).natDegree≤b)→s'.D.natDegree+2*f.roots52.natDegree≤4*b):=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.uAvE rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.clean_rows rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).uABw e
 have full (i:Fin 4): ∃z∈S,A i=f.row z∧d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.det_cover rp de du A full
 have bd:=r.det_bounds A an (fun i=> by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.udK:=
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
    uc9,h,zero_mul,mul_zero,zero_add]
end
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
theorem uDyr {U:Finset K} (sub:U⊆S) (nd: ¬(f.restrict sub).Dependent)
  {width k:ℕ} (A:K[X]) (cut: ∀z∈U,∃b0:K[X],f.b z≠0∧f.b z=f.roots52^2*b0∧(f.b z).natDegree≤k ∧
    Trim47 width k A (f.a z) b0 (f.c z)):
  ∃D:K[X],D≠0∧D.natDegree+2*f.roots52.natDegree≤2*k+2*min width (k-A.natDegree) ∧
    (∀ i,s.D∣D*(A*s.V i))∧(∀i,s.D∣D*(f.H*s.U i)):=by
 obtain ⟨M,mn,row0⟩:=(f.restrict sub).uABw nd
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
 have dv (j:Fin 4):s.D∣B.det*V j:=⟨_,u1r B c V s.D eq j⟩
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
open ucl
namespace Square.Frame
local notation "L₀" => AlgebraicClosure K
local notation "EL" => FractionRing L₀[X]
variable {s} {g:s.Square} {r:f.Rich} {l:g.Prepared r} (j:Frame l)
theorem uCDH (z:K) (D:K[X]) (du: ∀i,s.D∣D*(f.H*s.U i)):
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
private theorem uCDG (T D M Y₀ B P A G:ℕ) (b:4*T≤2*D+6*M+2*B+8*Y₀) (peak:A-G≤P) (deg:G+B=A):
 4*T≤2*D+6*M+2*P+8*Y₀:=by omega
set_option maxHeartbeats 1550000 in
include j in
private theorem uCDI (z:K) (hz:z∈S) (D:K[X]) (dn:D≠0)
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
  rw[ue4.1,isUnit_C,isUnit_iff_ne_zero]
  exact ue4.2.1
 have ln:r.l≠0:=Prepared.ln (r:=r)
 have b:=uAok.degree (F:=K) (T:=g.t) (H:=f.H) (a:=f.a z) (b:=f.b z)
     (D:=D) (u:=s.uz z) (v:=s.vz z) (W:=s.wz z) (M:=j.mz z)
     (y0:=j.ys) (G:=j.G) (l:=r.l) (e:=j.e) (N:=Ndom)
     g.tn f.hn dn (f.an z hz) (j.mz_ne z hz) j.yn j.gn ln
     w loc use0 (j.mw z) r.hl (show j.ys=j.G^4+Ndom*j.e^4 from rfl) u unit
 have peak:(f.a z).natDegree-(denominator (f.a z)).natDegree≤peak49 f:=
  Finset.le_sup (f:=fun k=>(f.a k).natDegree-(denominator (f.a k)).natDegree) hz
 have deg:=Twin.unP _ (f.an z hz)
 exact uCDG _ _ _ _ (Twin.core47 (f.a z)).natDegree _ _ _ b peak deg
include j in
theorem close (td:g.t.natDegree+f.roots52.natDegree≤2*l.cap) (D A:K[X]) (dn:D≠0) (an:A≠0) (dd:D.natDegree+2*f.roots52.natDegree≤2*l.cap+2*min (peak49 f) (l.cap-A.natDegree))
  (ad:A.natDegree≤ l.cap) (dv: ∀ i,s.D∣D*(A*s.V i)) (du: ∀i,s.D∣D*(f.H*s.U i)):
  False:=by
 obtain ⟨z,hz,_,b⟩:=j.volume
 rcases b with b|b
 case inr =>
  have deg:=j.uCDI z hz D dn du
  change 8*l.cap+6*peak49 f+6*(j.mz z).natDegree+8*j.ys.natDegree+1≤6*g.t.natDegree+6*f.roots52.natDegree at b
  clear * - dd td b deg
  omega
 have n:=j.mz_ne z hz
 have y3:=pow_ne_zero 3 (show j.ys≠0 from j.yn)
 have d:=natDegree_le_of_dvd (j.uCDH z D du)
  (mul_ne_zero (mul_ne_zero dn y3) (pow_ne_zero 4 n))
 rw[natDegree_mul (mul_ne_zero dn y3) (pow_ne_zero 4 n),
   natDegree_mul dn y3,natDegree_pow,natDegree_pow,natDegree_pow] at d
 change 12*l.cap+4*peak49 f+6*j.ys.natDegree+4194304+8*(j.mz z).natDegree≤4194303+8*g.t.natDegree+8*f.roots52.natDegree at b
 omega
end Square.Frame
end
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthGClose47
end
section
section UnitGroupOfFourthAbFibre47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
theorem bothFlat (hard:f.Hard) (wider:f.Wider) (gready:f.urN)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card) (flat: ∀i,s.T i=0):
  ∃U:Finset K,∃sub:U⊆S,500000000≤ U.card∧(f.restrict sub).Dependent:=by
 rcases s.normalizeSquare hard gready hq (by omega) flat with ⟨U,sub,large,dep⟩|⟨t,P,mass,n,k,lower⟩
 ·exact ⟨U,sub,by omega,dep⟩
 obtain ⟨g⟩:=t.uux mass P n k
 obtain ⟨r,⟨l⟩⟩:=g.prepared hard.1 gready hq (by omega)
 obtain ⟨j⟩:=Square.frame l (Finset.card_pos.mp (by omega))
 obtain ⟨U,us,cap,A,an,ad,cut⟩:=j.pick gready hq hs wider
 refine ⟨U,us,cap,?_⟩
 by_contra nd
 obtain ⟨D,dn,dd,dv,du⟩:=t.uDyr us nd A cut
 have sh:=lower l.cap l.limits
 rw[g.dn,natDegree_pow] at sh
 exact j.close (by omega) D A dn an dd ad dv du
end udK
end
end ubr
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem uCHi (hard:f.Hard) (wider:f.Wider) (gready:f.urN)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent:=by
 apply f.uBN5 hard gready.1 gready.2.1 hq hs
 intro s flat
 obtain ⟨U,sub,sz,dep⟩:=s.bothFlat hard wider gready hq hs flat
 exact ⟨U,sub,by omega,dep⟩
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
section
theorem op_L47 (a κ J:K[X]):
  op a κ J=a*L κ (a*J)+a.derivative^2*J:=by
 rw[u4F]
 unfold L op
 ring
theorem uAVz (a κ J E:K[X]):
  op (a*E) κ (E*J)=E^3*op a κ J:=by
 have sq:L κ (E^2)=E.derivative^2:=by rw[L,ulk,uc9,mul_zero,add_zero]
 rw[op_L47,op_L47,show a*E*(E*J)=E^2*(a*J) by ring,u4F,
  sq,uc9,zero_mul,add_zero,derivative_mul,add_pow_char _ _ 2]
 linear_combination a^2*E*J*E.derivative^2*CharTwo.two_eq_zero (R:=K[X])
theorem uCcl (a κ J:K[X]) (flat:L κ a=0):
  op a κ (J^2)=(a*J).derivative^2:=by
 have sq:L κ (J^2)=J.derivative^2:=by rw[L,ulk,uc9,mul_zero,add_zero]
 rw[op_L47,u4F,flat,sq,uc9,zero_mul,mul_zero,derivative_mul,add_pow_char _ _ 2]
 ring
theorem op_H47 (a κ b E l m:K[X]) (en:E≠0) (ln:l≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E):
  E*l^2*op a κ (l*b^3)=b^2*(a*l*m).derivative^2:=by
 have rel:E*(l*b^3)=(m*b)^2:=by rw[mul_pow,mm];ring
 have id:l^2*((a*E)*(m*b))=m^2*(a*l*m):=by
  linear_combination-(a*l*m)*mm
 have d:=congrArg derivative id
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_mul (f:=m^2),
  uc9,zero_mul,zero_add] at d
 have o:=uAVz a κ (l*b^3) E
 rw[rel,uCcl _ _ _ flat] at o
 have op:=congrArg (fun x:K[X]=> x^2) d
 rw[mul_pow,mul_pow,mm,o] at op
 apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero en ln))
 linear_combination op
theorem uCcg (a κ b E l m H G t δ n R:K[X])
  (en:E≠0) (ln:l≠0) (bn:b≠0) (tn:t≠0)
  (flat:L κ (a*E)=0) (mm:m^2=b*l*E)
  (opq:(b*t)^4*(G^4*E)=(H*b*t*(R*t+δ*n))^2*op a κ (l*b^3)):
  H*(R*t+δ*n)*(a*l*m).derivative=t*E*l*G^2:=by
 have d:=op_H47 _ _ _ _ _ _ en ln flat mm
 apply Twin.uAXW
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 bn) (pow_ne_zero 2 tn))
 linear_combination -E*l^2*opq-(H*b*t*(R*t+δ*n))^2*d
end
section
theorem uAdt (A β Fp d M γ m h t:K[X]):
  (A^2*Fp^2+M*β^2*d^2+γ*m*h*t)^2+M*(A*d+β*Fp)^4=
  (A^4+M*β^4)*(Fp^4+M*d^4)+γ^2*m^2*h^2*t^2:=by
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 ring
theorem uB7g (x y M t J:K[X]) (md:IsUnit M.derivative)
  (eq:x^2+M*y^4=t^4*J):t∣y∧t^2∣x:=by
 have d0:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero,derivative_mul (f:=t^4),ufG,zero_mul,zero_add] at d0
 have dl:t^4∣y^4:=md.dvd_mul_left.mp ⟨_,d0⟩
 have dL:t^4∣x^2:=by
  refine ⟨J-M*(Classical.choose dl),?_⟩
  linear_combination eq-M*Classical.choose_spec dl
 rw[show t^4=(t^2)^2 by ring] at dL
 exact ⟨(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp dl,
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp dL⟩
theorem uCTa (a b E l m A β γ M t v h Fp d:K[X])
  (md:IsUnit M.derivative)
  (ae:γ^2*a*E=A^4+M*β^4) (be:m^2=b*l*E)
  (jet:t^2*(l*v)=Fp^4+M*d^4)
  (row:t^2∣a*v+b*h^2):
  t^2∣d^4∧t∣A*d+β*Fp∧t^2∣A^2*Fp^2+M*β^2*d^2+γ*m*h*t:=by
 obtain ⟨P,ep⟩:=row
 have dj:=congrArg derivative jet
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=M),ufG,mul_zero,add_zero] at dj
 have dd:t^2∣d^4:=md.dvd_mul_left.mp ⟨_,dj.symm⟩
 refine ⟨dd,uB7g (A^2*Fp^2+M*β^2*d^2+γ*m*h*t) (A*d+β*Fp) M t (γ^2*E*l*P) md ?_⟩
 rw[uAdt,←ae,←jet,be]
 linear_combination γ^2*E*l*t^2*ep
namespace Parts
variable (p:Parts (s:=s) r)
def FF (z:K):=part p.A (C (z^q))
def BB (z:K):=part p.B (C (z^q))
def dd (z:K):=g.hz z+p.BB z
theorem zw (z:K):
  r.l*s.wz z=p.FF z^4+Ndom*p.BB z^4:=by
 unfold FF BB wz part zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2]
 linear_combination p.eq 0+C (z^q)^4*p.eq 1
theorem jet (z:K):
  g.t^2*(r.l*s.vz z)=p.FF z^4+Ndom*(p.dd g z)^4:=by
 have e:=p.zw z
 rw[g.wz_formula] at e
 unfold dd
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,←r.hl] at *
 linear_combination e-r.l*f.H*(g.hz z)^4*CharTwo.two_eq_zero (R:=K[X])
end Parts
end
section
open ucb
section
theorem uDda (σ:ubh D):
  loc (ugY D)=loc (off σ)*loc (ueL σ):=by
 have hd:Disjoint (off σ) (ueL σ):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h g
  exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp g).1
 have e:ugY D=off σ∪ueL σ:=by
  ext x;by_cases g:x∈planeIndices σ<;>simp[ugY,off,ueL,g]
 rw[e,loc,Finset.prod_union hd]
 rfl
structure AbRow (g:s.Square) (p:Parts (s:=s) r) (z:K) where
 hz:z∈S
 wide:f.Wide
 D:ubN
 σ:ubh D
 w:Twin σ
 c:Twin.Cool w
 unpaid: ¬ uwT D
 nop63: ¬ ujH D
 tail63:uAZU D
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 q0:f.c z=D.gj 0
 lh:r.l=loc (low D)
 hh:f.H=loc (off σ)*loc (ueL σ)
 mh1:r.M1 z=Mi D 1
theorem uBSx (wide:f.Wide) (h:f.utM):
  ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀ t:Parts (s:=s) r,∀z∈S,∃ y:AbRow g t z,cost y.D+r.l.natDegree=wt∧y.D.k=orders:=by
 obtain ⟨_,_,u,wt,orders,h⟩:=h
 refine ⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z hz
 obtain ⟨D,σ,⟨w,flat,nop,_,_,_,tail⟩,eqwt,ok,a,b,c,h1,_,_,_,_,hh⟩:=h z hz
 obtain ⟨e⟩:=w.cool flat
 have hq: ¬uwT D:=by
  intro o;apply nop;unfold ujH
  iterate 10 right
  right;left
  unfold uwT at o;omega
 have ho:=hh.trans (uDda σ)
 have lh:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,loc_split σ,ho]
  ring
 refine ⟨⟨hz,wide,D,σ,w,e,hq,nop,tail,a,b,c,lh,ho,h1⟩,?_,ok⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
def A:=y.c.α
def β:=y.c.β
def m:=C y.w.γ*y.c.n
def E:=y.w.E
def Q:=y.w.q
def Δ:=y.w.Δ
def J:=loc (off y.σ)^2*(f.a z*r.l*y.c.n).derivative
theorem an:y.A≠0:=y.c.an
theorem bn:y.β≠0:=y.c.bn
theorem mn:y.m≠0:=mul_ne_zero y.w.γn y.c.nn
theorem en:y.E≠0:=y.w.en
theorem qn:y.Q≠0:=y.w.qn
theorem dn:y.Δ≠0:=y.w.dn
theorem dn':delta y.σ≠0:=uiH _
theorem low:r.l≠0:=by intro n;exact ndomN (by rw[←r.hl,n,mul_zero])
include y in
theorem b_ne:f.b z≠0:=by
 intro h;apply y.w.m0
 apply mul_left_cancel₀ ndomN
 rw[←y.w.mm,←y.b,h,mul_zero,zero_mul,mul_zero]
theorem mm:y.c.n^2=f.b z*r.l*y.E:=by
 rw[y.c.m2,E]
 congr 1
 apply mul_left_cancel₀ ndomN
 rw[←y.w.mm,←y.b,←y.lh,←r.hl]
 ring
theorem aeq:Ndom.derivative*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
 rw[A,β,y.c.a4,E,y.a,y.w.md,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem beq:y.m^2=Ndom.derivative*(f.b z*r.l*y.E):=by
 rw[m,mul_pow,←map_pow,y.w.mg,←y.w.md,y.mm]
theorem qeq:y.Q^2=(f.a z*(f.H*f.b z)).derivative:=by rw[y.a,y.b];exact y.w.q2
theorem qmu:y.Q*r.l*y.E=y.c.n*y.A^2:=by rw[y.lh];exact y.c.qh
theorem qd:y.Δ∣y.Q:=⟨_,y.w.qd⟩
theorem dd2:y.Δ^2=delta y.σ:=y.w.dd
theorem first:g.t∣y.A*(p.dd g z)+y.β*p.FF z ∧
  g.t^2∣y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+y.m*g.hz z*g.t:=by
 have md:IsUnit Ndom.derivative:=by
  rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[←map_pow,y.w.mg,←y.w.md,y.aeq]
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 exact (uCTa _ _ _ _ _ _ _ _ _ _ _ _ _ _ md ae y.mm (p.jet g z) e).2
end AbRow
end
section
theorem uCEN (M a β α κ:K[X]) (μ:K) (mn:μ≠0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (e:C μ*a=α^4+M*β^4):
  L κ a=0:=by
 apply mul_left_cancel₀ (C_ne_zero.mpr mn)
 rw[mul_zero]
 have z:=congrArg (L κ) e
 unfold L at *
 simp only[map_add,unR,uku,derivative_mul,ufG,
  derivative_C,show hasseDeriv 2 (C μ)=0 by simp[hasseDeriv_C],mh,zero_mul,mul_zero,zero_add,add_zero] at z
 linear_combination z+κ*M.derivative*β^4*CharTwo.two_eq_zero (R:=K[X])
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem phase:
  y.J*(y.σ.R*g.t+delta y.σ*g.nz z)=g.t*y.E*Ndom:=by
 have d:Ndom.derivative≠0:=by rw[y.w.md];exact C_ne_zero.mpr y.w.mn
 have k:g.κ=y.w.κ:=mul_right_cancel₀ d (g.mh.symm.trans y.w.mh)
 have f0:L g.κ (f.a z*y.E)=0:=by
  apply uCEN Ndom _ y.β y.A _ y.w.μ y.w.mn g.mh
  rw[←mul_assoc,←y.w.md,y.aeq]
 have eq:=g.op_eq r y.wide z y.hz y.b_ne y.σ y.a y.b y.q0 y.mh1
 rw[k,y.w.oe,←k,twist] at eq
 have d:=uCcg (f.a z) g.κ _ y.E _ _ _ _ _ _ _ _ y.en
  (low (r:=r)) y.b_ne g.tn f0 y.mm eq
 apply mul_left_cancel₀ f.hn
 rw[J,←r.hl]
 rw[y.hh] at d ⊢
 linear_combination loc (off y.σ)^2*d
theorem jn:y.J≠0:=by
 intro e
 have n:=y.phase
 rw[e,zero_mul] at n
 exact (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) n.symm
theorem jd:y.J.derivative=0:=by rw[J,derivative_mul,uc9,
  ukK,mul_zero,zero_mul,zero_add]
theorem uCTh:
  delta y.σ*y.J*f.H*g.hz z=g.t*(y.E*Ndom+y.J*(y.σ.R+delta y.σ*f.msg z)):=by
 have e:=y.phase
 rw[nz] at e
 linear_combination e-(g.t*y.J*(y.σ.R+delta y.σ*f.msg z))*CharTwo.two_eq_zero (R:=K[X])
theorem vder:
  g.t^2*r.l^4*(part s.V (C (z^q)^4)).derivative=
   Ndom^2*Ndom.derivative*p.FF z^4:=by
 have eq:Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (r.l*g.nz z)^4+g.t^2*r.l^4*part s.V (C (z^q)^4):=by
  rw[←p.zw,←r.hl]
  linear_combination r.l^4*g.wz_main z
 rw[show Ndom^3*(p.FF z^4+Ndom*p.BB z^4)=
   (Ndom^2*Ndom)*p.FF z^4+(Ndom*p.BB z)^4 by ring] at eq
 have e:=congrArg derivative eq
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,derivative_mul (f:=g.t^2*r.l^4),
  derivative_mul (f:=g.t^2),uc9,ufG,mul_zero,zero_mul,
  zero_add,zero_mul,zero_add] at e
 exact e.symm
theorem residue:
  delta y.σ*(Mi y.D 2*part s.V (C (z^q)^4)+Mi y.D 1*(g.nz z)^2+g.t^2*Mi y.D 0)=
  f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative:=by
 have e:y.D.gj 2*y.σ.R*part s.V (C (z^q)^4)+y.D.gj 1*y.σ.R*(g.nz z)^2 =
    g.t^2*(y.D.gj 0*y.σ.R):=by
  rw[←y.a,←y.b,←y.q0]
  linear_combination y.σ.R*g.uBFM z y.hz
 have de:=congrArg derivative e
 rw[derivative_add,derivative_mul,uk2,derivative_mul (f:=y.D.gj 1*y.σ.R),
  uk2,uc9,mul_zero,add_zero,derivative_mul (f:=g.t^2),
  uc9,zero_mul,zero_add,uk2] at de
 rw[y.a]
 unfold Mi delta
 linear_combination -de+(y.σ.p.comp (X^2)*((y.D.Pj 2).comp (X^2)*part s.V (C (z^q)^4)+(y.D.Pj 1).comp (X^2)*(g.nz z)^2))*CharTwo.two_eq_zero (R:=K[X])
end AbRow
end
section
structure Root4 where
 l:K[X]
 m:K[X]
 ln:l.natDegree<4
 eq:Ndom=l+m^4
theorem root4:Nonempty Root4:=by
 obtain ⟨l,m,_,ln,_,eq⟩:=usP 2 (by decide)
 exact ⟨⟨l,m,ln,eq⟩⟩
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
def u (k:Root4):=y.A+k.m*y.β
theorem lo (k:Root4):
  Ndom.derivative*f.a z*y.E=y.u k^4+k.l*y.β^4:=by
 rw[y.aeq,u,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,k.eq];ring
theorem acaps:
  (f.a z).natDegree≤366488∧r.l.natDegree≤98659∧y.E.natDegree≤127704 ∧
  (Twin.core47 (f.a z)).natDegree≤81048 ∧
  (Twin.core47 (f.a z)).natDegree+2*y.E.natDegree≤267707∧cost y.D≤366488:=by
 obtain ⟨_,c,e,_,_,t,_,g,_⟩:=y.w.u4d y.unpaid
 rw[y.a]
 exact ⟨(degABC _).1.trans t,r.ld,e,c,g,t⟩
theorem uD0a (k:Root4):
  4*(y.u k).natDegree+2097163+8*y.D.n3≤8*(cost y.D+r.l.natDegree):=by
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
 have bd:=congrArg natDegree b
 rw[natDegree_pow] at bd
 have d:=natDegree_derivative_le (f.a z*y.E)
 have b0:=natDegree_mul_le (p:=f.a z) (q:=y.E)
 have m:=natDegree_mul_le (p:=Ndom.derivative*f.a z) (q:=y.E)
 have mm:=natDegree_mul_le (p:=Ndom.derivative) (q:=f.a z)
 have nd:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 rw[nd] at mm
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[←lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 have a:=(degABC y.D).1
 rw[←y.a] at a
 have sy:=y.w.cap.syz
 have raw:=y.w.cap.raw
 rw[←y.lh] at sy raw
 unfold E at *
 omega
theorem bcaps (k:Root4):
  (y.u k).natDegree≤123548∧y.β.natDegree≤123548 ∧
  4*y.A.natDegree=2097152+4*y.β.natDegree:=by
 obtain ⟨a,_,e,_⟩:=y.acaps
 have b:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,E,β,←y.w.js,y.c.jj,←pow_mul]
 have bd:4*y.β.natDegree≤494192:=by
  rw[←natDegree_pow,b]
  exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add a e))
 have dn:Ndom.derivative.natDegree=0:=by rw[y.w.md,natDegree_C]
 have s:(Ndom.derivative*f.a z*y.E).natDegree≤494192:=by
  refine natDegree_mul_le.trans (Nat.add_le_add (show (Ndom.derivative*f.a z).natDegree≤366488 from ?_) e)
  exact natDegree_mul_le.trans (by rw[dn,zero_add];exact a)
 have v:=ab_small _ _ _ y.aeq (s.trans (by decide)) y.bn
 have lo:y.u k^4=Ndom.derivative*f.a z*y.E+k.l*y.β^4:=by
  rw[y.lo k,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:=natDegree_add_le (Ndom.derivative*f.a z*y.E) (k.l*y.β^4)
 rw[←lo,natDegree_pow] at u
 have h:=natDegree_mul_le (p:=k.l) (q:=y.β^4)
 rw[natDegree_pow] at h
 have l:=k.ln
 exact ⟨by omega,by omega,v.2⟩
theorem cgdiv {F:Type*} [Field F] {a b e:F[X]} (d0:e∣a*b) (d1:e∣a.derivative*b):
  e∣Twin.core47 a*b:=by
 rw[Twin.core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm a,
    mul_right_comm a.derivative]
 exact dvd_add (dvd_mul_of_dvd_left d0 _) (dvd_mul_of_dvd_left d1 _)
theorem cgdvd {F:Type*} [Field F] (a:F[X]):Twin.core47 a∣a:=EuclideanDomain.gcd_dvd_left _ _
theorem uArN {F:Type*} [Field F] (a:F[X]):∃ u v:F[X],Twin.core47 a=a*u+a.derivative*v:=by
 exact ⟨_,_,EuclideanDomain.gcd_eq_gcd_ab _ _⟩
theorem cgne {F:Type*} [Field F] {a:F[X]} (an:a≠0):Twin.core47 a≠0:=by
 intro n
 exact an (zero_dvd_iff.mp (n ▸ cgdvd a))
theorem ldiv (k:Root4) (e:K[X]) (da:e∣y.u k) (db:e∣y.β):
  e.natDegree≤54032∧3*e.natDegree≤(Twin.core47 (y.D.gj 2)).natDegree+y.E.natDegree:=by
 obtain ⟨_,_,_,_,cap,_⟩:=y.acaps
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have d:e^4∣f.a z*y.E:=u.dvd_mul_left.mp (by
  rw[←mul_assoc,y.lo k];exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _))
 have dd:e^4∣(f.a z*y.E).derivative:=by
  obtain ⟨a,ea⟩:=d
  rw[ea,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have s0:e^4∣(f.a z).derivative*y.E^2:=by
  have:=dvd_sub (dvd_mul_of_dvd_right dd y.E) (dvd_mul_of_dvd_left d y.E.derivative)
  rw[derivative_mul,show y.E*((f.a z).derivative*y.E+f.a z*y.E.derivative)-
   f.a z*y.E*y.E.derivative=(f.a z).derivative*y.E^2 by ring] at this
  exact this
 have s1:e^4∣f.a z*y.E^2:=by rw[pow_two,←mul_assoc];exact dvd_mul_of_dvd_left d _
 have t:=cgdiv s1 s0
 have cn:=cgne (f.an z y.hz)
 have h:=natDegree_le_of_dvd t (mul_ne_zero cn (pow_ne_zero _ y.en))
 rw[natDegree_mul cn (pow_ne_zero _ y.en),natDegree_pow,natDegree_pow] at h
 have d3:e^3∣f.a z*y.E:=dvd_trans (pow_dvd_pow _ (show 3≤4 from by decide)) d
 have h3:e^3∣(f.a z).derivative*y.E:=by
  let i:=algebraMap K (AlgebraicClosure K)
  have an:=f.an z y.hz
  have en:e≠0:=by
   intro ez
   rw[ez,zero_pow (by decide:4≠0)] at d
   exact mul_ne_zero an y.en (zero_dvd_iff.mp d)
  apply utX i (pow_ne_zero _ en)
  intro x nz
  have v:=vdvd i x (mul_ne_zero an y.en) d
  rw[vpow i x en,vmul i x an y.en] at v
  have dn:=left_ne_zero_of_mul nz
  have b:=(a4 i x (f.a z)).deriv dn
  have a:=vnn i x (f.a z).derivative
  have l:=vnn i x y.E
  rw[vpow i x en,vmul i x dn y.en]
  omega
 have q:=natDegree_le_of_dvd (cgdiv d3 h3) (mul_ne_zero cn y.en)
 rw[natDegree_mul cn y.en,natDegree_pow] at q
 rw[y.a] at q h
 exact ⟨(y.w.uCNF y.unpaid _ q h).1,q⟩
end AbRow
end
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem rd:
  y.σ.R.natDegree≤2*y.Δ.natDegree+1048575+over47 y.σ:=by
 have e:=congrArg natDegree y.dd2
 rw[natDegree_pow] at e
 unfold over47
 norm_num[wY] at *
 omega
theorem qbound (k:Root4):
  2*y.m.natDegree+4*y.β.natDegree+over47 y.σ≤2*(cost y.D+r.l.natDegree+y.E.natDegree):=by
 obtain ⟨a,l,e,_,_,t⟩:=y.acaps
 obtain ⟨_,_,u⟩:=y.bcaps k
 have q:=congrArg natDegree y.qmu
 rw[natDegree_mul (mul_ne_zero y.qn (low (r:=r))) y.en,natDegree_mul y.qn (low (r:=r)),
  natDegree_mul y.c.nn (pow_ne_zero _ y.an),natDegree_pow] at q
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have cb:2*y.Q.natDegree+over47 y.σ≤2097152+2*cost y.D:=by
  obtain ⟨a,b,c⟩:=degABC y.D
  by_cases h:over47 y.σ=0
  ·have hq:=natDegree_derivative_le (y.D.gj 2*y.D.gj 1)
   rw[←y.w.q2,natDegree_pow] at hq
   have g:=natDegree_mul_le (p:=y.D.gj 2) (q:=y.D.gj 1)
   unfold Q
   norm_num[wY] at b
   omega
  have rr:y.σ.R≠0:=by intro n;apply h;rw[over47,n,natDegree_zero];omega
  have r0:y.σ.R.natDegree=(delta y.σ).natDegree+1048575+over47 y.σ:=by
   unfold over47 at *
   norm_num[wY] at *
   omega
  have op:y.Q^2*y.σ.R=delta y.σ*(y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2):=by
   rw[Q,y.w.q2,derivative_mul]
   have h1:=uk2 y.σ 1
   have h2:=uk2 y.σ 2
   rw[derivative_mul] at h1 h2
   unfold delta Mi
   linear_combination y.D.gj 2*h1+y.D.gj 1*h2-y.D.gj 2*y.D.gj 1*y.σ.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  have db:=natDegree_mul_le (p:=delta y.σ) (q:=y.D.gj 2*Mi y.D 1+y.D.gj 1*Mi y.D 2)
  rw[←op,natDegree_mul (pow_ne_zero _ y.qn) rr,natDegree_pow] at db
  have d:=natDegree_add_le (y.D.gj 2*Mi y.D 1) (y.D.gj 1*Mi y.D 2)
  have d1:=natDegree_mul_le (p:=y.D.gj 2) (q:=Mi y.D 1)
  have d2:=natDegree_mul_le (p:=y.D.gj 1) (q:=Mi y.D 2)
  have b1:=y.D.ulA 1
  have b2:=y.D.ulA 2
  norm_num[Mi,ujX,wY,cost] at db d1 d2 d a b t b1 b2 ⊢
  omega
 omega
theorem u7Z (k:Root4):
  2*y.Δ.natDegree+over47 y.σ≤732975 ∧
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree+8*y.D.n3+10≤
  8*(cost y.D+r.l.natDegree)+2*y.E.natDegree:=by
 have short:=y.w.cap.short
 have short63:=y.w.width63
 rw[←y.lh] at short63
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have l:=y.w.cap.syz
 rw[←y.lh,←y.dd2,natDegree_pow] at l
 rw[←y.lh] at short
 have a:=(degABC y.D).1
 rw[←y.a] at a
 have m:=y.qbound k
 have mn:y.m.natDegree=y.c.n.natDegree:=by rw[AbRow.m,natDegree_mul y.w.γn y.c.nn,natDegree_C,zero_add]
 have j:=natDegree_mul_le (p:=loc (off y.σ)^2) (q:=(f.a z*r.l*y.c.n).derivative)
 change y.J.natDegree≤_ at j
 rw[natDegree_pow] at j
 have s:=natDegree_derivative_le (f.a z*r.l*y.c.n)
 have x:=natDegree_mul_le (p:=f.a z*r.l) (q:=y.c.n)
 have x2:=natDegree_mul_le (p:=f.a z) (q:=r.l)
 constructor<;>omega
theorem joint (k:Root4):
  2*y.Δ.natDegree+over47 y.σ≤732975 ∧
  2*y.J.natDegree+4*y.Δ.natDegree+3*over47 y.σ+4*y.β.natDegree≤
  2591347+2*y.E.natDegree:=by
 have h:=y.u7Z k
 have sh:=y.w.width63
 rw[←y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 exact ⟨h.1,by omega⟩
theorem big {B κ:ℕ} (k:Root4) (ud:2*(g.nz z).natDegree+B+2*r.l.natDegree≤2097148+4*κ):
  (1048577+y.E.natDegree≤ y.J.natDegree+2*y.Δ.natDegree+over47 y.σ ∧
    4*y.β.natDegree+over47 y.σ≤494193) ∨
  (2097156+2*(g.t.natDegree+r.l.natDegree)+B+2*y.E.natDegree≤2*y.J.natDegree+4*y.Δ.natDegree+4*κ):=by
 have d:=natDegree_mul_le (p:=y.J) (q:=y.σ.R*g.t+delta y.σ*g.nz z)
 rw[y.phase,natDegree_mul (mul_ne_zero g.tn y.en) ndomN,
  natDegree_mul g.tn y.en,udu] at d
 have a:=natDegree_add_le (y.σ.R*g.t) (delta y.σ*g.nz z)
 have b:=natDegree_mul_le (p:=y.σ.R) (q:=g.t)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=g.nz z)
 rw[←y.dd2,natDegree_pow] at c
 rw[←y.dd2] at a d
 have r:=y.rd
 have w:=y.joint k
 omega
end AbRow
section
structure Measure (t B j d o β m w k l v:ℤ):Prop where
 nn:0≤ o∧0≤ B∧0≤ w∧0≤ m∧0≤ v∧0≤ l
 tcap:2*t+B≤4*k
 bcap:B≤417374
 dcap:2*d+o+4*v+5≤2*k
 bdcap:β≤123548
 wcap:4*w+2097156+B≤2*t+4*k
 lower:(1048577+m≤ j+2*d+o∧4*β+o≤494193)∨2097156+2*t+B+2*m≤2*j+4*d+4*k
 caps:k≤366488∧l≤98659∧m≤127704∧3*v≤ m
 wid:1000*k+266*l≤316002000+1186*v
 joint:m+2097166+8*v≤7*k+l
 u7Z:2*j+4*d+3*o+4*β+8*v+10≤8*k+2*m
end
section
theorem uCTi (a b l t d Fp M h v L0:K[X]) (tn:t≠0)
  (jet:t^2*(l*v)=Fp^4+M*d^4) (row:t^2∣a*v+b*h^2)
  (fdiv:t∣L0*Fp) (ddiv:t∣L0*d):t^2∣l*b*L0^4*h^2:=by
 have dv:t^2∣l*v*L0^4:=by
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp
  rw[←mul_assoc,jet,show t^2*t^2=t^4 by ring,
   show (Fp^4+M*d^4)*L0^4=(L0*Fp)^4+M*(L0*d)^4 by ring]
  exact dvd_add (pow_dvd_pow_of_dvd fdiv _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ddiv _) _)
 have:=dvd_sub (dvd_mul_of_dvd_left row (l*L0^4)) (dvd_mul_of_dvd_left dv a)
 rw[show (a*v+b*h^2)*(l*L0^4)-l*v*L0^4*a=l*b*L0^4*h^2 by ring] at this
 exact this
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
theorem uCNp (x1 x2 z1 z2 w:K[X]) (x1n:x1≠0) (z1n:z1≠0)
  (eq:x1*x2=z1*(z2+w)) (z2n:z2≠0)
  (wx:At4 i x w (v4 i x z2+1)):
  x2≠0∧v4 i x x1+v4 i x x2=v4 i x z1+v4 i x z2:=by
 have u:z2+w≠0:=by
  intro e
  have d:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[d] at wx
  exact (by have:=wx z2n;omega)
 have n:x2≠0:=right_ne_zero_of_mul (eq.symm ▸ mul_ne_zero z1n u)
 have v:v4 i x (z2+w)=v4 i x z2:=by
  by_cases wn:w=0
  ·rw[wn,add_zero]
  have b:=wx wn
  rw[(vtri i x u z2n wn rfl).2 (by omega)]
  omega
 rw[←vmul i x x1n n,eq,vmul i x z1n u,v]
 exact ⟨n,rfl⟩
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem j_even:v4 i x y.J%2=0:=by
 obtain ⟨a,b⟩:=(uiP _).mp y.jd
 have n:a≠0:=fun h=>y.jn (by rw[b,h,zero_pow (by decide:2≠0)])
 rw[b,vpow i x n]
 omega
theorem hcharge (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J):
  g.hz z≠0∧v4 i x g.t+v4 i x y.E+v4 i x r.l=
   2*v4 i x y.Δ+v4 i x y.J+v4 i x (g.hz z):=by
 have e:=y.uCTh
 have a:At4 i x (y.J*(y.σ.R+delta y.σ*f.msg z)) (v4 i x (y.E*Ndom)+1):=by
  rw[vmul i x y.en ndomN]
  exact ((a4 i x y.J).mul (a40 i x _)).weaken (by omega)
 obtain ⟨n,b⟩:=uCNp i x _ _ _ _ _ (mul_ne_zero (mul_ne_zero y.dn' y.jn) f.hn)
  g.tn e (mul_ne_zero y.en ndomN) a
 rw[vmul i x (mul_ne_zero y.dn' y.jn) f.hn,vmul i x y.dn' y.jn,
  ←y.dd2,vpow i x y.dn,vmul i x y.en ndomN,←r.hl,vmul i x f.hn (low (r:=r))] at b
 exact ⟨n,by omega⟩
theorem high (high:v4 i x Ndom+v4 i x y.E< v4 i x y.J)
  {L0:K[X]} (ln:L0≠0)
  (fd:g.t∣L0*p.FF z) (dd:g.t∣L0*p.dd g z):
  2*v4 i x y.J+4*v4 i x y.Δ ≤
   4*v4 i x L0+v4 i x (f.b z)+2*v4 i x y.E+3*v4 i x r.l:=by
 obtain ⟨hn,hc⟩:=y.hcharge i x high
 have e:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at e
 have div:=uCTi _ _ _ _ _ _ _ _ _ _ g.tn (p.jet g z) e fd dd
 have l:=low (r:=r)
 have d:=vdvd i x (mul_ne_zero (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln))
  (pow_ne_zero _ hn)) div
 rw[vpow i x g.tn,vmul i x (mul_ne_zero (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln)) (pow_ne_zero _ hn),
  vmul i x (mul_ne_zero l y.b_ne) (pow_ne_zero _ ln),vmul i x l y.b_ne,vpow i x ln,vpow i x hn] at d
 omega
end AbRow
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
theorem vmn:v4 i x y.m=v4 i x y.c.n:=by rw[m,vmul i x y.w.γn y.c.nn,vconst,zero_add]
theorem vmb:2*v4 i x y.m=v4 i x (f.b z)+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.mm
 rw[vpow i x y.c.nn,vmul i x (mul_ne_zero y.b_ne (low (r:=r))) y.en,
  vmul i x y.b_ne (low (r:=r)),←y.vmn i x] at e
 exact e
theorem vqa:4*v4 i x y.A+v4 i x (f.b z) =
  v4 i x (f.a z*(f.H*f.b z)).derivative+v4 i x r.l+v4 i x y.E:=by
 have e:=congrArg (v4 i x) y.qmu
 rw[vmul i x (mul_ne_zero y.qn (low (r:=r))) y.en,vmul i x y.qn (low (r:=r)),
  vmul i x y.c.nn (pow_ne_zero _ y.an),vpow i x y.an,←y.vmn i x] at e
 rw[←y.qeq,vpow i x y.qn]
 have:=y.vmb i x
 omega
theorem va:v4 i x (f.a z)+v4 i x y.m≤ v4 i x y.J+1:=by
 have u:=((a40 i x (loc (off y.σ)^2)).mul
  (((a4 i x (f.a z)).mul (a40 i x r.l)).mul (a4 i x y.c.n)).deriv)
 rw[y.vmn i x];have h:=u y.jn;unfold J;omega
theorem vj:v4 i x y.J≤ v4 i x g.t+v4 i x y.E+v4 i x Ndom:=by
 have dv:y.J∣g.t*y.E*Ndom:=⟨_,y.phase.symm⟩
 have h:=vdvd i x (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN) dv
 rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at h;exact h
theorem uCYm (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J≤
   3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have an:=f.an z y.hz
 have cr:v4 i x (f.a z)-1≤v4 i x (Twin.core47 (f.a z)):=by
  apply (show At4 i x (Twin.core47 (f.a z)) (v4 i x (f.a z)-1) from ?_) (cgne an)
  obtain ⟨g₁,g₂,h₁⟩:=uArN (f.a z)
  rw[h₁]
  apply At4.add
  ·apply At4.weaken ((a4 i x (f.a z)).mul (a40 i x _))
   omega
  apply At4.weaken ((a4 i x (f.a z)).deriv.mul (a40 i x _))
  omega
 have cn:=vnn i x (Twin.core47 (f.a z))
 have bound:v4 i x y.J+v4 i x y.σ.R≤v4 i x y.E:=by
  have h:At4 i x (y.σ.R*g.t+delta y.σ*g.nz z) (v4 i x y.σ.R):=by
   apply At4.add
   ·apply At4.weaken ((a4 i x y.σ.R).mul (a40 i x g.t))
    omega
   apply At4.weaken ((a4 i x (delta y.σ)).mul (a40 i x (g.nz z)))
   omega
  have v:=(a4 i x y.J).mul h
  rw[y.phase] at v
  have b:=v (mul_ne_zero (mul_ne_zero g.tn y.en) ndomN)
  rw[vmul i x (mul_ne_zero g.tn y.en) ndomN,vmul i x g.tn y.en] at b
  omega
 have a:=y.va i x
 have j:=y.vj i x
 have m:=vnn i x y.m
 have n:=vnn i x (f.a z)
 have e:=vnn i x y.E
 by_cases ep:2≤v4 i x y.E
 ·omega
 have:=y.j_even i x
 have mv:=y.vmb i x
 have:=vnn i x (f.b z)
 have:=vnn i x r.l
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have rp0:=vnn i x y.σ.R
 omega
theorem move_div:delta y.σ∣f.a z*y.σ.R*(Ndom^2*p.FF z^4):=by
 have un:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 apply un.dvd_mul_left.mp
 rw[show Ndom.derivative*(f.a z*y.σ.R*(Ndom^2*p.FF z^4))=
  g.t^2*r.l^4*(f.a z*y.σ.R*(part s.V (C (z^q)^4)).derivative) by
   linear_combination -(f.a z*y.σ.R)*(vder (g:=g) (p:=p) (z:=z))]
 rw[←y.residue]
 exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
theorem moving (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J≤8*v4 i x (p.FF z)+3*v4 i x y.E+2*v4 i x (Twin.core47 (f.a z)):=by
 have hc:=vnn i x (Twin.core47 (f.a z))
 by_cases d:0< v4 i x y.Δ
 case neg=> have:=vnn i x (p.FF z);have h:=vnn i x y.E;have:=y.vj i x;omega
 have r:=(dR_mul i x y.σ (by rw[←y.dd2,vpow i x y.dn];omega)).1
 have an:=f.an z y.hz
 have mn:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have a:=vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
   vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
 have h:=y.uCYm i x nt nm d
 omega
theorem moving_defect_flux (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (d:0< v4 i x y.Δ):
  2*v4 i x (f.a z)+2*v4 i x y.σ.R+2*v4 i x y.J≤5*v4 i x y.E:=by
 have d2:0< v4 i x (delta y.σ):=by rw[←y.dd2,vpow i x y.dn];omega
 obtain ⟨rn,rp⟩:=dR_mul i x y.σ d2
 have ar:=vparity i x y.σ d2
 rw[←y.a] at ar
 have a:=y.va i x
 have j:=y.vj i x
 have m:=vnn i x y.m
 have n:=vnn i x (f.a z)
 have e:=vnn i x y.E
 by_cases ep:0< v4 i x y.E
 ·have:=y.j_even i x
  have:=y.vmb i x
  have:=vnn i x (f.b z)
  have:=vnn i x r.l
  omega
 by_contra! h
 have ss:v4 i x (f.a z)=1∧v4 i x y.m=0:=by omega
 have f0:=congrArg (v4 i x) r.hl
 rw[vmul i x f.hn (low (r:=r))] at f0
 have mv:=y.vmb i x
 have f1:=vnn i x f.H
 have l:=vnn i x r.l
 have pn:f.a z*(f.H*f.b z)≠0:=mul_ne_zero (f.an z y.hz) (mul_ne_zero f.hn y.b_ne)
 have one:v4 i x (f.a z*(f.H*f.b z))=1:=by
  rw[vmul i x (f.an z y.hz) (mul_ne_zero f.hn y.b_ne),vmul i x f.hn y.b_ne]
  omega
 have qv:=vdvd i x y.qn y.qd
 have qe:(f.a z*(f.H*f.b z)).derivative≠0:=by rw[←y.qeq];exact pow_ne_zero _ y.qn
 have op:0< v4 i x (f.a z*(f.H*f.b z)).derivative:=by rw[←y.qeq,vpow i x y.qn];omega
 have more:=(vtwo i x pn).mpr ⟨(vroot i x pn).mp (by omega),(vroot i x qe).mp op⟩
 omega
theorem moving_flux (nt:v4 i x g.t=0) (nm:v4 i x Ndom=0) (fn:p.FF z≠0):
  4*v4 i x y.Δ+2*v4 i x y.J≤8*v4 i x (p.FF z)+5*v4 i x y.E:=by
 by_cases d:0< v4 i x y.Δ
 case neg=> have:=vnn i x (p.FF z);have h:=vnn i x y.E;have:=y.vj i x;omega
 have r:=(dR_mul i x y.σ (by rw[←y.dd2,vpow i x y.dn];omega)).1
 have an:=f.an z y.hz
 have mn:=pow_ne_zero 2 ndomN
 have ff:=pow_ne_zero 4 fn
 have a:=vdvd i x (mul_ne_zero (mul_ne_zero an r) (mul_ne_zero mn ff)) y.move_div
 rw[←y.dd2,vpow i x y.dn,vmul i x (mul_ne_zero an r) (mul_ne_zero mn ff),
   vmul i x an r,vmul i x mn ff,vpow i x fn,vpow i x ndomN] at a
 have h:=y.moving_defect_flux i x nt nm d
 omega
end AbRow
end
section
theorem uCPW (a b c t n v P Q R:K[X])
  (row:a*v+b*n^2=t^2*c)
  (p:P^2=(a*c).derivative)
  (q:Q^2=(a*b).derivative)
  (r:R^2=(b*c).derivative):
  t^4*(P^2+Q*R)^2=Q^4*(n^4+t^2*v)+Q^2*a*b*t^2*v.derivative+a^4*v.derivative^2:=by
 have E1:(a*b)*n^2+a^2*v=t^2*(a*c):=by linear_combination a*row
 have E2:(a*b)*v+b^2*n^2=t^2*(b*c):=by linear_combination b*row
 have e1:=congrArg derivative E1
 have e2:=congrArg derivative E2
 rw[derivative_add,derivative_mul (f:=a*b),←q,uc9,mul_zero,add_zero,
  derivative_mul (f:=a^2),uc9,zero_mul,zero_add,
  derivative_mul (f:=t^2),uc9,zero_mul,zero_add,←p] at e1
 rw[derivative_add,derivative_mul (f:=a*b),←q,derivative_mul (f:=b^2),
  uc9,uc9,zero_mul,mul_zero,zero_add,add_zero,
  derivative_mul (f:=t^2),uc9,zero_mul,zero_add,←r] at e2
 have E:=congrArg (fun x:K[X]=>x^2) e1
 change (Q^2*n^2+a^2*v.derivative)^2=(t^2*P^2)^2 at E
 rw[add_pow_char _ _ 2] at E
 rw[add_pow_char _ _ 2]
 linear_combination -E-Q^2*t^2*e2
theorem uCPV (a b t N W V Fp A G μ q l H:K[X]) (nn:N≠0)
  (hl:H*l=N) (Wf:l*W=Fp^4)
  (jet:t^2*l^4*V=N^2*μ*Fp^4)
  (id:t^4*(H^2*A)^2=q^4*(H^3*W)+q^2*a*(H*b)*t^2*V+a^4*V^2)
  (qq:(q*l)^2=μ*a*(b*l)+N*G^2):
  (t^4*l^2*A)^2=(q*l*G*Fp^2*t^2)^2+μ^2*a^4*Fp^8:=by
 have x:t^4*l^8*(H^3*W)=t^4*l^4*N^3*Fp^4:=by rw[←hl,←Wf];ring
 have y:t^4*l^8*(q^2*a*(H*b)*t^2*V)=t^4*l^3*q^2*a*b*N^3*μ*Fp^4:=by
  rw[←hl] at jet ⊢
  linear_combination t^4*l^4*q^2*a*(H*b)*jet
 have y2:t^4*l^8*V^2=N^4*μ^2*Fp^8:=by
  rw[show t^4*l^8*V^2=(t^2*l^4*V)^2 by ring,jet];ring
 have e:(q*l)^2+μ*a*(b*l)=N*G^2:=by
  rw[qq,add_comm (μ*a*(b*l)),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:l^8*H^4=l^4*N^4:=by rw[←hl];ring
 apply mul_left_cancel₀ (pow_ne_zero 4 nn)
 linear_combination t^4*l^8*id+q^4*x+y+a^4*y2-t^8*A^2*z+
  (q*l)^2*t^4*N^3*Fp^4*e
end
section
include g in
theorem uBQO (z:K) (hz:z∈S):s.wz z≠0:=by
 intro n
 apply f.noRoot z hz (g.nz z) _ g.tn
 rw[g.row_actual z hz,n,mul_zero]
namespace Parts
include g in
theorem uBQd (z:K):(r.l*s.wz z).natDegree+4*r.l.natDegree≤721516:=by
 have b:=part_deg (n:=721516-5*r.l.natDegree) (A:=s.W)
  (fun i=>by have:=g.W60 r i;omega) (z^q) 4
 have h:s.wz z=part s.W (C (z^q)^4):=by
  rw[wz,zc47,←pow_mul]
 rw[h]
 have d:=natDegree_mul_le (p:=r.l) (q:=part s.W (C (z^q)^4))
 have:=r.ld
 omega
include g in
theorem zw_small (z:K):(r.l*s.wz z).natDegree≤721516:=by
 have:=uBQd (r:=r) g z;omega
include g in
theorem fn (z:K) (hz:z∈S):p.FF z≠0:=by
 by_cases n:p.BB z=0
 ·intro a
  have d:r.l*s.wz z≠0:=mul_ne_zero (AbRow.low (r:=r)) (uBQO (g:=g) z hz)
  apply d;rw[p.zw,n,a];simp
 ·exact (ab_small _ _ _ (p.zw z) (zw_small g z) n).1
theorem fd (z:K):g.t∣(p.FF z)^2:=by
 rw[FF,part,add_pow_char _ _ 2,mul_pow]
 exact dvd_add (p.adiv g _) (dvd_mul_of_dvd_right (p.adiv g _) _)
include g in
theorem pair (z y:K):p.FF z*p.BB y=p.FF y*p.BB z:=by
 unfold FF BB part
 linear_combination (C (y^q)-C (z^q))*p.pair_AB g 0 1
end Parts
theorem uDAm (T A0 l Fq μ a G Q:K[X])
  (tn:T≠0) (gn:G≠0) (qn:Q≠0) (fn:Fq≠0) (vd:T∣Fq^2)
  (fd:4*Fq.natDegree+4*l.natDegree≤729256) (ad:a.natDegree≤323920+G.natDegree) (ld:l.natDegree≤98659)
  (cap:A0.natDegree≤2*(323920+G.natDegree)) (md:μ.natDegree=0)
  (qd:Q.natDegree=1048576+G.natDegree)
  (e:(T^4*l^2*A0)^2=(Q*G*Fq^2*T^2)^2+μ^2*a^4*Fq^8):False:=by
 have eq:(Q*G*Fq^2*T^2)^2=(T^4*l^2*A0)^2+μ^2*a^4*Fq^8:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v:=natDegree_add_le ((T^4*l^2*A0)^2) (μ^2*a^4*Fq^8)
 rw[←eq,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero qn gn) (pow_ne_zero _ fn))
  (pow_ne_zero _ tn),natDegree_mul (mul_ne_zero qn gn) (pow_ne_zero _ fn),
  natDegree_mul qn gn,natDegree_pow,natDegree_pow,natDegree_pow] at v
 have t:=natDegree_le_of_dvd vd (pow_ne_zero _ fn)
 have h:=natDegree_mul_le (p:=T^4*l^2) (q:=A0)
 have h0:=natDegree_mul_le (p:=T^4) (q:=l^2)
 have h1:=natDegree_mul_le (p:=μ^2*a^4) (q:=Fq^8)
 have h2:=natDegree_mul_le (p:=μ^2) (q:=a^4)
 simp only[natDegree_pow] at t h0 h1 h2
 omega
end
namespace AbRow
variable {g:s.Square} {p:Parts (s:=s) r} {z:K}
variable (y:AbRow g p z)
def orig:=delta y.σ*loc (off y.σ)^2*y.w.C0
-- A triple label contributes three middle contacts. Removing the
-- one simple locator factor leaves at least two orders in m. Differentiating
-- the product defining g squared therefore leaves a root of g.
theorem uCHj:y.D.n3≤y.w.g.natDegree:=by
 let H:=Finset.univ.filter fun j:I=>3≤y.D.k j
 have div:loc H∣y.w.g:=by
  let i:=algebraMap K (AlgebraicClosure K)
  apply utX i (udS _)
  intro x gn
  by_cases pos:0<v4 i x (loc H)
  case neg=>exact (le_of_not_gt pos).trans (vnn ..)
  have dv:loc H∣Ndom:=by
   rw[uAXz]
   exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have upper:=vdvd i x ndomN dv
  have simple:=vnode i x
  obtain ⟨j,hj,hx⟩:=vloc i x pos
  have jk:3≤y.D.k j:=(Finset.mem_filter.mp hj).2
  let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
  have yn:ℓ≠0:=X_sub_C_ne_zero _
  have yl:0<v4 i x ℓ:=by
   apply (vroot i x yn).mpr
   rw[hx,veval];simp[ℓ]
  have prod:=mul_ne_zero ndomN y.w.m0
  have bn:y.D.gj 1≠0:=left_ne_zero_of_mul (show y.D.gj 1*loc (ub2.low y.D)^2≠0 by
   rw[y.w.mm];exact prod)
  have d:ℓ^3∣y.D.gj 1:=(pow_dvd_pow _ (by omega:3≤2*y.D.k j-3)).trans
    (ujA.ul2 (D:=y.D) j)
  have v:=vdvd i x bn d
  rw[vpow i x yn] at v
  have m:=(a4 i x (y.D.gj 1)).mul (a40 i x (loc (ub2.low y.D)^2))
  rw[y.w.mm] at m
  have mb:=m prod
  rw[vmul i x ndomN y.w.m0] at mb
  have h:=((a40 i x (y.D.gj 2)).mul (a4 i x y.w.m)).deriv
  rw[←y.w.gg] at h
  have b:=h (pow_ne_zero _ gn)
  rw[vpow i x gn] at b
  omega
 have a:=natDegree_le_of_dvd div y.w.gn
 unfold ubN.n3
 exact (loc_deg H).symm.le.trans a

theorem kg67:cost y.D+r.l.natDegree≤323920+y.w.g.natDegree:=by
 have sh:=y.w.width63
 rw[←y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have tr:=y.uCHj
 omega
theorem opcap:y.orig.natDegree≤2*(323920+y.w.g.natDegree):=by
 have kg:=y.kg67
 obtain ⟨_,l,_,_,_,t⟩:=y.acaps
 have sh:=y.w.cap.short
 have wt:=y.w.uAnS
 rw[←y.lh] at wt
 rw[←y.lh] at sh
 have v:=(y.w.u4d y.unpaid).2.2.2.2.1
 have b:=y.w.cd
 rw[←y.lh] at b
 have a:=natDegree_mul_le (p:=delta y.σ*loc (off y.σ)^2) (q:=y.w.C0)
 have c:=natDegree_mul_le (p:=delta y.σ) (q:=loc (off y.σ)^2)
 rw[natDegree_pow] at c
 unfold orig
 omega
include y in
theorem bb:p.BB z≠0:=by
 intro b
 have fn:=p.fn g z y.hz
 have w:r.l*s.wz z=p.FF z^4:=by rw[p.zw,b,zero_pow (by decide:4≠0),mul_zero,add_zero]
 have fd:=Parts.uBQd (s:=s) (r:=r) g z
 rw[w,natDegree_pow] at fd
 have eq:=uCPW (f.a z) (f.H*f.b z) (f.c z) g.t (g.nz z)
  (part s.V (C (z^q)^4)) y.w.p y.w.q y.w.r (g.uBFM z y.hz)
  (by rw[y.a,y.q0];exact y.w.p2) (by rw[y.a,y.b];exact y.w.q2)
  (by rw[y.b,y.q0];exact y.w.r2)
 have ck:y.w.p^2+y.w.q*y.w.r=f.H^2*y.orig:=by rw[y.w.ck,y.hh,orig];ring
 rw[ck,←g.wz_main z] at eq
 have mb:y.w.m=f.b z*r.l:=by
  apply mul_right_cancel₀ y.w.en
  rw[←y.c.m2,y.mm,E]
 have qq:(y.w.q*r.l)^2=Ndom.derivative*f.a z*(f.b z*r.l)+Ndom*y.w.g^2:=by
  rw[y.w.md,y.a,←mb,y.lh,y.w.qq]
 have iv:=uCPV _ _ _ _ _ _ _ _ _ _ _ _ _ ndomN r.hl w
  (vder (g:=g) (p:=p) (z:=z)) eq qq
 obtain ⟨_,l,_⟩:=y.acaps
 have a:(f.a z).natDegree≤323920+y.w.g.natDegree:=by
  rw[y.a]
  exact (degABC _).1.trans ((Nat.le_add_right _ _).trans y.kg67)
 exact uDAm g.t y.orig r.l (p.FF z) Ndom.derivative (f.a z) y.w.g y.w.Q
  g.tn y.w.gn y.w.nQ fn (p.fd g z) (fd.trans (by decide)) a l y.opcap (by rw[y.w.md,natDegree_C])
  (y.w.deg_Q y.w.gn) (by rw[Twin.Q,←y.lh];exact iv)
end AbRow
namespace Parts
include g
theorem tmin {z:K} (y:AbRow g p z):691168≤2*g.t.natDegree:=by
 by_contra! h
 have b (j:Fin 2):p.B j=0:=by by_contra n;have:=p.degree_B g j n;omega
 apply y.bb
 simp[BB,part,b]
theorem bd {z:K} (y:AbRow g p z) (j:Fin 2):
  4*(p.B j).natDegree+691168≤2*g.t.natDegree:=by
 by_cases n:p.B j=0
 ·rw[n,natDegree_zero];exact p.tmin g y
 ·have:=p.degree_B g _ n;omega
theorem bdz {z:K} (y:AbRow g p z):
  4*(p.BB z).natDegree+691168≤2*g.t.natDegree:=by
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have b0:=p.bd g y 0
 have b1:=p.bd g y 1
 unfold BB part
 omega
theorem fdz {z:K} (y:AbRow g p z):(p.FF z).natDegree≤714480:=by
 have a:=(ab_small _ _ _ (p.zw z) (zw_small g z) y.bb).2
 have b:=p.bdz g y
 have t:=g.tt60
 omega
end Parts
end
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthAbFibre47
end

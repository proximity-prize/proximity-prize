import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51
import ProximityPrize.SubmissionBinaryLower.PairQuote69
import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
variable {ix c:ℕ}
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube ugW
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
theorem xEX {x:L} (hx:¬token D (some x)=1)
  {A:Finset I} (a:∀i∈A,2<= D.k i):zmap x (loc A)≠0:=by
  rw[loc,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw[zapply,Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  intro e
  apply hx
  change x=point i at e
  rw[token,e,wnw,badge,if_pos (a i hi)]
theorem jtR {s:ubh D} (f:Twin s)
  (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
  (X-C x)^(3*c)∣μ (OpSite s f.κ):=by
  let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(s.p.comp (X^2))^2)
  have b:(X-C x)^c∣μ J:=by
   unfold J
   rw[map_mul,map_add,map_mul,map_mul]
   exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (zmH x div 1) _)
     (dvd_mul_of_dvd_left (zmH x div 0) _)) _
  have e:μ (OpSite s f.κ)=op (μ (D.gj 2)) (μ f.κ) (μ J):=by
   change (op (D.gj 2) f.κ J).map ι=op _ _ _
   simp only[op,coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
     hasseDeriv_map,derivative_map]
  obtain ⟨A,u⟩:=zmH x div 2
  obtain ⟨B,v⟩:=b
  rw[e,u,v,ujV.u0w,mul_comm 3 c,pow_mul]
  exact dvd_mul_right _ _
theorem xcj {x:L} (p:L[X]) (n:p.eval x≠0):IsCoprime (X-C x) p:=by
  exact (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun z=>n (dvd_iff_isRoot.mp z))
theorem qPT {x:L} (p:K[X]) (n:zmap x p≠0):IsCoprime (X-C x) (μ p):=by
  rw[zapply] at n
  rw[coe_mapRingHom]
  exact xcj (p.map ι) n
theorem FYh {s:ubh D} (f:Twin s)
  (x:L) (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x))
  (hx:¬token D (some x)=1):
  (X-C x)^(3*c)∣μ (f.E*f.C0^2):=by
  have n:zmap x (loc (ueL s))≠0:=xEX (A:=ueL s) hx
   (fun i p=>(Finset.mem_filter.mp p).2)
  have cp:IsCoprime (X-C x) (μ (loc (ueL s))):=
   qPT _ n
  have e:=jtR f x div
  rw[f.oe,map_mul,map_pow] at e
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
end ugi
end
end ubr
end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
variable {ix c:ℕ}
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube ugW
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
open uhr
variable {s:ubh D} {r U:K[X]}
section
def earmark (D:ubN) (T r U:K[X]):=
  12*r.natDegree+7*U.natDegree+18*T.natDegree+5*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5*ucL D T
structure Clip (f:Twin s) (T r U:K[X]) where
  p:K[X]
  q:K[X]
  eq:f.E*f.C0^2=p*q
  clean:IsCoprime p (loc (ugY D))
  support:∀x:L,zmap x r≠0-> zmap x T≠0-> zmap x p≠0
  deg:earmark D T r U+q.natDegree=f.E.natDegree+2*f.C0.natDegree
theorem zL6 (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:wsq D T)
  (ct:ChartNative47 D)
  (nodes:∀i:I,D.k i=1-> T.eval (BinaryIRSProfile.domain i)=0-> Nonempty (wlA D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000)
  (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D))) (d:r^12*U^7∣f.E*f.C0^2):
  Nonempty (Clip f T r U):=by
  obtain ⟨A,at',ae,vd⟩:=zBq f fc tp jet ct nodes
  let h:=EuclideanDomain.gcd T (D.gj 0)
  have ht:h∣T:=EuclideanDomain.gcd_dvd_left _ _
  have nn:h≠0:=ne_zero_of_dvd_ne_zero tp.tn ht
  have r1:IsCoprime (r^12*U^7) T:=rt.pow_left.mul_left
   (rt.pow_left.of_isCoprime_of_dvd_left ur).pow_left
  have r2:IsCoprime (r^12*U^7) (T^18*h^5*(loc A)^5):=
   (r1.pow_right.mul_right (r1.of_isCoprime_of_dvd_right ht).pow_right).mul_right
    (r1.of_isCoprime_of_dvd_right at').pow_right
  obtain ⟨q,eq⟩:=r2.mul_dvd d vd
  refine ⟨⟨_,q,eq,?_,?_,?_⟩⟩
  ·have t:=zbe tp
   exact (cp.pow_left.mul_left (cp.pow_left.of_isCoprime_of_dvd_left ur).pow_left).mul_left
    ((t.pow_left.mul_left (t.of_isCoprime_of_dvd_left ht).pow_left).mul_left
     (t.of_isCoprime_of_dvd_left at').pow_left)
  ·intro x xr xt
   have nz {q:K[X]} (d:q∣T):zmap x q≠0:=fun v=>xt (qCQ v d)
   have nu:zmap x U≠0:=by
    intro u
    have z:=qCQ u ur
    rw[map_pow] at z
    exact pow_ne_zero _ xr z
   simp only[map_mul,map_pow]
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ xr) (pow_ne_zero _ nu))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ xt) (pow_ne_zero _ (nz ht))) (pow_ne_zero _ (nz at')))
  ·have a:=mul_ne_zero (pow_ne_zero 12 rn) (pow_ne_zero 7 un)
   have b:=mul_ne_zero (pow_ne_zero 18 tp.tn) (pow_ne_zero 5 nn)
   have c:=mul_ne_zero b (pow_ne_zero 5 (udS A))
   have qn:q≠0:=by
    intro z
    rw[z,mul_zero] at eq
    exact mul_ne_zero f.en (pow_ne_zero _ f.cn) eq
   have m:=congrArg natDegree eq
   rw[natDegree_mul (mul_ne_zero a c) qn,natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (udS A)),
    natDegree_mul (pow_ne_zero _ rn) (pow_ne_zero _ un),natDegree_mul (pow_ne_zero _ tp.tn) (pow_ne_zero _ nn),
    natDegree_mul f.en (pow_ne_zero _ f.cn)] at m
   simp only[natDegree_pow,loc_deg,ae] at m
   unfold earmark
   unfold h at m
   omega
end
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
theorem xGr {p q:K[X]} (pn:p*q≠0) (x:L) (an:zmap x p≠0):
  ordK(x,p*q)=ordK(x,q):=by
  have n:μ (p*q)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr pn
  rw[map_mul] at n ⊢
  rw[zapply] at an
  rw[rootMultiplicity_mul n,rootMultiplicity_eq_zero (show (μ p).eval x≠0 from an),zero_add]
theorem xPl (x:L) (an:zmap x m.p≠0):
  ordK(x,f.E*f.C0^2)=ordK(x,m.q):=by
  have n:=mul_ne_zero f.en (pow_ne_zero 2 f.cn)
  rw[m.eq] at n ⊢
  exact xGr n x an
theorem finite (ct:ChartNative47 D) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (div:(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ (some x)):
  3*c<=3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by
  by_cases xr:zmap x r=0
  ·have k:=xow aux x div xr;omega
  by_cases xt:zmap x T=0
  ·have k:=xkO ct tp x div xt;omega
  have n:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have e:3*c<= ordK(x,f.E*f.C0^2):=(le_rootMultiplicity_iff n).mpr (FYh f x div hx)
  rw[m.xPl x (m.support x xr xt)] at e
  omega
theorem zok (i:I) (hi:i∈ugY D):
  rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2)=ordK(point i,m.q):=by
  have n:zmap (point i) m.p≠0:=by
   apply ((zcop _ _).mp m.clean (point i)).resolve_right
   rw[zapply,point,eval_map_apply]
   have r:eval (BinaryIRSProfile.domain i) (loc (ugY D))=0:=dvd_iff_isRoot.mp
     (loc_factor i _ hi)
   rw[r,map_zero]
   exact not_not.mpr rfl
  rw[<-m.xPl _ n,point,coe_mapRingHom,<-eq_rootMultiplicity_map (ι).injective]
end
section
theorem zgV (W:Finset L) (q:K[X]):
  (∑x∈W,ordK(x,q))<= q.natDegree:=by
  have le:W⊆W∪(μ q).roots.toFinset:=Finset.subset_union_left
  have inc:(μ q).roots.toFinset⊆W∪(μ q).roots.toFinset:=Finset.subset_union_right
  have k:=zJn _ (μ q) inc
  rw[coe_mapRingHom,natDegree_map] at k
  exact (Finset.sum_le_sum_of_subset le).trans k.le
theorem pool (W:Finset L) (no:∀x∈W,¬token D (some x)=1):
  (∑x∈W,ordK(x,m.q))+
  (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   <= m.q.natDegree:=by
  let B:=(ugY D).image point
  have dis:Disjoint W B:=by
   apply Finset.disjoint_left.mpr
   intro x hx b
   obtain ⟨i,u,rfl⟩:=Finset.mem_image.mp b
   apply no _ hx
   rw[token,wnw,badge,if_pos (Finset.mem_filter.mp u).2]
  have q:=zgV (W∪B) m.q
  rw[Finset.sum_union dis] at q
  have p:(∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))=
    ∑x∈B,ordK(x,m.q):=by
   unfold B
   rw[Finset.sum_image zbV.injOn]
   exact Finset.sum_congr rfl m.zok
  rwa [p]
end
end Clip
end ugi
end
end ubr
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
open ubr.LinearJet.Pencil.Reduced.uez ucD.uc3
private theorem uBTz (W e L l R O G d P Q R0 A B C x y z C0 E Z₁:ℕ)
  (mm:5242874<= W)
  (k:G+O+l=2097152)
  (a:A+4*e+5242874+L+Z₁<= W) (b:B+2*e+3145724+L+Z₁<= W) (c:C+1048574+Z₁<= W)
  (m0:x<= W)
  (m1:y+2*(1048575+e)+A+4*(1048575+e)+1048575<=2*W+1)
  (m2:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L<=2*W+1)
  (pb:P<= max (A+x) (C+z))
  (qb:Q<= max (A+y) (B+z))
  (rb:R0<= max (B+x) (C+y))
  (h:d+2*G+4*O+C0+5*e+6*1048575<=2*W+1)
  (hr:R=0\/2*(d+2*G+4*O+C0)+2*R<=2*d+max (2*P) (Q+R0))
  (he:4*G+E<=2*A+2097152+max (B+2*R) (C+2*d)):
  E+2*C0+18*e+2*L+2097166+3*Z₁<=7*(W-5242874)+8*l:=by
 have hp:A+P+8*e+L+10485750+Z₁<=3*W+2:=by
  clear*-a c m0 m2 pb
  omega
 have hq:A+Q+10*e+L+12582900+Z₁<=3*W+2:=by
  clear*-a b m1 m2 qb
  omega
 have hr0:A+R0+6*e+8388600+Z₁<=3*W+2:=by
  clear*-a b c m0 m1 rb
  omega
 have hu:2*A+max (2*P) (Q+R0)+16*e+L+20971500+2*Z₁<=6*W+4:=by
  clear*-hp hq hr0
  omega
 clear*-a b c h hr he k mm hu
 omega
private def uwr (D:ubN) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private theorem uAek (D:ubN) (i j:Fin 3):
  (uwr D i j).natDegree<= max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private theorem uAei (s:ubh D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*uwr D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold uwr
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private theorem uDH1 (f:Twin s):
  s.R.natDegree=0\/2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree<=2*(delta s).natDegree+
    max (2*(uwr D 2 0).natDegree) ((uwr D 2 1).natDegree+(uwr D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have id:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((uwr D 2 0)^2+uwr D 2 1*uwr D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   uAei s 2 0 _ f.p2,uAei s 2 1 _ f.q2,uAei s 1 0 _ f.r2]
  ring
 rw[f.ck] at id
 have m:=(congrArg natDegree id).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (uiH s) (pow_ne_zero 2 (udS (ueL s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (udS (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (udS _)),
  natDegree_mul (uiH s) (pow_ne_zero _ (udS _))] at m
 simp only[natDegree_pow,loc_deg] at m
 exact m
theorem FoN (f:Twin s) {ix:ℕ} (H:uj3 D ix) (M:uro D ix)
  (ct:ucD.ChartNative47 D) {c:ℕ}
  (div:(C (X^c):BiPoly (AlgebraicClosure K))∣ucH.Push.chart (1048575+ix)
   (4*(1048575+ix)+cost D) (D.f1.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) none):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*uhK D ix+3*((c-5*ix:ℕ):ℤ) <=
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn
 have h:=uAi1 s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (udS _)))
  (pow_ne_zero _ (udS _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (udS _)),natDegree_pow,natDegree_pow,loc_deg,loc_deg] at h
 have ls:=loc_sum s
 rw[low_card] at ls
 let J:=Ndom*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have dj:J.natDegree<=2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  apply Nat.add_le_add_left
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have od:=op_degree (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (OpSite s f.κ).natDegree<=_ at od
 rw[f.oe,natDegree_mul (pow_ne_zero _ (udS _)) f.en,natDegree_pow,loc_deg] at od
 have wh:=D.hWF_lo
 have ha:=H.1
 have hb:=H.2.1
 let L:=uhK D ix
 have ea:(D.gj 2).natDegree+4*ix+5242874+L<= D.W_F:=by clear*-ha;unfold L uhK;omega
 have eb:(D.gj 1).natDegree+2*ix+3145724+L<= D.W_F:=by clear*-hb;unfold L uhK;omega
 have ec:=(u07 H 0).1
 have h0:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at ec wh h h0
 have wa:=ugi.zIO ct div 2
 have wb:=ugi.zIO ct div 1
 have wc:=ugi.zIO ct div 0
 norm_num[cost,wY] at wa wb wc
 have ll:L <= ix:=min_le_left _ _
 have v:=uBTz D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (uwr D 2 0).natDegree (uwr D 2 1).natDegree (uwr D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree (c-5*ix)
  (by clear*-wh;omega) (by clear*-ls;omega) (by clear*-ea wa ll;omega) (by clear*-eb wb ll wh;omega) (by clear*-ec wc wh;omega) h0 M.1 M.2
  (uAek D 2 0) (uAek D 2 1) (uAek D 1 0) (by clear*-h;omega) (uDH1 f) (by clear*-od dj;omega)
 clear*-v
 unfold cost wY
 unfold L at v
 omega
end
end uhr
end
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" =>rootMultiplicity x (μ P)
def wkU (D:ubN):Finset L:=(Finset.univ.filter (fun j=>D.k j=1)).image point
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
theorem qDU {α:Type} [DecidableEq α] (A B:Finset α):
  (∑x∈A,if x∈B then (1:ℝ) else 0)<=(B.card:ℝ):=by
  rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_card (show A.filter (fun x=>x∈B)⊆B from
   fun _ h=>(Finset.mem_filter.mp h).2)
theorem xBY {α:Type} [Fintype α] (k:α->ℕ):
  (∑i∈Finset.univ.filter (fun i=>2<= k i),if 3<= k i then (1:ℝ) else 0)=
  ((Finset.univ.filter (fun i=>3<= k i)).card:ℝ):=by
  have e:(Finset.univ.filter (fun i=>2<= k i)).filter (fun i=>3<= k i)=
    Finset.univ.filter (fun i=>3<= k i):=by
   ext i
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   omega
  rw[<-Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one]
theorem zyB (D:ubN):
  (∑i∈ugY D,if 3<= D.k i then (1:ℝ) else 0)=(D.n3:ℝ):=by
  unfold n3 ugY
  exact xBY D.k
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
end
end Survey
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section UnitFlexDisc60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ucD ucD.N47 ucD.uc3
open ucH.Push
namespace Twin
noncomputable def we2 (e:ℕ):ℝ:=(if e=13 then 19 else if e=14 then 387/20 else 27)/3
noncomputable def uig (D:ubN) (i:I) (q e:ℕ):ℝ:=
 if utl D i/\q<=2 then 22-we2 e else 0
variable {s:ubh D} (f:Twin s)
include f
theorem uCWZ (ct:ChartNative47 D) (i:I) (hi:2<= D.k i) (cap:D.k i<=3) (d e:ℕ) (he:13<=e) (high:e<=15)
  (div:∀j,(X-C (BinaryIRSProfile.domain i))^d∣D.gj j):
  (if 0< d then wlY e else 0)+(if utl D i then wlB e d (3<=D.k i) (FIZ D i d) else 0) <=
   wlY e*(if i∈tags47 D then (1:ℝ) else 0)+
   we2 e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i):ℝ)-
    11*(if 3<= D.k i then 1 else 0))+
    (if e=14 then 182/5 else 37)*(if 3<= D.k i then 1 else 0)+
   uig D i ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain i)) e:=by
  let x:=BinaryIRSProfile.domain i
  let l:=X-C x
  let q:=(f.E*f.C0^2).rootMultiplicity x
  have nn:=u80 high
  have un:0<=we2 e:=by unfold we2;split_ifs<;>norm_num
  have exn:0<=uig D i q e:=by unfold uig we2;split_ifs<;>norm_num
  have ht:(if 0< d then wlY e else 0)<=wlY e*(if i∈tags47 D then (1:ℝ) else 0):=by
   split_ifs with v n
   ·norm_num
   ·exact False.elim (n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,
     dvd_iff_isRoot.mp ((dvd_pow_self _ v.ne').trans (div 2))⟩))
   all_goals norm_num<;>assumption
  dsimp only[q,x] at exn
  rw[add_assoc (wlY e*_),add_assoc (wlY e*_)]
  refine add_le_add ht ?_
  by_cases h3:3<= D.k i
  ·have hq:11<= q:=f.wxJ i 11
    ((pow_dvd_pow_of_dvd (loc_factor i (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ i,h3⟩)) _).trans (uhr.wrN f))
   have ed:d<=1:=by
    rw[<-Xae ct i (by omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   have hq':(11:ℝ)<= q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[if_pos h3]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   rcases show d=0\/d=1 by omega with rfl|rfl<;>norm_num[wlB,we2]<;>split_ifs<;>linarith only[hq']
  rw[if_neg h3]
  by_cases m:utl D i
  case neg=>
   rw[if_neg m]
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num<;>positivity
  rw[if_pos m]
  by_cases hd:d=0
  ·have hq:1<= q:=by
    refine f.wxJ i 1 ?_
    rw[pow_one]
    by_cases os:i∈off s
    ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
    have inc:i∈jXv s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,nf⟩),hi⟩,by omega,m⟩
    exact (loc_factor _ _ inc).trans f.VCM
   have hq':(1:ℝ)<= q:=by exact_mod_cast hq
   dsimp only[q,x] at hq'
   rw[hd]
   by_cases one:q<=2
   ·dsimp only[q,x] at one
    norm_num[wlB,uig,we2,m,one]<;>split_ifs<;>linarith only[hq']
   have h2:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   dsimp only[q,x] at h2
   refine le_trans ?_ (le_add_of_nonneg_right exn)
   norm_num[wlB,we2];split_ifs<;>linarith only[h2]
  refine le_trans ?_ (le_add_of_nonneg_right exn)
  have hh:3<= q:=f.uAiN i hi m ((dvd_pow_self _ hd).trans (div 2))
  have ht:3*d<= q:=f.qwD i hi m d div
  have hq':(3:ℝ)<= q:=by exact_mod_cast hh
  have ht':3*(d:ℝ)<= q:=by exact_mod_cast ht
  dsimp only[q,x] at hq' ht'
  by_cases d1:d=1
  ·norm_num[wlB,we2,d1,h3]<;>split_ifs<;>linarith only[hq']
  by_cases deep:FIZ D i d
  ·have s0:(3:ℝ)*d<=q:=by exact_mod_cast f.uBkN i hi d deep div
   dsimp only[q,x] at s0
   norm_num[wlB,we2,hd,d1,deep]
   split_ifs<;>linarith only[s0]
  norm_num[wlB,we2,hd,d1,deep]
  have d2:(2:ℝ)<=d:=by exact_mod_cast (by omega:2<=d)
  split_ifs<;>linarith only[hq',ht',d2]
end Twin
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open Twin (we2 uig)
def uk6 (x:Option L):ℝ:=
 let z:ℝ:=ueJ t.tier.e
 let n:ℝ:=Fintype.card (↥t.labels)
 let p:=wage t.P t.Q (target D) (wfg D T)
 let η:=ue3 t.tier.e
 6*(z/n)*(∑i,(we4 W₀ H₀ 4 h₀ t.P t.Q x i:ℝ))+
 6*(z/n)*η*(∑i,(p x i:ℝ))+29*(token D x:ℝ)-3*(η+3)^2*(token D x:ℝ)+
 uhc t.tier.e*(wrp W₀ t.tier.G a x:ℝ)-
 (wsH W₀ H₀ t.tier.J t.tier.e h₀ A x:ℝ)-
 3*(z/n)^2*(∑i,∑j,wos W₀ t.tier.G H₀ a h₀ t.P t.Q p (token D) x i j)
theorem uAlZ (j:I) (kj:2<= D.k j):
  let x:=some (point j)
  t.uk6 x=
  umF (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
   (up W₀ t.P t.Q x) (dn t.Q x) (we4 W₀ H₀ 4 h₀ t.P t.Q x)
   (wage t.P t.Q (target D) (wfg D T) x) (wrp W₀ t.tier.G a x):=by
  simp only[uk6,umF,wos,wsH,token,wnw,badge,if_pos kj,Nat.cast_one,mul_one]
private theorem uDib {f:BiPoly L} (x:L) (fd:f.natDegree<=5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬OrdinaryOrder (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree<=5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,<-coe_evalRingHom,<-coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree<=1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem zir (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  (j:I) (hj:2<= D.k j):
  ∃d:ℕ,(∀k,(X-C (BinaryIRSProfile.domain j))^d∣D.gj k)/\
   t.uk6 (some (point j))<=(if 0<d then wlY t.tier.e else 0)+
    (if utl D j then wlB t.tier.e d (3<=D.k j) (FIZ D j d) else 0):=by
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.uAZz NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=wfl b.hn
  have p:=t.uBAm NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=uBPS (D:=D) (ix:=ix) j hj
  have fp:0<d->((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
    rw[shiftBi,wxs,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (point j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have exactOrd:¬3<=D.k j->¬OrdinaryOrder (N47.sf D j) 5\/¬OrdinaryOrder (N47.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold N47.sf N47.sh at exactOrd
  rw[shiftBi,shiftBi,wxs] at exactOrd
  have third:d=3->¬OrdinaryOrder (((D.f0.map μ).map (shifted (point j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine uDib (f:=(D.f0.map μ).map (shifted (point j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2<=d)).trans (VNj j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,uc9,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,<-coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have q:=b.uBCa NL t.tier.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3<=D.k j) exactOrd third sl recov
  simp only[uBPU] at q
  simp only[uAm0,uxO] at q
  rw[t.uAlZ j hj]
  exact ⟨d,VNj j fac,q⟩
include NL in
theorem uAl3 (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2<= D.k j):
  t.uk6 (some (point j))<=
   wlY t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   we2 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3<= D.k j then 1 else 0))+
    (if t.tier.e=14 then 182/5 else 37)*(if 3<= D.k j then 1 else 0)+
   uig D j ((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)) t.tier.e:=by
  obtain ⟨d,div,fee⟩:=t.zir NL clear j hj
  exact fee.trans (f.uCWZ t.ct j hj (t.cap j) d t.tier.e t.tier.low t.tier.high div)
end Survey
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.uAYp
open Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
section
variable {R:Type} [CommRing R] [IsDomain R] [CharP R 2]
omit [IsDomain R] in
theorem bracket {a b u v x y δ r s:R}
  (l:x*r+a*s=δ*u) (m:y*r+b*s=δ*v) (P Q:R):
 (x*b+a*y)*(r*Q+δ*P)=δ*(a*(y*P+v*Q)+b*(x*P+u*Q)):=by
 linear_combination b*Q*l+a*Q*m-CharTwo.two_eq_zero (R:=R)*(a*b*Q*s)
theorem discriminant {a b c l m n q p r U δ ξ:R} (P Q π:R)
 (hd:δ≠0) (ha:p^2*U=δ*(a*n+c*l)) (hb:q^2*U=δ*(a*m+b*l))
 (hc:r^2*U=δ*(b*n+c*m)) (pay:p^2+q*r=δ*ξ)
 (mb:π^2∣b) (mm:π^2∣m)
 (H:π^5∣a*P^4+b*P^2*Q^2+c*Q^4)
 (F:π^5∣l*P^4+m*P^2*Q^2+n*Q^4):
 π^9∣(ξ*U*Q^4)^2:=by
 let h:=a*P^4+b*P^2*Q^2+c*Q^4
 let f:=l*P^4+m*P^2*Q^2+n*Q^4
 let k:=a*m+b*l
 have eq:(ξ*U)^2=(a*n+c*l)^2+k*(b*n+c*m):=by
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw[<-mul_pow,<-mul_assoc,<-pay,mul_pow,add_pow_char _ _ 2,mul_pow]
  unfold k
  linear_combination (p^2*U+δ*(a*n+c*l))*ha+r^2*U*hb+δ*(a*m+b*l)*hc
 have ae:(a*n+c*l)*Q^4=(a*f+h*l)+k*(P^2*Q^2):=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(a*l*P^4+(a*m+b*l)*P^2*Q^2)
 have be:(b*n+c*m)*Q^4=(b*f+h*m)+k*P^4:=by
  unfold h f k
  linear_combination -CharTwo.two_eq_zero (R:=R)*(b*m*P^2*Q^2+(a*m+b*l)*P^4)
 have out:(ξ*U*Q^4)^2=(a*f+h*l)^2+k*(b*f+h*m)*Q^4:=by
  rw[mul_pow,eq,add_mul,<-mul_pow,ae,add_pow_char _ _ 2,
   show k*(b*n+c*m)*(Q^4)^2=k*((b*n+c*m)*Q^4)*Q^4 by ring,be]
  linear_combination CharTwo.two_eq_zero (R:=R)*(k^2*P^4*Q^4)
 rw[out]
 apply dvd_add
 ·have d:π^5∣a*f+h*l:=dvd_add (dvd_mul_of_dvd_right F _) (dvd_mul_of_dvd_left H _)
  have y:=pow_dvd_pow_of_dvd d 2
  rw[<-pow_mul] at y
  exact dvd_trans (pow_dvd_pow _ (by decide:9<=5*2)) y
 have u:π^2∣k:=dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_left mb _)
 have v:π^7∣b*f+h*m:=by
  apply dvd_add
  ·rw[show (7:ℕ)=2+5 by decide,pow_add];exact mul_dvd_mul mb F
  rw[show (7:ℕ)=5+2 by decide,pow_add];exact mul_dvd_mul H mm
 rw[show (9:ℕ)=2+7 by decide,pow_add]
 exact dvd_mul_of_dvd_left (mul_dvd_mul u v) _
end
end ProximityPrize.SubmissionBinaryLower.uAYp
end UnitFlexDisc60
section UnitFlexSingle60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open ujA
set_option maxHeartbeats 3000000
private theorem u1D {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:ubN) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[ulj,ubN.A0sh,ubN.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem mid60 (j:I) (kj:2<=D.k j) (m:utl D j):
 X^2∣zMM j (D.gj 1).derivative/\X^2∣zMM j ((D.Pj 1).comp (X^2)):=by
 rw[uxO,uxO]
 have hd:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 1).derivative:=by
  obtain ⟨u,e⟩:=m.1
  rw[e,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 refine ⟨hd,?_⟩
 have g:=(pow_dvd_pow _ (by omega:2<=2*D.k j-2)).trans
   (u7s (D:=D) j 2 (.inr (.inl rfl)))
 rw[(u5W D (D.y j)).1] at g
 exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp g
theorem uBPR (j:I) (r:K[X]):
 (zMM j r).eval 0=ι (r.eval (BinaryIRSProfile.domain j)):=by
 change (taylor (ι (BinaryIRSProfile.domain j)) (r.map ι)).eval 0=_
 rw[taylor_eval,zero_add,eval_map_apply]
theorem uDjS (j:I) {r:K[X]} (hr:r≠0):zMM j r≠0:=by
 intro e
 have h:=(uxO j (r.natDegree+1) r).mp (by rw[e];exact dvd_zero _)
 have le:=natDegree_le_of_dvd h hr
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at le
 omega
variable {s:ubh D} (f:Twin s)
theorem noC60 (j:I) (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):
 ¬(X-C (BinaryIRSProfile.domain j))^2∣f.C0:=by
 intro h
 have v:=f.wxJ j (2*2) (by rw[pow_mul];exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
 omega
theorem uBAH (j:I) (kj:2<=D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):s.U_eval j≠0:=by
 let x:=BinaryIRSProfile.domain j
 let l:=X-C x
 intro z
 have hp:j∈planeIndices s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
 have hi:j∈ueL s:=Finset.mem_filter.mpr ⟨hp,kj⟩
 by_cases dz:(delta s).eval x=0
 ·have rz:s.R.eval x=0:=by
   rw[show s.R.eval x=(delta s).eval x*D.y j from uvu s hp,dz,zero_mul]
  have rn:s.R.derivative.eval x≠0:=by
   have u:=dR (RingHom.id K) x s ((vroot _ _ (uiH s)).mpr (by simpa using dz)) (by simpa using rz)
   simpa using u
  have t:(D.gj 2).eval x=0:=by
   have u:=congrArg (fun p:K[X]=>p.eval x) (uk2 s 2)
   rw[derivative_mul] at u
   change ((D.gj 2).derivative*s.R+D.gj 2*s.R.derivative).eval x=
    (delta s*((D.Pj 2).comp (X^2))).eval x at u
   rw[eval_add,eval_mul,rz,mul_zero,zero_add,eval_mul,eval_mul,dz,zero_mul] at u
   exact (mul_eq_zero.mp u).resolve_right rn
  have y:=f.uAiN j kj m (dvd_iff_isRoot.mpr t)
  omega
 have gd:l∣loc (ueL s):=loc_factor _ _ hi
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣Ndom:=by
   rw[loc_split s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,uc9,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact uA8e _ _ _ _ _ m.1 m.2
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[<-pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (ueL s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (ueL s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 apply noC60 f j one
 refine f.u8i (u:=2) x f.md ?_ (ujw j)
 rw[loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
theorem uCGL (j:I) (P Q:L[X]):
 form (Push.chart W₀ H₀ h₀ (some (point j))) 4 P Q=
 zMM j (D.gj 2)*P^4+zMM j (D.gj 1)*P^2*Q^2+zMM j (D.gj 0)*Q^4:=by
 rw[u5q]
 norm_num[form,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_C]
<;>ring
theorem uCGK (j:I) (P Q:L[X]):
 let u:=fun k=>zMM j (D.gj k).derivative*P+zMM j ((D.Pj k).comp (X^2))*Q
 form ((D.f0.map μ).map (shifted (point j))) 5 P Q=u 2*P^4+u 1*P^2*Q^2+u 0*Q^4:=by
 intro u
 unfold u
 rw[D.uwq,Fin.sum_univ_three]
 simp only[form,Finset.sum_range_succ,coeff_map,coeff_add,coeff_C_mul_X_pow,ulj,
   zMM,RingHom.comp_apply]
 norm_num<;>ring
theorem uCbQ (j:I) (kj:2<=D.k j) (m:utl D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2)
 (P Q:L[X]) (qe:Q.eval 0≠0) (hit:P.eval 0=ι (D.y j)*Q.eval 0)
 (H:X^5∣form (Push.chart W₀ H₀ h₀ (some (point j))) 4 P Q)
 (F:X^5∣form ((D.f0.map μ).map (shifted (point j))) 5 P Q):False:=by
 let τ:=zMM j
 let G:=fun k=>τ (D.gj k)
 let B:=fun k=>τ (D.gj k).derivative
 let M:=fun k=>τ ((D.Pj k).comp (X^2))
 let J:=fun k=>B k*P+M k*Q
 let U:=τ s.R*Q+τ (delta s)*P
 let ξ:=loc (ueL s)^2*loc (off s)^4*f.C0
 have sy (k:Fin 3):B k*τ s.R+G k*τ s.R.derivative=τ (delta s)*M k:=by
  have d:=uk2 s k
  rw[derivative_mul] at d
  simpa only [B,G,M,delta,_root_.map_add,_root_.map_mul] using congrArg τ d
 have br (i k:Fin 3) (z:K[X]) (sq:z^2=(D.gj i*D.gj k).derivative):
    (τ z)^2*U=τ (delta s)*(G i*J k+G k*J i):=by
  rw[<-_root_.map_pow,sq,derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  exact uAYp.bracket (sy i) (sy k) P Q
 have ck:(τ f.p)^2+τ f.q*τ f.r=τ (delta s)*τ ξ:=by
  unfold ξ
  simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,mul_assoc] using congrArg τ f.ck
 obtain ⟨hd,hm⟩:=mid60 j kj m
 have mm:X^2∣J 1:=dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hm _)
 rw[uCGL] at H
 rw[uCGK] at F
 have nine:=uAYp.discriminant P Q X (uDjS j (uiH s))
   (br 2 0 _ f.p2) (br 2 1 _ f.q2) (br 1 0 _ f.r2) ck
   ((uxO j _ _).mpr m.1) mm H F
 have un:U.eval 0≠0:=by
  have nn:ι (s.U_eval j)≠0:=(_root_.map_ne_zero_iff ι ι.injective).mpr (uBAH f j kj m one)
  have eq:U.eval 0=ι (s.U_eval j)*Q.eval 0:=by
   unfold U τ
   rw[eval_add,eval_mul,eval_mul,uBPR,uBPR,hit,U_eval,delta,eval_comp,eval_pow,eval_X,
    _root_.map_add,_root_.map_mul]
   ring
  rw[eq];exact mul_ne_zero nn qe
 have cp:IsCoprime X (U*Q^4):=by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow]
  exact mul_ne_zero un (pow_ne_zero _ qe)
 rw[mul_assoc,mul_pow] at nine
 have raw:(X-C (BinaryIRSProfile.domain j))^9∣ξ^2:=by
  rw[<-uxO,_root_.map_pow]
  exact cp.pow.dvd_of_dvd_mul_right nine
 have tail:(X-C (BinaryIRSProfile.domain j))^1∣f.C0^2:=by
  refine f.u8i (u:=8) _ f.md ?_ (ujw j)
  apply dvd_trans raw
  rw[loc_split s]
  exact ⟨loc (low D)^8*loc (ueL s)^4,by unfold ξ;ring⟩
 rw[pow_one] at tail
 have oo:j∈off s:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj,?_⟩
  intro on
  exact uBAH f j kj m one (Finset.mem_filter.mp on).2
 have ee:=(loc_factor _ _ oo).trans (Twin.Cool.Link.Root.u1a.zsp f)
 have v:=f.wxJ j 3 (by rw[show (3:ℕ)=1+2 from rfl,pow_add,pow_one];exact mul_dvd_mul ee (pow_dvd_pow_of_dvd ((prime_X_sub_C _).dvd_of_dvd_pow tail) 2))
 omega
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.five60 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h f B:L[X][X]} {e g:ℕ} {P Q:I-> L[X]}
  {a p:I->ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e<=15)
  (pr:h.map (evalRingHom 0)≠0) (no:∀U V:L[X],V.eval 0≠0->U.eval 0=x*V.eval 0->
   X^5∣form h 4 U V->X^5∣form f 5 U V->False)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X^2∣A₂) (h0:X^4∣h.eval (C x))
  (fd:f.natDegree<=5) (rk:X^(2*g)∣r)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g<=6:=by
 have tr:=wnq (w:=4) v.hd v.hit (zSd src pr x)
 by_cases gh:1<g
 ·have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
   rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  refine VOm (v.repair (u:=0) (c:=0+1) (fun _=>pr) tr (fun _=>rfl) ?_)
    (by omega) v.room he (by norm_num) (.inr (.inl gh))
  intro _
  simp only[zjE,pow_zero,map_one,one_mul]
  exact qBH N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 have bd:∀i,p i=1->a i<=4:=by
  intro i hit
  have h0:(P i).eval 0=x*(Q i).eval 0:=by
   by_contra bad
   simp only[v.hit i,if_neg bad] at hit
   contradiction
  have qe:(Q i).eval 0≠0:=by
   intro z
   rw[z,mul_zero] at h0
   exact (v.pq i).elim (fun u=>u h0) (fun u=>u z)
  by_contra! hi
  have hh:X^5∣form h 4 (P i) (Q i):=by
   rw[v.eq i] at hi
   apply dvd_trans (pow_dvd_pow _ (Nat.succ_le_of_lt hi))
   simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
  apply no _ _ qe h0 hh
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have yf:=(wxk (v.pq i) h0 (ye i)).1
  have paid:=zbP (h:=h) (k:=5) qe (v.qn i) (ye i) v.hd.le hh
  have pp:=paid.mul (usU N yf).1
  exact pp
 exact uBlv (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)) bd v.room he (by omega)
  (uBNx N src b0 h0 pr fd v.hd.le v.pq ye slo v.hit)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
open Twin (we2 uig)
set_option maxHeartbeats 1800000
include NL in
private theorem zsI (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2<= D.k j)
  (small:utl D j/\(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2):
  t.uk6 (some (point j))<=6:=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.uAZz NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=wfl b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.uAiN j hj m ((dvd_pow_self _ nz).trans (VNj j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[<-fac] at pr
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(uBPU (D:=D) (ix:=ix) j).mpr m
  have q:=b.five60 NL t.tier.high pr (uCbQ (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
  rwa [t.uAlZ j hj]
include NL in
theorem uBGJ (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2<= D.k j):
  t.uk6 (some (point j))<=
   wlY t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   we2 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3<= D.k j then 1 else 0))+
    (if t.tier.e=14 then 182/5 else 37)*(if 3<= D.k j then 1 else 0):=by
  by_cases small:utl D j/\(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)<=2
  case neg =>
   have u:=t.uAl3 NL clear f j hj
   rw[uig,if_neg small,add_zero] at u
   exact u
  obtain ⟨m,one⟩:=small
  have nonpeak:¬3<= D.k j:=by
   intro bad
   have hh:=f.wxJ j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,bad⟩)) _).trans (uhr.wrN f))
   omega
  have q:=t.zsI NL clear f j hj ⟨m,one⟩
  have mn:1<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by
   refine f.wxJ j 1 ?_
   rw[pow_one]
   by_cases os:j∈off s
   ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
   have inc:j∈jXv s:=Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨by
    by_contra nf
    exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,m⟩
   exact (loc_factor _ _ inc).trans f.VCM
  have mn':(1:ℝ)<=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast mn
  rw[if_neg nonpeak]
  refine q.trans ?_
  have nn:=u80 t.tier.high
  have cn:0<=wlY t.tier.e*(if j∈tags47 D then (1:ℝ) else 0):=mul_nonneg nn (by split<;>norm_num)
  rw[mul_zero,sub_zero,mul_zero,add_zero]
  apply le_trans _ (le_add_of_nonneg_left cn)
  unfold we2
  split_ifs<;>linarith only[mn']
include NL in
theorem FNf (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2<= D.k j) (e:t.tier.e=14):
  let k:ℕ:=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j)
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (point j))<=(156:ℝ)/25*((q:ℝ)-11*(if 3<=D.k j then 1 else 0))+
    (182:ℝ)/5*(if 3<=D.k j then 1 else 0)+(189:ℝ)/200*((k-k%2:ℕ):ℝ):=by
  intro k q
  have kc:0<=((k-k%2:ℕ):ℝ):=Nat.cast_nonneg _
  by_cases pk:3<=D.k j
  ·have first:=t.uBGJ NL clear f j hj
   have m:11<=q:=f.wxJ j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.wrN f))
   have mr:(11:ℝ)<=q:=by exact_mod_cast m
   obtain ⟨d,div,fee⟩:=t.zir NL clear j hj
   have one:d<=1:=by
    rw[<-Xae t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   rcases show d=0\/d=1 by omega with rfl|rfl <;>
    rw[if_pos pk]<;>norm_num[e,pk,wlB,wlY] at fee ⊢ <;>
    split_ifs at fee<;>linarith only[fee,mr,kc]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  by_cases small:utl D j/\q<=2
  ·have fee:=t.zsI NL clear f j hj small
   have mn:1<=q:=by
    refine f.wxJ j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
    have inc:j∈jXv s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (loc_factor _ _ inc).trans f.VCM
   have mr:(1:ℝ)<=q:=by exact_mod_cast mn
   linarith only[fee,mr,kc]
  obtain ⟨d,div,fee⟩:=t.zir NL clear j hj
  have nn:0<=(q:ℝ):=Nat.cast_nonneg _
  by_cases marks:utl D j
  case neg=>
   norm_num[e,wlY,marks] at fee
   linarith only[fee,nn,kc]
  have three:3<=q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)<=q:=by exact_mod_cast three
  by_cases dz:d=0
  ·subst d
   norm_num[e,wlY,marks,wlB] at fee
   linarith only[fee,qr,kc]
  have kd:d<=k:=(le_rootMultiplicity_iff D.ucc).mpr (div 2)
  have qd:3*d<=q:=f.qwD j hj marks d div
  have qdr:3*(d:ℝ)<=q:=by exact_mod_cast qd
  rcases eq_or_lt_of_le (Nat.one_le_of_lt (Nat.pos_of_ne_zero dz)) with de|de
  ·subst d
   norm_num [e,wlY,marks,pk,wlB] at fee
   norm_num at qdr
   linarith only[fee,qr,kc]
  have kk:2*d<=3*(k-k%2):=by omega
  have kr:2*(d:ℝ)<=3*((k-k%2:ℕ):ℝ):=by exact_mod_cast kk
  have db:(2:ℝ)<=d:=by exact_mod_cast (by omega:2<=d)
  have out:t.uk6 (some (point j))<=(387:ℝ)/20*d:=by
   norm_num[e,wlY,marks,pk,wlB,dz,show d≠1 by omega] at fee
   split_ifs at fee<;>linarith only[fee,db]
  linarith only[out,qdr,kr]
include NL in
theorem qjr (clear:∀j:I,2<= D.k j-> T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2<= D.k j) (e:t.tier.e=13):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.uk6 (some (point j))<=6*((q:ℝ)-11*(if 3<=D.k j then 1 else 0))+
    37*(if 3<=D.k j then 1 else 0):=by
  intro q
  obtain ⟨d,div,fee⟩:=t.zir NL clear j hj
  have hd:0<=(d:ℝ):=Nat.cast_nonneg _
  by_cases pk:3<=D.k j
  ·have m:11<=q:=f.wxJ j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.wrN f))
   have mr:(11:ℝ)<=q:=by exact_mod_cast m
   have one:d<=1:=by
    rw[<-Xae t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (div 2)
   rcases show d=0\/d=1 by omega with rfl|rfl <;>
    rw[if_pos pk]<;>norm_num[e,pk,wlB,wlY] at fee ⊢ <;>
    split_ifs at fee<;>linarith only[fee,mr]
  rw[if_neg pk]
  norm_num only[Nat.cast_zero,mul_zero,sub_zero,add_zero]
  have nonneg:0<=(q:ℝ):=Nat.cast_nonneg _
  by_cases mt:utl D j
  case neg=>
   simp only[if_neg mt,add_zero] at fee
   have nonpos:(if 0<d then wlY t.tier.e else 0)=0:=by simp[e,wlY]
   rw[nonpos] at fee
   linarith only[fee,nonneg]
  by_cases dz:d=0
  ·subst d
   by_cases qs:q<=2
   ·have pay:=t.zsI NL clear f j hj ⟨mt,qs⟩
    have mn:1<=q:=by
     refine f.wxJ j 1 ?_
     rw[pow_one]
     by_cases os:j∈off s
     ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.zsp f)) _
     have inc:j∈jXv s:=Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by
      by_contra nf
      exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,mt⟩
     exact (loc_factor _ _ inc).trans f.VCM
    have mr:(1:ℝ)<=q:=by exact_mod_cast mn
    linarith only[pay,mr]
   have mr:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   norm_num[e,mt,wlB] at fee
   linarith only[fee,mr]
  have lo:3*d<=q:=f.qwD j hj mt d div
  have lr:3*(d:ℝ)<=q:=by exact_mod_cast lo
  have pos:(0:ℝ)<d:=by exact_mod_cast Nat.pos_of_ne_zero dz
  by_cases one:d=1
  ·subst d
   norm_num[e,mt,pk,wlB,wlY] at fee
   have lower:(3:ℝ)<=q:=by exact_mod_cast (by omega:3<=q)
   linarith only[fee,lower]
  by_cases deep:FIZ D j d
  ·norm_num[e,mt,pk,wlB,wlY,dz,one,deep,Nat.pos_of_ne_zero dz] at fee
   linarith only[fee,lr]
  by_cases two:d=2
  ·subst d
   norm_num[e,mt,pk,wlB,wlY,deep] at fee
   have lower:(6:ℝ)<=q:=by exact_mod_cast (by omega:6<=q)
   linarith only[fee,lower]
  norm_num[e,mt,pk,wlB,wlY,dz,one,two,deep,Nat.pos_of_ne_zero dz] at fee
  linarith only[fee,lr]
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSingle60
section UnitFlexLowSingle60
section EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I-> L[X]}
  {a p:I->ℕ} {x:L} {z:ℝ}
theorem uDiL {F:BiPoly L} (low:X^2∣F.coeff 1)
 (bad:¬ucD.OrdinaryOrder F 3):
 ¬X^3∣F.eval 0\/¬X^3∣F.eval X:=by
 by_contra! z
 have zz:X^3∣F.coeff 0:=by simpa [coeff_zero_eq_eval_zero] using z.1
 have aux (p:BiPoly L):p.divX.eval X * X+p.coeff 0=p.eval X:=by
  simpa only[eval_add,eval_C,eval_mul,eval_X] using congrArg (fun b:BiPoly L=>b.eval X) (divX_mul_X_add p)
 have eq:F.eval X=F.divX.divX.divX.eval X * X^3+F.coeff 2*X^2+F.coeff 1*X+F.coeff 0:=by
  rw[<-aux F,<-aux F.divX,<-aux F.divX.divX]
  norm_num only[coeff_divX]
  ring
 have box:=z.2
 rw[eq] at box
 have one:X^3∣F.coeff 1*X:=by
  rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one]
  exact mul_dvd_mul low dvd_rfl
 have tj:X^3∣F.coeff 2*X^2:=by
  exact (dvd_add_right (dvd_mul_left _ _)).mp ((dvd_add_left one).mp ((dvd_add_left zz).mp box))
 rw[show (3:ℕ)=1+2 by decide,pow_add] at tj
 have tl:X^1∣F.coeff 2:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp tj
 apply bad
 intro i j e
 have j2:j<=2:=by omega
 interval_cases j
 ·exact X_pow_dvd_iff.mp zz i (by omega)
 ·exact X_pow_dvd_iff.mp low i (by omega)
 ·exact X_pow_dvd_iff.mp tl i (by omega)
theorem uBPa (fd:f.natDegree<=5)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (bad:¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 3)
 (fc:X^2∣(f.comp (C (C x)+X)).coeff 1):Trial f 5 P Q p 2:=by
 have choose:∃T:L[X],T.eval 0=x/\¬X^3∣f.eval T:=by
  rcases uDiL fc bad with l|r
  ·refine ⟨C x,eval_C,?_⟩
   simpa only[eval_comp,eval_add,eval_C,eval_X,add_zero] using l
  refine ⟨C x+X,by simp,?_⟩
  simpa only[eval_comp,eval_add,eval_C,eval_X] using r
 obtain ⟨T,te,no⟩:=choose
 right
 refine ⟨T,?_,?_,by rw[te];exact hit⟩
 ·rw[wtf _ _ _ fd]
  intro h;exact no (h ▸ dvd_zero _)
 rw[wtf _ _ _ fd]
 have nn:f.eval T≠0:=by intro h;exact no (h ▸ dvd_zero _)
 by_contra! h
 apply no
 simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 3<=(f.eval T).rootMultiplicity 0 by omega)
theorem uCWA [Infinite L] (r:Repair h B e P Q a p w 0 0 0)
 (sh:uwB P Q p) (fd:f.natDegree<=5)
 (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)) (tr:Trial f 5 P Q p 2)
 (alt:(∃i,p i=1/\a i<=3)\/(jXy P Q p/\∀i,p i=1->4<=a i)):
 uqx h B e P Q a p 0<=uiI e:=by
 have cap (i:I):3*a i+0+0*p i<=capW a p 0 0 i:=by unfold capW wuw;omega
 have pm (i:I):2*p i<=capW a p 0 0 i:=by unfold capW wuw;omega
 have data:Inputs h B 4 e P Q a a (capW a p 0 0):=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 rcases alt with sm|⟨th,tall⟩
 ·have q:=data.uAt6 pm sh sm r.trial (ue3 e) (ueJ e/Fintype.card I)
    (by unfold ue3;split_ifs<;>norm_num)
  have fee:3*(ue3 e)^2*((1:ℝ)/2)+6*ue3 e*(3/2)<=uiI e:=by
   unfold ue3 uiI;split_ifs<;>norm_num
  norm_num[uqx] at q ⊢
  linarith only[q,fee]
 have pm3(i:I):3*p i<=capW a p 0 0 i:=by
  have h:p i=0\/p i=1:=by
   rcases tr with h|⟨_,_,_,e⟩
   ·exact .inl (h i)
   rw[e];split <;>simp
  have:=tall i
  unfold capW wuw
  omega
 have q:=data.uB7f pm3 th r.trial fd pay tr (ue3 e) (ueJ e/Fintype.card I)
  (by unfold ue3;split_ifs<;>norm_num)
 have fee:3*(ue3 e)^2*((1:ℝ)/3)+6*ue3 e*2<=uiI e:=by
  unfold ue3 uiI;split_ifs<;>norm_num
 norm_num[uqx] at q ⊢
 linarith only[q,fee]
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end EarlierProof
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" =>FractionRing L[X]
local notation "φ" =>algebraMap L[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} [Fintype I] {h H f B:L[X][X]} {e d₀ g w c:ℕ} {P Q:I-> L[X]}
  {a p:I->ℕ} {x:L} {z:ℝ}
include N in
theorem Bench.uCWB [Nonempty I] [Infinite L] (v:Bench h B e P Q a p x g)
  (he:e<=15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (ex:¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 3\/¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree<=5) (fp:0<d₀->f.map (evalRingHom 0)≠0)
  (cl:0<d₀->∀i,(Q i).eval 0≠0) (rk:X^(2*g)∣r) (nz:g=0-> (r.eval 0) ≠ 0)
  (y:I-> FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (reward:ℝ) (r14:e=14-> reward=0) (paid:reward=0\/reward=1/\A₄.eval 0=0/\(B.coeff e).eval 0=0/\∀i,(Q i).eval 0≠0):
  uqx h B e P Q a p g+reward<=uiI e+(0:ℝ)+
   (if e=13 then (18:ℝ) else if e=14 then 387/20 else 27)*d₀:=by
 obtain ⟨v',eq,_⟩:=v.toWall.reduce fac
 have unique:=uCEa N src ex fe v.pq ye slo v.hit
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have fa(hd:0<d₀)(i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  have qe:=cl hd i
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=zbP (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 have nn:(0:ℝ)<=0:=le_rfl
 have lift (fee:uqx h B e P Q a p g<=unT e+(0:ℝ)+
      (if e=13 then (18:ℝ) else if e=14 then 387/20 else 27)*d₀):
    uqx h B e P Q a p g+reward<=uiI e+(0:ℝ)+
      (if e=13 then (18:ℝ) else if e=14 then 387/20 else 27)*d₀:=by
   have r1:reward<=1:=by rcases paid with u|⟨u,_⟩<;>rw[u]<;>norm_num
   have rz:reward<=(if e=14 then (0:ℝ) else 1):=by split;exact (r14 ‹_›).le;exact r1
   unfold uiI unT at *
   split_ifs at * <;>linarith only[fee,r1,rz]
 by_cases lo:0<d₀
 ·apply lift
  by_cases cc:X^3∣h.eval (C x)
  ·have bb:X∣A₂:=by
    have h2:h.coeff 2=A₂:=by rw[src];simp[coeff_C_mul,coeff_X_pow]
    rw[<-h2,fac,coeff_C_mul]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
   have ho:=wgZ x src bb cc
   have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
    rw[fe,X_pow_dvd_iff]
    intro i hi
    rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
   have via:=uBPa (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
   exact v.VaH he fac pr (wnq (w:=4) v'.hd v.hit (zSd (VVt src fac) pr x))
    (.inl lo) nn (ρ:=1/2) (.inr (.inr ⟨rfl,rfl,unique bb cc⟩)) fd fp (fun _=>fa lo) (fun _=>via)
  have no:¬X^2∣H.eval (C x):=by
   intro k
   apply cc
   rw[fac,eval_mul,eval_C,show (3:ℕ)=1+2 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow _ lo) k
  exact v.VaH he fac pr (wnq (w:=1) v'.hd v.hit ⟨C x,eval_C,no⟩)
   (.inl lo) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp (fun _=>fa lo) (by intro h;omega)
 have dz:d₀=0:=by omega
 subst d₀
 have same:h=H:=by simpa using fac
 subst H
 have base:unT e<=unT e+(0:ℝ)+ (if e=13 then (18:ℝ) else if e=14 then 387/20 else 27)*(0:ℕ):=by
  rw[Nat.cast_zero,mul_zero,add_zero]
  exact le_add_of_le_of_nonneg le_rfl nn
 by_cases two:X^2∣h.eval (C x)
 case neg=>
  apply lift
  have tr:=wnq (w:=1) v.hd v.hit ⟨C x,eval_C,two⟩
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·exact (uCV8 (v.repair (fun _=>pr) tr (fun _=>rfl) (by omega))).trans base
  exact v.VaH he fac pr tr (.inr gg) nn (ρ:=1) (.inl ⟨rfl,rfl⟩) fd fp (by intro h;omega) (by intro;omega)
 by_cases thick:X∣A₂/\X^3∣h.eval (C x)
 case neg=>
  have s:∃T:L[X],T.eval 0=x/\¬X^3∣h.eval T:=by
   by_cases e:X^3∣h.eval (C x)
   ·exact uDa7 src (fun w=>thick ⟨w.1,e⟩)
   exact ⟨C x,eval_C,e⟩
  have fan:=uDa0 N src two thick fe fd v.hd.le v.pq ye slo v.hit
  have tr:=wnq (w:=2) v.hd v.hit s
  rcases Nat.eq_zero_or_pos g with rfl|gg
  ·have rr:Repair h B e P Q a p 2 0 0 0:=v.repair (fun _=>pr) tr (fun _=>rfl) (by omega)
   by_cases lb:∀i,p i=1->a i<=2
   ·apply lift
    refine le_trans ?_ base
    obtain ⟨S,c,k⟩:=fan
    exact uCWC rr ⟨S,c,k⟩ lb
   push Not at lb
   obtain ⟨i,ip,hi⟩:=lb
   have qn:(Q i).eval 0≠0:=by
    have hit:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[v.hit,ne] at ip
    rcases v.pq i with t|t
    ·exact right_ne_zero_of_mul (hit ▸ t)
    exact t
   have high3:high 3 (V(y i) h):=(zbP (h:=h) (k:=a i) qn (v.qn i) (ye i) v.hd.le (kh i)).down hi
   have twoFan:=uDa1 N src two thick fe fd v.hd.le v.pq ye slo v.hit ⟨i,ip,high3⟩
   have light:uqx h B e P Q a p 0+reward<=uiI e:=by
    by_cases small:e=13
    ·subst e
     have taller (k:I) (kp:p k=1) (n:ℕ) (lb:n<=a k):high n (V(y k) h):=by
      have q:(Q k).eval 0≠0:=by
       have hit:(P k).eval 0=x*(Q k).eval 0:=by by_contra ne;simp[v.hit,ne] at kp
       rcases v.pq k with t|t
       ·exact right_ne_zero_of_mul (hit ▸ t)
       exact t
      exact (zbP (h:=h) (k:=a k) q (v.qn k) (ye k) v.hd.le (kh k)).down lb
     have r:=uCeh N rr src two thick fe fe3 fe5 fd v.hd.le v.pq ye slo v.hit ⟨i,ip,high3⟩ taller (nz rfl) recov
      (ueJ 13/Fintype.card I) reward (by
       rcases paid with eq|⟨eq,lo,hi,qu⟩
       ·exact .inl eq
       exact .inr ⟨eq,pr,by rw[src];simp[coeff_C_mul,coeff_X_pow,lo],hi,qu⟩)
     simpa only [uqx,uiI,ue3,if_pos,Nat.cast_zero,mul_zero,add_zero] using r
    have bill:2*(ue3 e)^2+12*ue3 e<=uiI e:=by
     simp [ue3,uiI,small];split_ifs<;>norm_num
    rcases paid with paid|⟨rfl,low,top,qu⟩
    ·rw[paid,add_zero]
     exact uCWG (F:=uiI e) (W:=2) rr (by decide) twoFan
      (.inr (.inr (.inr rfl))) (.inl (by norm_num))
      (by linarith only[bill])
    let M:=capW a p 0 0
    have cap (j:I):3*a j+2*0+0*p j<=M j:=by unfold M capW wuw;omega
    have pm (j:I):2*p j<=M j:=by unfold M capW wuw;omega
    have data:Inputs h B 4 e P Q a a M:=by
     have same:demand a p 0 0=a:=by funext j;simp[demand]
     simpa only [same,pow_zero,map_one,one_mul] using rr.inputs cap
    have low':(h.coeff 4).eval 0=0:=by rw[src];simp[coeff_C_mul,coeff_X_pow,low]
    have fee:=data.uDhw pm twoFan tr (c:=0) (V:=0) (fun j=>by simp)
     (by omega) v.hd pr low' top qu (ue3 e) (ueJ e/Fintype.card I)
     (by unfold ue3;split_ifs<;>norm_num)
    norm_num [uqx,M] at fee ⊢
    linarith only[fee,bill]
   exact light.trans (by rw[Nat.cast_zero,mul_zero,add_zero];linarith only[nn])
  apply lift
  exact v.VaH he fac pr tr (.inr gg) nn (ρ:=3/4) (.inr (.inl ⟨rfl,rfl,rfl,fan⟩)) fd fp (by intro h;omega) (by intro;omega)
 have ne:A₄.eval 0≠0:=by
  intro a4
  apply pr
  have a2:A₂.eval 0=0:=by simpa only[X_dvd_iff,coeff_zero_eq_eval_zero] using thick.1
  have a0:=thick.2
  have h0:X∣h.eval (C x):=(dvd_pow_self _ (by decide:3≠0)).trans a0
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,src] at h0
  simp [a4,a2] at h0
  simp [src,a4,a2,h0]
 have lift':unT e<=uiI e:=by unfold unT uiI;split_ifs<;>norm_num
 have r0:reward=0:=paid.resolve_right (fun h=>ne h.2.1)
 rw[r0,add_zero]
 have sh:=unique thick.1 thick.2
 have tr:=wnq (w:=4) v.hd v.hit (zSd src pr x)
 have ho:=wgZ x src thick.1 thick.2
 have fc:X^2∣(f.comp (C (C x)+X)).coeff 1:=by
  rw[fe,X_pow_dvd_iff]
  intro i hi
  rw[coeff_derivative,ho (i+1) 0 (by omega),zero_mul]
 have tf:=uBPa (P:=P) (Q:=Q) (x:=x) (f:=f) fd v.hit (ex.resolve_right (fun no=>no ho)) fc
 have fa' (i:I):X^(a i)∣form f 5 (P i) (Q i):=by
  by_cases qi:(Q i).eval 0=0
  ·have pn:=(v.pq i).resolve_right (not_not.mpr qi)
   have nn:(form h 4 (P i) (Q i)).eval 0≠0:=by
    rw[qvc h 4 _ _ _ qi,show h.coeff 4=A₄ by rw[src];simp[coeff_C_mul,coeff_X_pow]]
    exact mul_ne_zero ne (pow_ne_zero _ pn)
   have zero:a i=0:=(v.eq i).trans (rootMultiplicity_eq_zero (p:=form h 4 (P i) (Q i)) (x:=(0:L)) nn)
   rw[zero,pow_zero]
   exact one_dvd _
  apply ziA (v.qn i) (ye i) fd
  rw[slo i]
  have yf:high 0 (y i):=divreg qi (by rw[ye i];exact high.basic _)
  have paid:=zbP (h:=h) (k:=a i) qi (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 rcases Nat.eq_zero_or_pos g with rfl|gg
 ·have rr:Repair h B e P Q a p 4 (2*0) 0 0:=v.repair (u:=0) (c:=0) (fun _=>pr) tr (fun _=>rfl) (by omega)
  have alt:(∃i,p i=1/\a i<=3)\/(jXy P Q p/\∀i,p i=1->4<=a i):=by
   by_cases sm:∃i,p i=1/\a i<=3
   ·exact .inl sm
   have tall:∀i,p i=1->4<=a i:=by
    intro i hi
    exact by have q:¬a i<=3:=fun h=>sm ⟨i,hi,h⟩;omega
   exact .inr ⟨v.uDyt N src (ex.resolve_right (fun no=>no ho)) thick.1 fe fe3 fe5 fd fc ye slo kh sh tall,tall⟩
  refine (uCWA rr sh fd fa' tf alt).trans ?_
  simp only[Nat.cast_zero,mul_zero,add_zero]
  exact le_rfl
 have core:=v.VaH he fac pr tr (.inr gg) nn (ρ:=1/2) (.inr (.inr ⟨rfl,rfl,sh⟩))
   fd fp (fun _=>fa') (fun _=>tf)
 exact le_trans core (by gcongr)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" =>algebraMap K L
local notation "μ" =>mapRingHom ι
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'-> L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" =>(1048575+ix)
local notation "H₀" =>(4*(1048575+ix)+cost D)
local notation "h₀" =>(D.f1.map μ)
set_option maxHeartbeats 2000000
include NL in
theorem uCWD (j:I) (hj:D.k j=1)
  (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (reward:ℝ) (paid:reward=0\/reward=1/\(μ (D.gj 2)).eval (point j)=0/\t.tier.e=13/\μ (D.gj 2)∣A.coeff 13):
  ∃d:ℕ,(C (X^d):BiPoly L)∣Push.chart W₀ H₀ h₀ (some (point j))/\
   t.uk6 (some (point j))+reward<=uiI t.tier.e+
    (if t.tier.e=13 then (18:ℝ) else if t.tier.e=14 then 387/20 else 27)*d:=by
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp
   (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:Bench (Push.chart W₀ H₀ h₀ x) (Push.chart W₀ t.tier.J A x) t.tier.e
    (up W₀ t.P t.Q x) (dn t.Q x)
    (we4 W₀ H₀ 4 h₀ t.P t.Q x)
    (wage t.P t.Q (target D) (wfg D T) x) (ι (D.y j)) (wrp W₀ t.tier.G a x):=by
   apply t.frame.uApn _ _ _ t.tier.low
   ·intro i
    rw[wage,zhK,u0n,wo8,if_pos (Or.inr ⟨hj,cl⟩)]
   intro i
   have r:=t.raw NL x i
   have tp:tord (μ T) x=0:=by
    apply rootMultiplicity_eq_zero
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
   rw[tp,mul_zero,pow_zero,one_mul] at r
   exact r
  obtain ⟨d,u,fac,pr⟩:=wfl b.hn
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.VsI (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨m,mk,_,_,one⟩:=t.ct.low j (by omega)
  have ex:¬OrdinaryOrder (N47.sf D j) 3\/¬OrdinaryOrder (N47.sh D j) 3:=by
   have smaller (g:BiPoly L) (o:OrdinaryOrder g 3):OrdinaryOrder g (m+1):=by
    intro i k h
    exact o i k (by omega)
   exact one.imp (fun u e=>u (smaller _ e)) (fun u e=>u (smaller _ e))
  have fe:=t.ct.fe j 0
  have fe3:=t.ct.fe j 1
  have fe5:=t.ct.fe j 2
  unfold N47.sf N47.sh at ex fe fe3 fe5
  rw[shiftBi,shiftBi,wxs] at ex fe fe3 fe5
  have fp:0<d->((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
    rw[shiftBi,wxs,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (point j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have clQ:0<d->∀i,(dn t.Q x i).eval 0≠0:=by
   intro hd i
   let x₀:=point j
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have hy:(h₀).map (evalRingHom x₀)=0:=by
    unfold x₀
    rw[<-VXS,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul]
   have nh:((h₀).coeff 4).eval x₀=0:=by
    have k:=congrArg (fun q:L[X]=>q.coeff 4) hy
    simpa only [coeff_map,coe_evalRingHom,coeff_zero] using k
   have tc:(μ T).eval x₀≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   obtain ⟨R,br,_,_,cp⟩:=t.clean i
   have rn:R.eval x₀≠0:=(zbo cp x₀).resolve_right (by rw[eval_mul,nh,zero_mul];simp)
   have bz:(R*μ T).eval x₀≠0:=by rw[eval_mul];exact mul_ne_zero rn tc
   obtain ⟨m,hm⟩:=br
   rw[hm,eval_mul] at bz
   change eval 0 (taylor x₀ (t.Q i))≠0
   rw[taylor_eval,zero_add]
   exact left_ne_zero_of_mul bz
  have ev:(zMM j (D.gj 2)).eval 0=(μ (D.gj 2)).eval (point j):=by
   change eval 0 (taylor (point j) (μ (D.gj 2)))=_
   rw[taylor_eval,zero_add]
  have rebate:reward=0\/reward=1/\(zMM j (D.gj 2)).eval 0=0/\
     ((Push.chart W₀ t.tier.J A x).coeff t.tier.e).eval 0=0/\∀i,(dn t.Q x i).eval 0≠0:=by
   rcases paid with u|⟨u,vx,he,div⟩
   ·exact .inl u
   refine .inr ⟨u,ev.trans vx,?_,?_⟩
   ·unfold x
    rw[Push.chart,coeff_map,he]
    change (taylor (point j) _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
   intro i
   have tx:(μ T).eval (point j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0
    rw[eval_map_apply]
    exact (_root_.map_ne_zero_iff ι ι.injective).mpr cl
   have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn:R.eval (point j)≠0:=by
    refine (zbo cop (point j)).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   change eval 0 (taylor (point j) (t.Q i))≠0
   rw[taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have q:=b.uCWB NL t.tier.high fac pr (u5q j) ex fe fe3 fe5 (natDegree_map_le.trans t.ct.fc) fp clQ rk (by
    intro e
    rw[eval_pow]
    apply pow_ne_zero
    intro h
    have hn:(chart W₀ t.tier.G a x).coeff 0≠0:=by
     have gd:(chart W₀ t.tier.G a x).natDegree=0:=Nat.eq_zero_of_le_zero (natDegree_map_le.trans t.frame.sheet.gd)
     rw[<-gd]
     exact leadingCoeff_ne_zero.mpr (wkL t.frame.sheet.gn W₀ t.tier.G x).1
    exact (Nat.ne_of_gt ((rootMultiplicity_pos hn).mpr h)) e) y ye sl recov reward (by intro u;rcases paid with x|x;exact x;have:=x.2.2.1;omega) rebate
  dsimp only[x] at q fac
  refine ⟨d,⟨u,fac⟩,?_⟩
  have H:¬2<=D.k j:=by omega
  simpa only [uk6,uqx,wos,wsH,token,wnw,badge,if_neg H,Nat.cast_zero,
   mul_zero,add_zero,sub_zero] using q
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexLowSingle60
end

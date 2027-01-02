import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertEarth51
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:= high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ ugW
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
lemma fTr {x:L} (c:¬token D (some x)=1)
  {A:Finset I} (a:∀i∈A,2≤ D.k i):VH x (loc A)≠0:=by
  rw[loc,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i b
  rw[aum,Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
  apply sub_ne_zero.mpr
  intro e
  apply c
  change x=DJ i at e
  rw[token,e,a8Y,a6p,if_pos (a i b)]
lemma iXv {s:pX D} (f:DF s)
  (x:L) (a:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x)):
  (X-C x)^(3*c)∣μ (atw s f.κ):=by
  let J:=jF*(D.gj 1*s.R^2+D.gj 0*(s.p.comp (X^2))^2)
  have b:(X-C x)^c∣μ J:=by
   unfold J
   rw[map_mul,map_add,map_mul,map_mul]
   exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (cQE x a 1) _)
     (dvd_mul_of_dvd_left (cQE x a 0) _)) _
  have e:μ (atw s f.κ)=op (μ (D.gj 2)) (μ f.κ) (μ J):=by
   change (op (D.gj 2) f.κ J).map ι=op _ _ _
   simp only[op,coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
     hasseDeriv_map,derivative_map]
  obtain⟨A,u⟩:=cQE x a 2
  obtain⟨B,v⟩:=b
  rw[e,u,v,ujV.u0w,mul_comm 3 c,pow_mul]
  exact dvd_mul_right _ _
lemma iDF {x:L} (p:L[X]) (n:p.eval x≠0):IsCoprime (X-C x) p:=by
  exact(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun z=>n (dvd_iff_isRoot.mp z))
lemma iuZ {x:L} (p:K[X]) (n:VH x p≠0):IsCoprime (X-C x) (μ p):=by
  rw[aum] at n
  rw[coe_mapRingHom]
  exact iDF (p.map ι) n
lemma jaf {s:pX D} (f:DF s)
  (x:L) (a:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x))
  (d:¬token D (some x)=1):
  (X-C x)^(3*c)∣μ (f.E*f.C0^2):=by
  have n:VH x (loc (ueL s))≠0:=fTr (A:=ueL s) d
   (fun i p=>(Finset.mem_filter.mp p).2)
  have b:IsCoprime (X-C x) (μ (loc (ueL s))):=
   iuZ _ n
  have e:=iXv f x a
  rw[f.oe,map_mul,map_pow] at e
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((b.pow_left.pow_right).dvd_of_dvd_mul_left e) _
def ah3.aA2 (D:kA):Finset L:=(Finset.univ.filter (fun j=>D.k j=1)).image DJ
end ugi
end
end ubr
end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:= high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ ugW
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open uhr
variable {s:pX D} {r U:K[X]}
section
def b03 (D:kA) (T r U:K[X]):=
  12*r.natDegree+7*U.natDegree+18*T.natDegree+5*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5*Df D T
structure aGI (f:DF s) (T r U:K[X]) where
  p:K[X]
  q:K[X]
  eq:f.E*f.C0^2=p*q
  clean:IsCoprime p (loc (ugY D))
  support:∀x:L,VH x r≠0->VH x T≠0->VH x p≠0
  deg:b03 D T r U+q.natDegree=f.E.natDegree+2*f.C0.natDegree
lemma cvv (f:DF s) (V:f.C0.derivative=0) (j:uh7 D T) (o:aDZ D T)
  (S:adH D)
  (g:∀i:I,D.k i=1->T.eval (BinaryIRSProfile.domain i)=0->Nonempty (aDS D T (X-C (BinaryIRSProfile.domain i))))
  (J:r≠0) (N:U≠0) (w:U∣r^98000)
  (M:IsCoprime r T) (B:IsCoprime r (loc (ugY D))) (d:r^12*U^7∣f.E*f.C0^2):
  Nonempty (aGI f T r U):=by
  obtain⟨A,e,R,vd⟩:=epA f V j o S g
  let h:=EuclideanDomain.gcd T (D.gj 0)
  have n:h∣T:=EuclideanDomain.gcd_dvd_left _ _
  have G:h≠0:=ne_zero_of_dvd_ne_zero j.tn n
  have p:IsCoprime (r^12*U^7) T:=M.pow_left.mul_left
   (M.pow_left.of_isCoprime_of_dvd_left w).pow_left
  have r2:IsCoprime (r^12*U^7) (T^18*h^5*(loc A)^5):=
   (p.pow_right.mul_right (p.of_isCoprime_of_dvd_right n).pow_right).mul_right
    (p.of_isCoprime_of_dvd_right e).pow_right
  obtain⟨q,l⟩:=r2.mul_dvd d vd
  refine⟨⟨_,q,l,?_,?_,?_⟩⟩
  ·have t:=ctE j
   exact(B.pow_left.mul_left (B.pow_left.of_isCoprime_of_dvd_left w).pow_left).mul_left
    ((t.pow_left.mul_left (t.of_isCoprime_of_dvd_left n).pow_left).mul_left
     (t.of_isCoprime_of_dvd_left e).pow_left)
  ·intro x O Q
   have H {q:K[X]} (d:q∣T):VH x q≠0:=fun v=>Q (dId v d)
   have W:VH x U≠0:=by
    intro u
    have z:=dId u w
    rw[map_pow] at z
    exact pow_ne_zero _ O z
   simp only[map_mul,map_pow]
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ O) (pow_ne_zero _ W))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Q) (pow_ne_zero _ (H n))) (pow_ne_zero _ (H e)))
  ·have a:=mul_ne_zero (pow_ne_zero 12 J) (pow_ne_zero 7 N)
   have b:=mul_ne_zero (pow_ne_zero 18 j.tn) (pow_ne_zero 5 G)
   have c:=mul_ne_zero b (pow_ne_zero 5 (Ox A))
   have F:q≠0:=by
    intro z
    rw[z,mul_zero] at l
    exact mul_ne_zero f.en (pow_ne_zero _ f.cn) l
   have m:=congrArg natDegree l
   rw[natDegree_mul (mul_ne_zero a c) F,natDegree_mul a c,natDegree_mul b (pow_ne_zero _ (Ox A)),
    natDegree_mul (pow_ne_zero _ J) (pow_ne_zero _ N),natDegree_mul (pow_ne_zero _ j.tn) (pow_ne_zero _ G),
    natDegree_mul f.en (pow_ne_zero _ f.cn)] at m
   simp only[natDegree_pow,ada,R] at m
   unfold b03
   unfold h at m
   omega
end
namespace aGI
variable {f:DF s} (m:aGI f T r U)
section
lemma iNN {p q:K[X]} (b:p*q≠0) (x:L) (a:VH x p≠0):
  ordK(x,p*q)=ordK(x,q):=by
  have n:μ (p*q)≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr b
  rw[map_mul] at n ⊢
  rw[aum] at a
  rw[rootMultiplicity_mul n,rootMultiplicity_eq_zero (show (μ p).eval x≠0 from a),zero_add]
lemma eCl (x:L) (a:VH x m.p≠0):
  ordK(x,f.E*f.C0^2)=ordK(x,m.q):=by
  have n:=mul_ne_zero f.en (pow_ne_zero 2 f.cn)
  rw[m.eq] at n ⊢
  exact iNN n x a
lemma finite (h:adH D) (l:uh7 D T)
  (b:∃V:K[X],D.gj 2=U*V/\IsCoprime r V)
  (x:L) (j:¬token D (some x)=1)
  (a:(C (X^c):BiPoly L)∣RG W₀ H₀ h₀ (some x)):
  3*c≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by
  by_cases d:VH x r=0
  ·have k:=eC7 b x a d;omega
  by_cases g:VH x T=0
  ·have k:=jcl h l x a g;omega
  have n:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  have e:3*c≤ ordK(x,f.E*f.C0^2):=(le_rootMultiplicity_iff n).mpr (jaf f x a j)
  rw[m.eCl x (m.support x d g)] at e
  omega
lemma b1j (i:I) (a:i∈ugY D):
  rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2)=ordK(DJ i,m.q):=by
  have n:VH (DJ i) m.p≠0:=by
   apply((amh _ _).mp m.clean (DJ i)).resolve_right
   rw[aum,DJ,eval_map_apply]
   have r:eval (BinaryIRSProfile.domain i) (loc (ugY D))=0:=dvd_iff_isRoot.mp
     (atn i _ a)
   rw[r,map_zero]
   exact not_not.mpr rfl
  rw[←m.eCl _ n,DJ,coe_mapRingHom,←eq_rootMultiplicity_map (ι).injective]
end
section
lemma cQL (W:Finset L) (q:K[X]):
  (∑x∈W,ordK(x,q))≤ q.natDegree:=by
  have le:W⊆W∪(μ q).roots.toFinset:=Finset.subset_union_left
  have a:(μ q).roots.toFinset⊆W∪(μ q).roots.toFinset:=Finset.subset_union_right
  have k:=cTX _ (μ q) a
  rw[coe_mapRingHom,natDegree_map] at k
  exact(Finset.sum_le_sum_of_subset le).trans k.le
lemma aiz (W:Finset L) (d:∀x∈W,¬token D (some x)=1):
  (∑x∈W,ordK(x,m.q))+
  (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤ m.q.natDegree:=by
  let B:=(ugY D).image DJ
  have a:Disjoint W B:=by
   apply Finset.disjoint_left.mpr
   intro x c b
   obtain⟨i,u,rfl⟩:=Finset.mem_image.mp b
   apply d _ c
   rw[token,a8Y,a6p,if_pos (Finset.mem_filter.mp u).2]
  have q:=cQL (W∪B) m.q
  rw[Finset.sum_union a] at q
  have p:(∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))=
    ∑x∈B,ordK(x,m.q):=by
   unfold B
   rw[Finset.sum_image cug.injOn]
   exact Finset.sum_congr rfl m.b1j
  rwa [p]
end
end aGI
end ugi
end
end ubr
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:= high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ubr jZ
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:pX D} {t:K[X]}
open ubr.HE.Iu.NO.uez Ew.Ns
private lemma lhV (W e L l R O G d P Q g A B C x y z j E f:ℕ)
  (u:5242874≤ W)
  (k:G+O+l=2097152)
  (a:A+4*e+5242874+L+f≤ W) (b:B+2*e+3145724+L+f≤ W) (c:C+1048574+f≤ W)
  (m0:x≤ W)
  (n:y+2*(1048575+e)+A+4*(1048575+e)+1048575≤2*W+1)
  (o:z+4*(1048575+e)+A+4*(1048575+e)+1048575+L≤2*W+1)
  (v:P≤ max (A+x) (C+z))
  (w:Q≤ max (A+y) (B+z))
  (D:g≤ max (B+x) (C+y))
  (h:d+2*G+4*O+j+5*e+6*1048575≤2*W+1)
  (s:R=0\/2*(d+2*G+4*O+j)+2*R≤2*d+max (2*P) (Q+g))
  (p:4*G+E≤2*A+2097152+max (B+2*R) (C+2*d)):
  E+2*j+18*e+2*L+2097166+3*f≤7*(W-5242874)+8*l:=by
 have q:A+P+8*e+L+10485750+f≤3*W+2:=by
  clear*-a c m0 o v
  omega
 have r:A+Q+10*e+L+12582900+f≤3*W+2:=by
  clear*-a b n o w
  omega
 have m:A+g+6*e+8388600+f≤3*W+2:=by
  clear*-a b c m0 n D
  omega
 have t:2*A+max (2*P) (Q+g)+16*e+L+20971500+2*f≤6*W+4:=by
  clear*-q r m
  omega
 clear*-a b c h s p k u t
 omega
private def uwr (D:kA) (i j:Fin 3):=D.gj i*Mi D j+D.gj j*Mi D i
private lemma frn (D:kA) (i j:Fin 3):
  (uwr D i j).natDegree≤ max ((D.gj i).natDegree+(Mi D j).natDegree)
   ((D.gj j).natDegree+(Mi D i).natDegree):=
 (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
private lemma frk (s:pX D) (i j:Fin 3) (z:K[X])
  (h:z^2=(D.gj i*D.gj j).derivative):z^2*s.R=delta s*uwr D i j:=by
 have g:(D.gj i*s.R).derivative=delta s*Mi D i:=uk2 s i
 have t:(D.gj j*s.R).derivative=delta s*Mi D j:=uk2 s j
 rw[h,derivative_mul]
 rw[derivative_mul] at g t
 unfold uwr
 linear_combination D.gj j*g+D.gj i*t-D.gj i*D.gj j*s.R.derivative*CharTwo.two_eq_zero (R:=K[X])
private lemma mj3 (f:DF s):
  s.R.natDegree=0\/2*((delta s).natDegree+2*(ueL s).card+4*(off s).card+f.C0.natDegree)+
   2*s.R.natDegree≤2*(delta s).natDegree+
    max (2*(uwr D 2 0).natDegree) ((uwr D 2 1).natDegree+(uwr D 1 0).natDegree):=by
 by_cases z:s.R=0
 ·exact .inl (by rw[z,natDegree_zero])
 right
 have a:(f.p^2+f.q*f.r)^2*s.R^2=(delta s)^2*((uwr D 2 0)^2+uwr D 2 1*uwr D 1 0):=by
  rw[add_pow_char _ _ 2,mul_pow,add_mul,mul_add,
   show (f.p^2)^2*s.R^2=(f.p^2*s.R)^2 from (mul_pow _ _ _).symm,
   show f.q^2*f.r^2*s.R^2=(f.q^2*s.R)*(f.r^2*s.R) by ring,
   frk s 2 0 _ f.p2,frk s 2 1 _ f.q2,frk s 1 0 _ f.r2]
  ring
 rw[f.ck] at a
 have m:=(congrArg natDegree a).le.trans
  ((natDegree_mul_le).trans (Nat.add_le_add (le_refl _)
   ((natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le))))
 have t:=mul_ne_zero (uiH s) (pow_ne_zero 2 (Ox (ueL s)))
 have o:=mul_ne_zero t (pow_ne_zero 4 (Ox (off s)))
 rw[natDegree_mul (pow_ne_zero _ (mul_ne_zero o f.cn)) (pow_ne_zero _ z),
  natDegree_pow,natDegree_mul o f.cn,natDegree_mul t (pow_ne_zero _ (Ox _)),
  natDegree_mul (uiH s) (pow_ne_zero _ (Ox _))] at m
 simp only[natDegree_pow,ada] at m
 exact m
lemma cNn (f:DF s) {ix:ℕ} (H:uj3 D ix) (M:uro D ix)
  (d:Ew.adH D) {c:ℕ}
  (a:(C (X^c):BiPoly (AlgebraicClosure K))∣Gy.Push.RG (1048575+ix)
   (4*(1048575+ix)+cost D) (D.f1.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) none):
  (f.E.natDegree:ℤ)+2*f.C0.natDegree +18*ix+2*uhK D ix+3*((c-5*ix:ℕ):ℤ) ≤
   7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by
 have n:f.p^2+f.q*f.r≠0:=by
  rw[f.ck]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH s)
   (pow_ne_zero _ (Ox _))) (pow_ne_zero _ (Ox _))) f.cn
 have h:=ftK s H n f.p2 f.q2 f.r2
 rw[f.ck,natDegree_mul (mul_ne_zero (mul_ne_zero (uiH s)
  (pow_ne_zero _ (Ox _))) (pow_ne_zero _ (Ox _))) f.cn,
  natDegree_mul (mul_ne_zero (uiH s) (pow_ne_zero _ (Ox _)))
  (pow_ne_zero _ (Ox _)),natDegree_mul (uiH s)
  (pow_ne_zero _ (Ox _)),natDegree_pow,natDegree_pow,ada,ada] at h
 have l:=bPM s
 rw[awS] at l
 let J:=jF*(D.gj 1*s.R^2+D.gj 0*(delta s)^2)
 have u:J.natDegree≤2097152+max ((D.gj 1).natDegree+2*s.R.natDegree)
   ((D.gj 0).natDegree+2*(delta s).natDegree):= by
  refine natDegree_mul_le.trans ?_
  rw[UZ]
  apply Nat.add_le_add_left
  apply(natDegree_add_le _ _).trans
  apply max_le_max
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  exact natDegree_mul_le.trans (by rw[natDegree_pow])
 have e:=ccd (D.gj 2) f.κ J (D.gj 2).natDegree J.natDegree le_rfl f.kd le_rfl
 change (atw s f.κ).natDegree≤_ at e
 rw[f.oe,natDegree_mul (pow_ne_zero _ (Ox _)) f.en,natDegree_pow,ada] at e
 have b:=D.hWF_lo
 have A:=H.1
 have B:=H.2.1
 let L:=uhK D ix
 have w:(D.gj 2).natDegree+4*ix+5242874+L≤ D.W_F:=by clear*-A;unfold L uhK;omega
 have z:(D.gj 1).natDegree+2*ix+3145724+L≤ D.W_F:=by clear*-B;unfold L uhK;omega
 have g:=(u07 H 0).1
 have j:=uvy D 0
 simp only[wY,Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero] at g b h j
 have m:=ugi.cQW d a 2
 have o:=ugi.cQW d a 1
 have t:=ugi.cQW d a 0
 norm_num[cost,wY] at m o t
 have k:L ≤ ix:=min_le_left _ _
 have v:=lhV D.W_F ix L (D.n0+D.n1) s.R.natDegree
  (off s).card (ueL s).card (delta s).natDegree
  (uwr D 2 0).natDegree (uwr D 2 1).natDegree (uwr D 1 0).natDegree
  (D.gj 2).natDegree (D.gj 1).natDegree (D.gj 0).natDegree
  (Mi D 0).natDegree (Mi D 1).natDegree (Mi D 2).natDegree
  f.C0.natDegree f.E.natDegree (c-5*ix)
  (by clear*-b;omega) (by clear*-l;omega) (by clear*-w m k;omega) (by clear*-z o k b;omega) (by clear*-g t b;omega) j M.1 M.2
  (frn D 2 0) (frn D 2 1) (frn D 1 0) (by clear*-h;omega) (mj3 f) (by clear*-e u;omega)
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:= high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
open ProximityPrize.SubmissionBinaryLower.Gy
open Gj Od DF.acG.acd.afC
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Om RatK} (N:Ra (F:=K) d)
open ufD Module ug1 SV
local notation "L" => AlgebraicClosure K
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
open Ns Ns.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace ah3
section
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
lemma fTf {α:Type} [DecidableEq α] (A B:Finset α):
  (∑x∈A,if x∈B then (1:ℝ) else 0)≤(B.card:ℝ):=by
  rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Finset.card_le_card (show A.filter (fun x=>x∈B)⊆B from
   fun _ h=>(Finset.mem_filter.mp h).2)
lemma iM6 {α:Type} [Fintype α] (k:α->ℕ):
  (∑i∈Finset.univ.filter (fun i=>2≤ k i),if 3≤ k i then (1:ℝ) else 0)=
  ((Finset.univ.filter (fun i=>3≤ k i)).card:ℝ):=by
  have e:(Finset.univ.filter (fun i=>2≤ k i)).filter (fun i=>3≤ k i)=
    Finset.univ.filter (fun i=>3≤ k i):=by
   ext i
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   omega
  rw[←Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one]
lemma dyH (D:kA):
  (∑i∈ugY D,if 3≤ D.k i then (1:ℝ) else 0)=(D.n3:ℝ):=by
  unfold n3 ugY
  exact iM6 D.k
end
section
variable {ix b:ℕ} {a A:BiPoly L} (t:ah3 D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open jZ uhr HE.Iu.NO.uez
variable {s:pX D} {r U:K[X]}
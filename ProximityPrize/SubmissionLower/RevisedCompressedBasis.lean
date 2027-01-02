import ProximityPrize.SubmissionLower.LegacyPart031
import Mathlib.RingTheory.Localization.FractionRing
set_option linter.all false
set_option Elab.async false
/-!
A lower degree bound for the evaluation of a spanning family.
Write m = d - t and λ = n + k - 2T. Use the two Popov forms only
to order s ≤ m. A power of Y through degree m can be corrected
modulo the s-th power of the matching divisor by subtracting a
polynomial of degree at most s in Y. Expand the correction in the
Popov basis and discard the polynomial parts of its coefficients.
Those parts already evaluate to multiples of the divisor. What
remains has degree at infinity at most sλ after division. The
original power has the same bound as soon as mk ≤ s(T + λ).
The small Popov family and the corrected powers span, so this
shortening preserves all the linear systems used on the curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace bd8.gfi.rRN
open Polynomial
open scoped Polynomial Classical
variable{L:Type*} [Field L]
local notation "F" => dVZ L
local notation "U" => bdH L
local notation "ι" => algebraMap L[X] (dVZ L)
def Short(z:F)(b:ℕ):Prop:=
 ∃d v:L[X],d≠0∧v.natDegree≤d.natDegree+b∧ι d*z=ι v
variable{b c:ℕ}{u v:dVZ L}
theorem small{x:L[X]}(h:x.natDegree≤b):Short (ι x) b:=
 ⟨1,x,one_ne_zero,by simpa using h,by simp⟩
theorem Short.mul(hu:Short u b)(hv:Short v c):Short (u*v) (b+c):=by
 obtain⟨x,y,hx,hy,hu⟩:=hu
 obtain⟨z,w,hz,hw,hv⟩:=hv
 refine⟨x*z,y*w,mul_ne_zero hx hz,?_,?_⟩
 · rw[natDegree_mul hx hz]
   exact natDegree_mul_le.trans (by omega)
 rw[map_mul,map_mul,←hu,←hv]
 ring
theorem Short.add(hu:Short u b)(hv:Short v b):Short (u+v) b:=by
 obtain⟨x,y,hx,hy,hu⟩:=hu
 obtain⟨z,w,hz,hw,hv⟩:=hv
 refine⟨x*z,y*z+x*w,mul_ne_zero hx hz,?_,?_⟩
 · rw[natDegree_mul hx hz]
   exact natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)))
 rw[map_mul,map_add,map_mul,map_mul,←hu,←hv]
 ring
theorem Short.sub(hu:Short u b)(hv:Short v b):Short (u-v) b:=by
 rw[sub_eq_add_neg]
 obtain⟨d,w,hd,hw,hv⟩:=hv
 exact hu.add ⟨d,-w,hd,by rwa[natDegree_neg],by rw[mul_neg,hv,map_neg]⟩
theorem Short.poly{x:L[X]}(h:Short (ι x) b):x.natDegree≤b:=by
 obtain⟨d,w,hd,hw,h⟩:=h
 rw[←map_mul] at h
 have he:d*x=w:=IsFractionRing.injective L[X] F h
 rcases eq_or_ne x 0 with rfl|hx
 · simp
 rw[←he,natDegree_mul hd hx] at hw
 omega
theorem decompose(z:F):∃q:L[X],Short (z-ι q) 0:=by
 obtain⟨x,y,hy,rfl⟩:=IsFractionRing.div_surjective L[X] z
 have hn:=nonZeroDivisors.ne_zero hy
 have hv:ι y≠0:=(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr hn
 refine⟨x/y,y,x%y,hn,natDegree_le_of_degree_le ?_,?_⟩
 · rw[Nat.add_zero]
   exact(degree_mod_lt _ hn).le.trans degree_le_natDegree
 rw[mul_sub,mul_div_cancel₀ _ hv,←map_mul,←map_sub]
 exact congrArg ι (by rw[sub_eq_iff_eq_add,EuclideanDomain.mod_add_div])
variable{ι₀:Type*}
structure nOW(L:Type*) [Field L] (ι₀:Type*) where
 use:ι₀→ bdH L →ₐ[dVZ L] dVZ L
 root:ι₀→ L[X]
 nonzero:∀i,root i≠0
def nOW.atP(a:nOW L ι₀)(i:ι₀)(p:U):F:=
 a.use i p/ι (a.root i)
def nOW.acv(a:nOW L ι₀)(p:U):Prop:=
 ∀i, ∃q:L[X],a.atP i p=ι q
def nOW.ready(a:nOW L ι₀)(h:ℕ)(p:U):Prop:=
 a.acv p∧ ∀i,Short (a.atP i p) h
variable{a:nOW L ι₀}{p q:bdH L}{h:ℕ}
@[simp] theorem eval_sum (a:nOW L ι₀) (i:ι₀) (p q:U):
  a.atP i (p+q)=a.atP i p+a.atP i q:=by simp[nOW.atP,add_div]
@[simp] theorem eval_sub (a:nOW L ι₀) (i:ι₀) (p q:U):
  a.atP i (p-q)=a.atP i p-a.atP i q:=by simp[nOW.atP,sub_div]
@[simp] theorem eval_smul (a:nOW L ι₀) (i:ι₀) (p:U) (x:F):
  a.atP i (x•p)=x*a.atP i p:=by simp[nOW.atP,smul_eq_mul,mul_div_assoc]
theorem nOW.acv.add(hp:a.acv p)(hq:a.acv q):a.acv (p+q):=by
 intro i
 obtain⟨x,hx⟩:=hp i
 obtain⟨y,hy⟩:=hq i
 exact⟨x+y,by rw[eval_sum,hx,hy,map_add]⟩
theorem nOW.acv.sub(hp:a.acv p)(hq:a.acv q):a.acv (p-q):=by
 intro i
 obtain⟨x,hx⟩:=hp i
 obtain⟨y,hy⟩:=hq i
 exact⟨x-y,by rw[eval_sub,hx,hy,map_sub]⟩
theorem nOW.acv.smul(hp:a.acv p)(x:L[X]):a.acv (ι x•p):=by
 intro i
 obtain⟨y,hy⟩:=hp i
 exact⟨x*y,by rw[eval_smul,hy,map_mul]⟩
theorem nPk:a.acv 0:=fun _=>⟨0,by simp[nOW.atP]⟩
theorem nPh:Short (0:F) h:=⟨1,0,one_ne_zero,by simp,by simp⟩
theorem abL{S:Set U}(hS:∀x∈S,a.ready h x)
  (hp:p∈Submodule.span F S):
  ∃r∈Submodule.span F S,a.acv r∧ ∀i,Short (a.atP i (p-r)) h:=by
 suffices hh:∀c:F, ∃r∈Submodule.span F S,a.acv r ∧
   ∀i,Short (a.atP i (c•p-r)) h from by simpa using hh 1
 induction hp using Submodule.span_induction with
 | mem x hx=>
  intro c
  obtain⟨q,hq⟩:=decompose c
  refine⟨ι q•x,Submodule.smul_mem _ _ (Submodule.subset_span hx),
   (hS x hx).1.smul q,fun i=> ?_⟩
  rw[←sub_smul,eval_smul]
  simpa using hq.mul ((hS x hx).2 i)
 | zero=>
  intro c
  exact⟨0,Submodule.zero_mem _,nPk,fun i=>by simpa[nOW.atP] using
   (nPh (L:=L) (h:=h))⟩
 | add x y _ _ hx hy=>
  intro c
  obtain⟨p,hp,hp',hp''⟩:=hx c
  obtain⟨q,hq,hq',hq''⟩:=hy c
  refine⟨p+q,Submodule.add_mem _ hp hq,hp'.add hq',fun i=> ?_⟩
  rw[smul_add,add_sub_add_comm,eval_sum]
  exact(hp'' i).add (hq'' i)
 | smul b x _ hx=>
  intro c
  rw[←mul_smul]
  exact hx (c*b)
local notation "Y" => (MvPolynomial.X (0:Fin 4) : bdH L)
def pairs(v w:L[X]×L[X])(s:ℕ):Finset U:=
 (ggd s 0 0 0).image (gf9 v w s 0)
def powers(L:Type*)[Field L](d:ℕ):Set (bdH L):=
 {u | ∃i≤d,u=(MvPolynomial.X 0)^i}
theorem aOP(x:L[X])(i:ℕ):
  k1f (1,-x)^i=(Y-MvPolynomial.C (ι x))^i:=by
 simp[k1f,sub_eq_add_neg]
theorem nO8{r t:L[X]×L[X]}(hd:r.1*t.2-r.2*t.1≠0)(s:ℕ):
  Submodule.span F (pairs r t s:Set U)=Submodule.span F (powers L s):=by
 have he:(pairs ((1,0):L[X]×L[X]) (0,1) s:Set U)=powers L s:=by
  ext x
  rw[pairs,Finset.mem_coe,Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j,k,l⟩,hi,rfl⟩
    simp only[gfN,Nat.sub_zero] at hi
    have:j=0:=by omega
    have:k=0:=by omega
    have:l=0:=by omega
    subst j k l
    exact⟨i,hi.1,by simp[gf9,k1f]⟩
  · rintro ⟨i,hi,rfl⟩
    exact⟨(i,0,0,0),by simp[gfN,hi],by simp[gf9,k1f]⟩
 rw[←he,pairs,pairs,ggb hd (Nat.zero_le _)]
 exact(ggb (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) (Nat.zero_le s)).symm
theorem nPe(x:L[X]){i s:ℕ}(hi:i≤ s):
  (Y-MvPolynomial.C (ι x))^i∈Submodule.span F (powers L s):=by
 rw[←nO8 (r:=(1,-x)) (t:=(0,1)) (by simp)]
 have he:gf9 (1,-x) (0,1) s 0 (i,0,0,0)=(Y-MvPolynomial.C (ι x))^i:=by
  simp[gf9,k1f,sub_eq_add_neg]
 exact Submodule.subset_span (Finset.mem_image.mpr
  ⟨_,by simp[gfN,hi],he⟩)
theorem nvl(a:nOW L ι₀){p:U}
  (hp:∀i, ∃y,a.use i p=ι (a.root i*y)):a.acv p:=by
 intro i
 obtain⟨y,hy⟩:=hp i
 have hn:=(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i)
 exact⟨y,by simp[nOW.atP,hy,hn]⟩
theorem nPf{x:L[X]}{f:ι₀→ L[X]}(ha:∀i,a.use i Y=ι (f i))
  {s j:ℕ}(hx:∀i,a.root i∣(f i-x)^s)(hj:s≤j)(c:L[X]):
  a.acv (ι c•((Y-MvPolynomial.C (ι x))^j)):=by
 apply nvl
 intro i
 obtain⟨w,hw⟩:=(hx i).trans (pow_dvd_pow (f i-x) hj)
 have he:a.use i (MvPolynomial.C (ι x))=ι x:=(a.use i).commutes _
 refine⟨w*c,?_⟩
 rw[←mul_assoc,←hw,map_mul,map_pow,map_sub,map_smul,smul_eq_mul,map_pow,map_sub,ha,he,mul_comm]
theorem nOZ{x:L[X]}{f:ι₀→ L[X]}(ha:∀i,a.use i Y=ι (f i))
  {s:ℕ}(hx:∀i,a.root i∣(f i-x)^s)(n:ℕ):
  ∃z∈Submodule.span F (powers L s),a.acv (Y^n-z):=by
 let c:ℕ→ L[X]:=fun j=>x^(n-j)*n.choose j
 let term:ℕ→U:=fun j=>ι (c j)•((Y-MvPolynomial.C (ι x))^j)
 have he:Y^n= ∑j∈Finset.range (n+1),term j:=by
  conv=>lhs;arg 1;rw[←sub_add_cancel Y (MvPolynomial.C (ι x))]
  rw[add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only[term,c,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_natCast,map_pow]
  ring
 rw[he]
 generalize Finset.range (n+1)=t
 induction t using Finset.induction_on with
 | empty=>exact⟨0,Submodule.zero_mem _,by simpa using (nPk (a:=a))⟩
 | @insert j t hj ih=>
  obtain⟨z,hz,hz'⟩:=ih
  rw[Finset.sum_insert hj]
  by_cases hj:s≤j
  · exact⟨z,hz,by rw[add_sub_assoc];exact(nPf ha hx hj (c j)).add hz'⟩
  · exact⟨term j+z,Submodule.add_mem _ (Submodule.smul_mem _ _
     (nPe x (le_of_not_ge hj))) hz,by rwa[add_sub_add_left_eq_sub]⟩
theorem aLB{x:L[X]}{f:ι₀→ L[X]}(ha:∀i,a.use i Y=ι (f i))
  {s:ℕ}(hx:∀i,a.root i∣(f i-x)^s)
  {r t:L[X]×L[X]}(hd:r.1*t.2-r.2*t.1≠0)
  (hs:∀z∈pairs r t s,a.ready h z)
  (n:ℕ)(hn:∀i,Short (a.atP i (Y^n)) h):
  ∃z∈Submodule.span F (powers L s),a.ready h (Y^n-z):=by
 obtain⟨z,hz,hz'⟩:=nOZ ha hx n
 rw[←nO8 hd] at hz
 obtain⟨v,hv,hv',hv''⟩:=abL (S:=(pairs r t s:Set U)) hs hz
 refine⟨z-v,?_,?_,?_⟩
 · rw[←nO8 hd]
   exact Submodule.sub_mem _ hz hv
 · convert hz'.add hv' using 1
   ring
 intro i
 rw[eval_sub]
 exact(hn i).sub (hv'' i)
theorem nO4{x:L[X]}{f:ι₀→ L[X]}(ha:∀i,a.use i Y=ι (f i))
  {s m:ℕ}(hm:s≤ m)(hx:∀i,a.root i∣(f i-x)^s)
  {r t:L[X]×L[X]}(hd:r.1*t.2-r.2*t.1≠0)
  (hs:∀z∈pairs r t s,a.ready h z)
  (hn:∀n≤ m, ∀i,Short (a.atP i (Y^n)) h):
  ∃B:Finset U,(∀z∈B,a.ready h z) ∧
    Submodule.span F (B:Set U)=Submodule.span F (powers L m):=by
 let G:=pairs r t s
 have he:Submodule.span F (G:Set U)=Submodule.span F (powers L s):=nO8 hd _
 have aux (i:Fin (m+1)):=aLB ha hx hd hs i.val (hn i.val (by omega))
 choose z hz hy using aux
 let H:Fin (m+1)→U:=fun i=>Y^i.val-z i
 let B:=G ∪ Finset.univ.image H
 refine⟨B,?_,?_⟩
 · intro p hp
   rcases Finset.mem_union.mp hp with hp|hp
   · exact hs p hp
   obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hp
   exact hy i
 apply le_antisymm
 · have hs':Submodule.span F (powers L s)≤Submodule.span F (powers L m):=by
    apply Submodule.span_mono
    rintro _ ⟨i,hi,rfl⟩
    exact⟨i,hi.trans hm,rfl⟩
   apply Submodule.span_le.mpr
   intro p hp
   rcases Finset.mem_union.mp hp with hp|hp
   · apply hs'
     rw[←he]
     exact Submodule.subset_span hp
   obtain⟨i,_,rfl⟩:=Finset.mem_image.mp hp
   exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.val,by omega,rfl⟩) (hs' (hz i))
 have hs':Submodule.span F (powers L s)≤Submodule.span F (B:Set U):=by
  rw[←he]
  exact Submodule.span_mono fun p hp=>Finset.mem_union_left _ hp
 apply Submodule.span_le.mpr
 rintro p ⟨i,hi,rfl⟩
 let j:Fin (m+1):=⟨i,by omega⟩
 have hj:H j∈Submodule.span F (B:Set U):=Submodule.subset_span
  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
 exact(sub_add_cancel (Y^i) (z j)) ▸ (Submodule.add_mem _ hj (hs' (hz j)):
  Y^i-z j+z j∈Submodule.span F (B:Set U))
def nPj(L:Type*)[Field L](t u w:ℕ):Finset (bdH L):=
 (ggd t t u w).image (gf9 (1,0) (0,1) t t)
theorem nPg{S:Set U}(N:Submodule F U)(x:U)
  (hx:∀q∈S,q*x∈N)(p:U)(hp:p∈Submodule.span F S):p*x∈N:=by
 induction hp using Submodule.span_induction with
 | mem q hq=>exact hx _ hq
 | zero=>simp
 | add y z _ _ hy hz=>rw[add_mul];exact N.add_mem hy hz
 | smul c y _ hy=>rw[smul_mul_assoc];exact N.smul_mem c hy
theorem nPa{d t u w:ℕ}(htd:t≤d)
  {B:Finset U}(hB:Submodule.span F (B:Set U)=Submodule.span F (powers L (d-t))):
  Submodule.span F (Finset.image₂ (· * ·) B (nPj L t u w):Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0):=by
 rw[←ggb (a:=((1,0):L[X]×L[X]))
  (b:=(0,1)) (by simp) htd]
 apply le_antisymm<;>apply Submodule.span_le.mpr
 · intro p hp
   obtain⟨z,hz,b,hb,rfl⟩:=Finset.mem_image₂.mp hp
   obtain⟨⟨a,r,j,l⟩,ha,rfl⟩:=Finset.mem_image.mp hb
   simp only[gfN] at ha
   have h:a=0:=by omega
   subst a
   have hz':z∈Submodule.span F (powers L (d-t)):=hB ▸ Submodule.subset_span hz
   refine nPg _ _ ?_ _ hz'
   rintro q ⟨i,hi,rfl⟩
   exact Submodule.subset_span (Finset.mem_image.mpr
    ⟨(i,r,j,l),gfN.mpr ⟨hi,ha.2⟩,by simp[gf9,k1f,mul_assoc]⟩)
 intro p hp
 obtain⟨⟨i,r,j,l⟩,hi,rfl⟩:=Finset.mem_image.mp hp
 have hc:=gfN.mp hi
 have hi':Y^i∈Submodule.span F (B:Set U):=by
  rw[hB]
  exact Submodule.subset_span ⟨i,hc.1,rfl⟩
 let v:U:=gf9 (1,0) (0,1) t t (0,r,j,l)
 have hv:v∈nPj L t u w:=Finset.mem_image.mpr
  ⟨(0,r,j,l),gfN.mpr ⟨Nat.zero_le _,hc.2⟩,rfl⟩
 rw[show gf9 ((1,0):L[X]×L[X]) (0,1) d t (i,r,j,l)=Y^i*v by
  simp[v,gf9,k1f,mul_assoc]]
 exact nPg _ _ (fun q hq=>Submodule.subset_span
  (Finset.mem_image₂.mpr ⟨q,hq,v,hv,rfl⟩)) _ hi'
theorem nPb{p:U}(a:nOW L ι₀)
  (hp:∀i, ∃y:L[X],a.use i p=ι (a.root i*y)∧y.natDegree≤h):
  a.ready h p:=by
 refine⟨nvl a fun i=> ?_,fun i=> ?_⟩
 · obtain⟨y,hy,_⟩:=hp i
   exact⟨y,hy⟩
 obtain⟨y,hy,hd⟩:=hp i
 exact⟨a.root i,a.root i*y,a.nonzero i,natDegree_mul_le.trans (Nat.add_le_add_left hd _),by
  simp[nOW.atP,hy,(map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
   (a.nonzero i)]⟩
theorem nOW.ready.unwrap(hp:a.ready h p)(i:ι₀):
  ∃y:L[X],a.use i p=ι (a.root i*y)∧y.natDegree≤h:=by
 obtain⟨y,hy⟩:=hp.1 i
 refine⟨y,?_,Short.poly (hy ▸ hp.2 i)⟩
 rw[map_mul,mul_comm]
 exact(div_eq_iff ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr
  (a.nonzero i))).mp hy
def jet(f:L[X])(z:F):U →ₐ[F] F:=
 MvPolynomial.aeval ![ι f,ι f.derivative,ι (hasseDeriv 2 f),z]
theorem nPi{t u w k:ℕ}(p:U)(hp:p∈nPj L t u w)
  (f:L[X])(hf:f.natDegree≤k)(z:F):
  ∃q:L[X],jet f z p=ι q∧q.natDegree≤k*t:=by
 obtain⟨⟨a,r,j,l⟩,ha,rfl⟩:=Finset.mem_image.mp hp
 simp only[gfN] at ha
 have h:a=0:=by omega
 subst a
 refine⟨f^r*f.derivative^j*(hasseDeriv 2 f)^l,?_,?_⟩
 · exact(gga (1,0) (0,1) t t (0,r,j,l) f z).trans (by simp)
 have hj:f.derivative.natDegree≤k:=by have:=natDegree_derivative_le f;omega
 have hl:(hasseDeriv 2 f).natDegree≤k:=by have:=k1b f;omega
 apply natDegree_mul_le.trans
 apply(Nat.add_le_add_right natDegree_mul_le _).trans
 rw[natDegree_pow,natDegree_pow,natDegree_pow]
 apply(Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left r hf) (Nat.mul_le_mul_left j hj))
   (Nat.mul_le_mul_left l hl)).trans
 rw[←add_mul,←add_mul,mul_comm]
 exact Nat.mul_le_mul_left k ha.2.1
variable{n k T:ℕ}{node word:Fin n→ L}
theorem f8l{s d t u w:ℕ}(hnode:Function.Injective node)
  (B:gfe k node word)(hge:T≤gf8 k B.a)
  (htd:t≤d)(hs:s≤d-t)(hks:(d-t)*k≤ s*(T+(n+k-2*T))):
  ∃M:Finset U,(Submodule.span F (M:Set U) =
   Submodule.span F ((fun m=>MvPolynomial.monomial m (1:F)) '' gfj d t u w 0)) ∧
   ∀{S:Finset (Fin n)},T≤S.card→ ∀{f:L[X]},f.natDegree≤k →
   (∀i∈S,f.eval (node i)=word i)→ ∀(z:F)(p:U),p∈M →
    ∃q:L[X],jet f z p=ι (ggf node S^s*q) ∧
     q.natDegree≤(n+k-2*T)*s+k*t:=by
 let I:={v:Finset (Fin n)×L[X]×F // T≤v.1.card∧v.2.1.natDegree≤k ∧
  ∀i∈v.1,v.2.1.eval (node i)=word i}
 let a:nOW L I:=
  ⟨fun i=>jet i.val.2.1 i.val.2.2,fun i=>ggf node i.val.1^s,
   fun i=>pow_ne_zero _ (k1n _ _)⟩
 let f:I→ L[X]:=fun i=>i.val.2.1
 have ha (i:I):a.use i Y=ι (f i):=by simp[a,jet,f]
 have hx (i:I):a.root i∣(f i-B.W)^s:=by
  refine pow_dvd_pow_of_dvd (k1k hnode ?_) s
  intro j hj
  rw[Polynomial.eval_sub,B.k0N,show(f i).eval (node j)=word j from i.property.2.2 j hj,sub_self]
 have hb (p:U) (hp:p∈pairs B.a B.b s):a.ready ((n+k-2*T)*s) p:=by
  apply nPb
  intro v
  obtain⟨⟨i,r,j,l⟩,hi,rfl⟩:=Finset.mem_image.mp hp
  have hc:=gfN.mp hi
  obtain⟨q,hq,hq'⟩:=B.k0T hnode hge v.property.1
   v.property.2.1 v.property.2.2 (d:=s) (t:=0) hc.1 hc.2.1
  refine⟨q,?_,by simpa using hq'⟩
  exact(gga B.a B.b s 0 (i,r,j,l) (f v) v.val.2.2).trans (congrArg ι hq)
 have hn (j:ℕ) (hj:j≤d-t) (i:I):Short (a.atP i (Y^j)) ((n+k-2*T)*s):=by
  refine⟨a.root i,(f i)^j,a.nonzero i,?_,?_⟩
  · change _≤(ggf node i.val.1^s).natDegree+_
    rw[natDegree_pow,natDegree_pow,k1m]
    apply(Nat.mul_le_mul hj i.property.2.1).trans
    apply hks.trans
    rw[mul_add,mul_comm s (n+k-2*T)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ i.property.1) _
  rw[nOW.atP,map_pow (a.use i),ha,map_pow ι (f i),mul_comm]
  exact div_mul_cancel₀ _ ((map_ne_zero_iff ι (IsFractionRing.injective L[X] F)).mpr (a.nonzero i))
 obtain⟨G,hG,hG'⟩:=nO4 ha hs hx B.det_ne_zero hb hn
 refine⟨Finset.image₂ (· * ·) G (nPj L t u w),nPa htd hG',?_⟩
 intro S hS g hg hm z p hp
 obtain⟨b,hb,c,hc,rfl⟩:=Finset.mem_image₂.mp hp
 let i:I:=⟨(S,g,z),hS,hg,hm⟩
 obtain⟨x,hx,hx'⟩:=(hG _ hb).unwrap i
 obtain⟨y,hy,hy'⟩:=nPi c hc g hg z
 refine⟨x*y,?_,natDegree_mul_le.trans (Nat.add_le_add hx' hy')⟩
 rw[map_mul,hy,←mul_assoc,map_mul]
 exact congrArg (· * ι y) hx
end bd8.gfi.rRN
end

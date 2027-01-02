-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc011
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
section
section
/-! Extending runs, bounding consecutive intervals, and quotienting out a finite prefix. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
theorem axE(h:∀i<n, ∀x∈V,u^i*x∈W):
  awB u V n≤W:=by
 induction n with
 | zero=>rw[awB];exact bot_le
 | succ n ih=>
  rw[awB]
  refine sup_le (ih (fun i hi=>h i (by omega))) ?_
  intro a ha
  obtain⟨x,hx,rfl⟩:=av4.mp ha
  exact h n (by omega) x hx
theorem axz(u:F)(V:Submodule E F)(m n:ℕ):
  awB u V (m+n)≤awB u V m⊔av2 (u^m) (awB u V n):=by
 apply axE
 intro i hi z hz
 by_cases h:i< m
 · exact Submodule.mem_sup_left (awG hz h)
 rw[←Nat.add_sub_of_le (not_lt.mp h),pow_add,mul_assoc]
 exact Submodule.mem_sup_right (av6 _ (awG hz (by omega)))
theorem axC(u:F)(V:Submodule E F)
  [FiniteDimensional E V](m n:ℕ):
  finrank E (awB u V (m+n))≤finrank E (awB u V m)+finrank E (awB u V n):=by
 have h:=Submodule.finrank_mono (axz u V m n)
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (awB u V m)
  (av2 (u^m) (awB u V n))
 have hi:=av5 (V:=awB u V n) (u^m)
 omega
theorem axF(u:F)(V:Submodule E F)[FiniteDimensional E V](m n:ℕ):
  finrank E (awB u V (m*n))≤ m*finrank E (awB u V n):=by
 induction m with
 | zero=>rw[zero_mul,awB,finrank_bot,zero_mul]
 | succ m ih=>
  rw[Nat.succ_mul,Nat.succ_mul]
  exact(axC u V _ _).trans (Nat.add_le_add_right ih _)
theorem axG(hx:x∈awB u V n):u*x∈awB u V (n+1):=by
 obtain⟨v,hv,rfl⟩:=awF hx
 rw[mul_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 rw[mul_comm (v i),←mul_assoc,←pow_succ']
 exact awG (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff(E:Type)[Field E][Algebra E F](u a:F):=
 ∃c d:E,a=algebraMap E F c+algebraMap E F d*u
theorem Aff.step{a:F}(h:Aff E u a)(hx:x∈awB u V n):
  a*x∈awB u V (n+1):=by
 obtain⟨c,d,rfl⟩:=h
 rw[add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
 exact add_mem (Submodule.smul_mem _ _ (awE u V (Nat.le_succ _) hx))
  (Submodule.smul_mem _ _ (axG hx))
theorem Aff.axs{a:F}(h:Aff E u a)(hx:x∈awB u V n)(m:ℕ):
  a^m*x∈awB u V (n+m):=by
 induction m with
 | zero=>simpa using hx
 | succ m ih=>
  rw[pow_succ',mul_assoc]
  exact h.step ih
end aaa
end
end
section
/-! A fractional-linear coordinate change preserves the asymptotic dimension increment. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V W:Submodule E F}{n m i j:ℕ}{x y:F}
variable{u:F}
variable{a b z:F}{D:Submodule E F}
theorem axA(h:Aff E y a)(h':Aff E y b)(hu:b*u=a)
  (hv:∀w∈V,z*w∈awB y W m)(n:ℕ):
  av2 (b^n*z) (awB u V n)≤awB y W (m+n):=by
 let P:=(awB y W (m+n)).comap (LinearMap.mul E F (b^n*z))
 suffices hle:awB u V n≤P from Submodule.map_le_iff_le_comap.mpr hle
 apply axE
 intro i hi w hw
 change b^n*z*(u^i*w)∈awB y W (m+n)
 have h1:=h'.axs (h.axs (hv w hw) i) (n-i)
 rw[show m+i+(n-i)=m+n by omega,←hu,mul_pow] at h1
 rw[show b^n*z*(u^i*w)=b^(n-i)*(b^i*u^i*(z*w)) by
  rw[←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
  ring]
 exact h1
theorem axf{d a b c:ℕ}(h:(c+1)*a≤c+(c+1)*b+(c+1)*d):
  a≤b+d:=by
 by_contra! ha
 have hi:=Nat.mul_le_mul_left (c+1) ha
 rw[Nat.mul_succ,mul_add] at hi
 omega
theorem avU.compare[FiniteDimensional E V][FiniteDimensional E W]
  [FiniteDimensional E D]{g:F}(hp:avU u g V D)(hu:u≠0)
  (h:Aff E y a)(h':Aff E y b)(hbu:b*u=a)(hb:b≠0)
  (hz:z≠0)(hv:∀w∈V,z*w∈awB y W m)(q:ℕ):
  q*finrank E V≤finrank E (awB y W q)+q*finrank E D:=by
 let c:=finrank E (awB y W m)
 let n:=(c+1)*q
 have hl:=hp.rank hu n
 have hi:=Submodule.finrank_mono (axA h h' hbu hv n)
 rw[av7 (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
 have hh:=(axC y W m n).trans (Nat.add_le_add_left (axF y W (c+1) q) c)
 apply axf (c:=c)
 rw[←mul_assoc,←mul_assoc (c+1) q]
 exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end aaa
end
end
section
/-! The coefficient dimension increment is bounded by a short run in the value direction. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace atz
variable(h:atz E F L H)
variable{A B:Polynomial F}{u a b y:H}
include h in
theorem compare(h1:1∈avd E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L y a)(h₂:Aff L y b)(he:b*u=a)(hb':b≠0):
  ∃l:ℕ, ∀n≥l, ∀W:Submodule L H,[FiniteDimensional L W] →
   ∀(m q:ℕ) (z:H),z≠0 →
   (∀w∈(Submodule.span L (afd H '' entries A B))^(n+1),z*w∈awB y W m) →
   q*finrank E ↥((avd E A B)^(n+1):Submodule E F)≤finrank L (awB y W q) +
   q*finrank E ↥((avd E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.leading h1 hab hb hu
 refine⟨l,?_⟩
 intro n hn W _ m q z hz hv
 have hu':u≠0:=by
  intro h'
  rw[h',mul_zero] at hu
  exact(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
 letI:=awL E A B n
 letI:=awL E A B (n+1)
 letI:=h.finite (V:=((avd E A B)^n:Submodule E F))
 letI:=h.finite (V:=((avd E A B)^(n+1):Submodule E F))
 have hp:avU u (κ B) (aba L H ((avd E A B)^(n+1)))
   (aba L H ((avd E A B)^n)):=hl n hn
 rw[←h.power] at hv
 have hh:=hp.compare hu' h₁ h₂ he hb' hz hv q
 rw[h.rank,h.rank] at hh
 exact hh
end atz
end aaa
end
end
section
/-! The ordinary filtered space is the image of an affine Hilbert layer. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Module abk.Geometry MvPolynomial
open scoped Classical Pointwise
variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}
def aw6(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ)(m:ℕ):Submodule E F where
 carrier:={x | ajh φ.toRingHom w m x}
 zero_mem':=ajh.zero
 add_mem':=by
  rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
  exact⟨_,hp.add hq,map_add _ _ _⟩
 smul_mem':=by
  rintro c _ ⟨p,hp,rfl⟩
  exact⟨MvPolynomial.C c*p,hp.alo c,by
   rw[map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem aw7:x∈aw6 φ w n↔ajh φ.toRingHom w n x:=Iff.rfl
theorem aw9(hx:x∈aw6 φ w m)(hy:y∈aw6 φ w n):
  x*y∈aw6 φ w (m+n):=by
 obtain⟨p,hp,rfl⟩:=hx
 obtain⟨q,hq,rfl⟩:=hy
 exact⟨_,hp.mul hq,map_mul _ _ _⟩
theorem aw8(φ:MvPolynomial σ E →ₐ[E] F)(w:σ→ℕ):
  Monotone (aw6 φ w):=by
 rintro m n h _ ⟨p,hp,rfl⟩
 exact⟨p,hp.mono h,rfl⟩
def axh(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F:=
 (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h=>h)).toLinearMap.domRestrict _
theorem axj(φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  aw6 φ (fun _=>1) m=LinearMap.range (axh φ m):=by
 ext x
 constructor
 · rintro ⟨p,hp,rfl⟩
   exact⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (acP hp)⟩,rfl⟩
 · rintro ⟨⟨v,hv⟩,rfl⟩
   obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hv
   exact⟨p,abo.acJ hp,rfl⟩
instance axi [Finite σ]:
  FiniteDimensional E (aw6 φ (fun _=>1) m):=by
 rw[axj]
 infer_instance
theorem axk[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(m:ℕ):
  finrank E (aw6 φ (fun _=>1) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) m:=by
 rw[axj]
 exact LinearMap.finrank_range_le _
end aaa
end
end
section
/-! Iterating the common denominator of a coefficient block and padding by one. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Module abk.Geometry MvPolynomial
open scoped Classical Pointwise
variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}
theorem axw{s:Set F}(hx:x∈s^k):
  ∃y:Fin k→F,(∀i,y i∈s)∧ ∏i,y i=x:=by
 induction k generalizing x with
 | zero=>
  rw[pow_zero] at hx
  exact⟨fun _=>1,fun i=>Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
 | succ k ih=>
  rw[pow_succ'] at hx
  obtain⟨a,ha,b,hb,rfl⟩:=hx
  obtain⟨v,hv,rfl⟩:=ih hb
  refine⟨Fin.cons a v,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero=>simpa using ha
    | succ i=>simpa using hv i
  · rw[Fin.prod_univ_succ]
    simp
theorem awU{s:Set F}{z:F}
  (h:∀y:Fin k→F,(∀i,y i∈s)→z * ∏i,y i∈aw6 φ w q):
  ∀x∈(Submodule.span E s)^k,z*x∈aw6 φ w q:=by
 rw[Submodule.span_pow]
 intro x hx
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain⟨v,hv,rfl⟩:=axw hx
  exact h _ hv
 | zero=>rw[mul_zero];exact zero_mem _
 | add _ _ _ _ ha hb=>rw[mul_add];exact add_mem ha hb
 | smul c _ _ ha=>
  rw[mul_smul_comm]
  exact Submodule.smul_mem _ _ ha
theorem awS{V:Submodule E F}{z:F}
  (h:∀x∈V,z*x∈aw6 φ w q)(n:ℕ):
  ∀x∈V^n,z^n*x∈aw6 φ w (n*q):=by
 induction n with
 | zero=>
  intro x hx
  rw[pow_zero,one_mul,zero_mul]
  rw[pow_zero] at hx
  obtain⟨c,rfl⟩:=Submodule.mem_one.mp hx
  exact⟨_,abo.const c,φ.commutes c⟩
 | succ n ih=>
  intro x hx
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on
   (C:=fun x=>z^(n+1)*x∈aw6 φ w ((n+1)*q)) hx ?_ ?_
  · intro a ha b hb
    rw[Nat.succ_mul,pow_succ,mul_mul_mul_comm]
    exact aw9 (ih _ ha) (h _ hb)
  · intro a b ha hb;rw[mul_add];exact add_mem ha hb
theorem awT{V:Submodule E F}{z:F}(h1:1∈V)(hk:0<k)
  (h:∀x∈V^k,z*x∈aw6 φ w (k*q))(hz:z≠0)(n:ℕ):
  ∃v:F,v≠0∧ ∀x∈V^n,v*x∈aw6 φ w ((n+k)*q):=by
 let j:=n/k+1
 have hlo:n≤k*j:=by
  have h':=Nat.mod_add_div n k
  have hm:=Nat.mod_lt n hk
  rw[show j=n/k+1 from rfl,Nat.mul_succ]
  omega
 have hhi:j*k≤n+k:=by
  unfold j
  rw[Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
 refine⟨z^j,pow_ne_zero _ hz,fun x hx=> ?_⟩
 have hb:=awS h j
 rw[←pow_mul,←mul_assoc] at hb
 exact aw8 _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (auI h1 hlo hx))
end aaa
end
end
section
/-! The first coordinate is free after the fiber comparison. All remaining
weights are positive, so one ordinary layer suffices. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Module abk.Geometry MvPolynomial
open scoped Classical Pointwise
variable{E F σ:Type} [Field E][Field F][Algebra E F]
 {φ:MvPolynomial σ E →ₐ[E] F}
 {w:σ→ℕ}{m n q k:ℕ}{x y:F}{i:σ}
theorem axy[Fintype σ](hw:∀j,j≠i→1≤w j)(a:σ →₀ ℕ):
  (a.erase i).degree≤Finsupp.weight w a:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 refine sum_le_sum fun j _=> ?_
 by_cases h:j=i
 · simp[h]
 rw[Finsupp.erase_ne h]
 exact Nat.mul_le_mul_left _ (hw _ h)
theorem axH[Fintype σ](hw:∀j,j≠i→1≤w j)
  (a:σ →₀ ℕ)(c:E)(ha:Finsupp.weight w a≤q)(hi:a i< m):
  φ (monomial a c)∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 have h:φ (monomial (a.erase i) c)∈aw6 φ (fun _=>1) q:=by
  exact⟨_,abo.acJ ((totalDegree_monomial_le _ _).trans
   ((axy hw a).trans ha)),rfl⟩
 have hs:=awG (u:=φ (MvPolynomial.X i)) h hi
 rwa[←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
  Finsupp.single_add_erase] at hs
theorem axI[Fintype σ](hw:∀j,j≠i→1≤w j)
  (hx:x∈aw6 φ w q):
  ∃m,x∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 obtain⟨p,hp,rfl⟩:=hx
 refine⟨(p.support.sup (fun a=>a i))+1,?_⟩
 change φ p∈_
 conv_rhs=>rw[as_sum p,map_sum]
 refine Submodule.sum_mem _ fun a ha=>axH hw a _ (hp a ha) ?_
 exact Nat.lt_succ_of_le (le_sup (f:=fun a=>a i) ha)
theorem axD{V W:Submodule E F} [FiniteDimensional E V]{u:F}
  (h:∀y∈V, ∃m,y∈awB u W m):
  ∃m,V≤awB u W m:=by
 obtain⟨v,hv,he⟩:=atz.basis (V:=V)
 choose m hm using fun j=>h (v j) (by rw[←he];exact Submodule.subset_span ⟨j,rfl⟩)
 refine⟨univ.sup m,?_⟩
 conv_lhs=>rw[←he]
 rw[Submodule.span_le]
 rintro _ ⟨j,rfl⟩
 exact awE _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem axJ[Fintype σ](hw:∀j,j≠i→1≤w j)
  {V:Submodule E F} [FiniteDimensional E V]
  (h:∀y∈V,x*y∈aw6 φ w q):
  ∃m, ∀y∈V,x*y∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
 have hc (z:F) (hz:z∈av2 x V):
   ∃m,z∈awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m:=by
  obtain⟨y,hy,rfl⟩:=av4.mp hz
  exact axI hw (h _ hy)
 obtain⟨m,hm⟩:=axD hc
 exact⟨m,fun _ hy=>hm (av6 _ hy)⟩
theorem axl[Finite σ](φ:MvPolynomial σ E →ₐ[E] F)(i:σ)(q m:ℕ):
  finrank E (awB (φ (MvPolynomial.X i)) (aw6 φ (fun _=>1) q) m) ≤
   affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q):=by
 refine(Submodule.finrank_mono ?_).trans (axk φ _)
 refine axE fun j hj x hx=> ?_
 have hx':φ (MvPolynomial.X i)^j∈aw6 φ (fun _=>1) j:=by
  rw[←map_pow]
  exact⟨_,((abo.var _).pow j).mono (by simp),rfl⟩
 exact aw8 _ _ (Nat.add_le_add_right hj.le _) (aw9 hx' hx)
end aaa
end
end
section
/-! Comparison of first differences to ordinary Hilbert growth at a new center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace atz
variable(h:atz E F L H)
variable{A B:Polynomial F}{u a b:H}
 {σ:Type} [Fintype σ]{i:σ}{w:σ→ℕ}
 {φ:MvPolynomial σ L →ₐ[L] H}{k D:ℕ}
include h in
theorem upper(h1:1∈avd E A B)(hab:IsCoprime A B)
  (ha:A≠0)(hb:B≠0)(hu:κ B*u=κ A)
  (h₁:Aff L (φ (MvPolynomial.X i)) a)(h₂:Aff L (φ (MvPolynomial.X i)) b)
  (he:b*u=a)(hb':b≠0)
  (hw:∀j,j≠i→1≤w j)(hk:0<k)
  (hblock:∃z:H,z≠0∧ ∀(y:Fin k→Bool)(l:Fin k→ℕ),
   ajh φ.toRingHom w (k*D)
    (z * ∏i,(if y i then A.map (afd H) else B.map (afd H)).coeff (l i))):
  ∃l:ℕ, ∀n≥l,
   let q:=(n+1+k)*D
   q*finrank E ↥((avd E A B)^(n+1):Submodule E F) ≤
   MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
   q*finrank E ↥((avd E A B)^n:Submodule E F):=by
 obtain⟨l,hl⟩:=h.compare h1 hab ha hb hu h₁ h₂ he hb'
 let V:=Submodule.span L (afd H '' entries A B)
 have heV:V=aba L H (avd E A B):=(h.span _).symm
 have h1':1∈V:=by
  rw[heV]
  exact Submodule.subset_span ⟨1,h1,map_one _⟩
 obtain⟨z,hz,hz'⟩:=hblock
 have hh:∀x∈V^k,z*x∈aw6 φ w (k*D):=by
  apply awU
  intro y hy
  have hi (i:Fin k):∃t:Bool, ∃j:ℕ,
    y i=(if t then A.map (afd H) else B.map (afd H)).coeff j:=by
   obtain⟨x,hx,he⟩:=hy i
   rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
   · exact⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
   · exact⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
  choose t j hej using hi
  simp_rw [hej]
  exact hz' t j
 refine⟨l,fun n hn=> ?_⟩
 let q:=(n+1+k)*D
 have hfin:=awL E A B (n+1)
 have hfin':FiniteDimensional L ↥(V^(n+1):Submodule L H):=by
  unfold V
  rw[←h.power]
  exact h.finite (V:=((avd E A B)^(n+1):Submodule E F))
 obtain⟨r,hr,hr'⟩:=awT h1' hk hh hz (n+1)
 obtain⟨m,hm⟩:=axJ hw hr'
 exact(hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (axl _ _ _ _) _)
end atz
end aaa
end
end
section
/-! Summing the finite fiber comparison with a fixed block padding. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Filter abk.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
variable{k D:ℕ}{b e:ℚ}
theorem awW(d k:ℕ)(b:ℚ):
  ∃P:ℚ[X],P.natDegree≤d∧P.coeff d≤b ∧
   ∀n:ℕ,P.eval (n:ℚ)=b*((n:ℚ)+(k:ℚ))^d:=by
 let P:=taylor (k:ℚ) (monomial d b)
 refine⟨P,?_,?_,fun n=> ?_⟩
 · unfold P
   rw[natDegree_taylor,natDegree_monomial]
   split<;>omega
 · by_cases hb:b=0
   · simp[P,hb]
   have he:=coeff_taylor_natDegree (k:ℚ) (monomial d b)
   rw[natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
   exact he.le
 · unfold P
   rw[taylor_eval,eval_monomial]
theorem awV(hD:0<D)
  (h:∃l:ℕ,∀n≥l,let m:=(n+1+k)*D
    m*V (n+1)≤F (m+m)+m*V n)
  (hf:Cap F (d+1) c)(he:c<e)
  (hb:e*2^(d+1)*(D:ℚ)^d≤((d+1:ℕ):ℚ)*b):
  Cap V (d+1) b:=by
 let U:=fun n=>V n-V (n-1)
 refine aaa.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
  (fun n=>by unfold U;rw[Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
 obtain⟨P,hP,hP',hp⟩:=awW d k (e*2^(d+1)*(D:ℚ)^d)
 refine⟨P,hP,hP',?_⟩
 obtain⟨l,hl⟩:=h
 obtain⟨a,ha⟩:=eventually_atTop.mp (hf.strict he)
 filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
 let m:=(n+k)*D
 have hm:n≤ m:=(show n≤n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
 have hm':0< m:=by omega
 have hc:m*U n≤F (m+m):=by
  have hh:=hl (n-1) (by omega)
  rw[Nat.sub_add_cancel (by omega:1≤n)] at hh
  change m*V n≤F (m+m)+m*V (n-1) at hh
  rw[show U n=V n-V (n-1) from rfl,Nat.mul_sub]
  omega
 rw[hp]
 apply le_of_mul_le_mul_left _ (show(0:ℚ)< m from by positivity)
 apply le_trans (show(m:ℚ)*U n≤F (m+m) from by exact_mod_cast hc)
 refine(ha _ (by omega:a≤ m+m)).le.trans (le_of_eq ?_)
 unfold m
 push_cast
 rw[show(n+k:ℚ)*D+(n+k)*D=2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
 ring
end aaa
end
end
section
/-! The fixed fiber parameter is a fractional-linear coordinate in the initial jet. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
local notation "β₀" => algebraMap E H
theorem atz.axb(h:atz k F E H)(ρ:E →+* F)
  (hi:(algebraMap E H).comp ι=(afd H).comp (ρ.comp ι))
  (R:Polynomial K):
  κ (R.map (ρ.comp ι))=β₀ (eval 0 (translate ι (ν Polynomial.X) R)):=by
 have he:=awJ β₀ ι (ν Polynomial.X) R
 rw[h,map_X,hi,←Polynomial.map_map,awg] at he
 rw[←he]
 simpa only[map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem awO(p q r t:E)(a b z:H)
  (hm:∀c,z≠β₀ c)(hp:p*q-r*t≠0)(hb:b≠0)
  (he:β₀ p*a+β₀ t*b=z*(β₀ r*a+β₀ q*b)):
  ∃x y:H,Aff E z x∧Aff E z y∧y*(a/b)=x∧y≠0:=by
 refine⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
 · rw[map_neg];ring
 · rw[map_neg];ring
 · rw[←mul_div_assoc,div_eq_iff hb]
   linear_combination he
 · intro hy
   by_cases hr:r=0
   · rw[hr,map_zero,mul_zero,sub_zero] at hy
     have h:=(map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
     exact hp (by rw[h,hr,zero_mul,zero_mul,sub_zero])
   apply hm (p/r)
   rw[map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
   exact(sub_eq_zero.mp hy).symm
theorem afV.ratio(g:afV φ b ι (ν Polynomial.X) M d n s)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.agu
 rw[av1] at hm
 unfold num den Duo.akS Duo.akT at hh
 simp only[map_add,map_mul,h.axb _ (h.const_map hc hi)] at hh
 exact awO _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).amb hg.ae6)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end aaa
end
end
section
/-! The normalized coefficient tuple has one fewer charged derivative
than direct elimination would give. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
def af9(k:Type)[Field k][Algebra k F](A B:Polynomial F)(n:ℕ):=
 Module.finrank k ↥((avd k A B)^n:Submodule k F)
variable{e a:ℚ}
theorem afV.rank[Infinite E](g:afV φ b ι (ν Polynomial.X) M d n r.x)
  (h:atz k F E H)
  (hc:∀c:k,af4 φ (afd E c)=algebraMap k F c)
  (hi:ι=(afd E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:avS θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (afd H)) (g.B.map (afd H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (af9 k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈avd k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact awV (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end aaa
end
end
section
/-! The fresh prime is contained in the original prime, so equality
follows from a matching dimension bound. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
open MvPolynomial
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
theorem axt(hg:G.IsPrime)(hp:G≤D)(hd:0<dim D)
  (h:dim G≤dim D):G=D:=by
 refine le_antisymm hp ?_
 intro a ha
 by_contra hn
 have h':G⊔Ideal.span {a}≤D:=
  sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
 have hd':dim D≤dim G-1:=
  (natDegree_affineHilbertPolynomial_le_of_le h').trans (an4 hg hn)
 omega
theorem axu(hg:G.IsPrime)(hr:R≠0)(hR:R∈G):dim G≤3:=by
 have he:dim (⊥ : Ideal (MvPolynomial Coord E))=4:=by
  rw[dim,natDegree_affineHilbertPolynomial_bot];simp
 have hp:(⊥ : Ideal (MvPolynomial Coord E)).IsPrime:=Ideal.isPrime_bot
 have hh:(⊥ : Ideal (MvPolynomial Coord E))⊔Ideal.span {R}≤G:=
  sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
 have hd:dim G≤dim (⊥ : Ideal (MvPolynomial Coord E))-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (an4 hp hr)
 omega
theorem axv(hr:Prime R)(hR:R∈G)
  (hs:S∉Ideal.span {R})(hS:S∈G):dim G≤2:=by
 have hp:=Ideal.isPrime_span_singleton_of_prime hr
 have hh:Ideal.span {R}⊔Ideal.span {S}≤G:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
   ((Ideal.span_singleton_le_iff_mem _).mpr hS)
 have hd:dim G≤dim (Ideal.span {R})-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hh).trans (an4 hp hs)
 have he:=axu hp hr.ne_zero (Ideal.mem_span_singleton_self R)
 omega
end aaa
end
end
section
/-! A short equation extends to a new independent Taylor centre.
The extra equation cutting to the desired dimension can instead
be a singular determinant on the same orbit. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
def aeU(k:Type)[Field k][Algebra (Polynomial k) E]
  (R:MvPolynomial Coord E):Prop:=
 ∃(S:MvPolynomial Coord (Polynomial k)) (N g:ℕ),
  avX Fin.val N g S∧g+N*102332<2130706433 ∧
  R=MvPolynomial.map (algebraMap (Polynomial k) E) S
def afO(k:Type)[Field k][Algebra (Polynomial k) E]
  (D:Ideal (MvPolynomial Coord E))(R:MvPolynomial Coord E)(m:ℕ):Prop:=
 ∀G:Ideal (MvPolynomial Coord E),G.IsPrime→G≤D →
  (∀S∈D,aeU k S→ S∈G)→R∈G→dim G≤ m+1
theorem awX(h:R∈D)(hR:aeU k R)(hr:R≠0):
  afO k D S 2:=fun _ hg _ h' _=>axu hg hr (h' _ h hR)
theorem af8{T:MvPolynomial Coord E}(h:R∈D)
  (hR:aeU k R)(hr:Prime R)(hs:S∉Ideal.span {R})(hS:S∈D)
  (h':aeU k S∨S=T):
  afO k D T 1:=by
 intro G _ _ hh ht
 refine axv hr (hh _ h hR) hs ?_
 rcases h' with h'|rfl
 · exact hh _ hS h'
 · exact ht
variable[Algebra k F][Algebra E H]
theorem avV.extend(h:avV k φ δ₀ P Q)(hf:atz k F E H)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hR:R∈RingHom.ker φ)(hr:aeU k R):
  R∈RingHom.ker (awo E H P Q).toRingHom:=by
 obtain⟨S,N',g',hs,hn,rfl⟩:=hr
 refine h.lift hf S hs hR ?_
 intro i hi
 have hh:=(map_ne_zero_iff (af4 φ) (af4 φ).injective).mpr
  (hchar i (by omega))
 rwa[map_add,map_natCast,map_one] at hh
end aaa
end
end
section
/-! Local parameters for any surface with a nonzero last separant. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{H:MvPolynomial (Fin 4) E}
def axc(x:Fin 4→E):MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 4) E:=aeval (fun i:Fin 3=>offset x i.castSucc)
theorem axd(x:Fin 4→E)(i:Fin 3):
  axc x (MvPolynomial.X i)= offset x i.castSucc:=by
 simp[axc]
theorem axe[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:x∈zeroLocus E P)(hH:H∈P)(hs:eval x (pderiv 3 H)≠0):
  ∃p:MvPolynomial (Fin 3) E,p≠0∧p.coeff 0=0∧axc x p∈P:=by
 have hh:pderiv 3 H∉P:=fun h=>
  hs (by rw[←aeval_eq_eval];exact hx _ h)
 have he:=Projection.aoV hp hd hH hh
 obtain⟨f,hf,hg⟩:=Projection.apw (Ideal.comap_isPrime _ _) he
 let y:Fin 3→E:=fun i=>x i.castSucc
 have hc:(axc x).comp (around y)=Projection.lower E:=by
  ext i
  simp[around,axc,y,offset,Projection.lower]
 have hm:axc x (around y f)∈P:=by
  rw[show axc x (around y f)=Projection.lower E f from DFunLike.congr_fun hc f]
  change f∈Ideal.comap (Projection.lower E) P
  rw[hg]
  exact Ideal.mem_span_singleton_self _
 refine⟨around y f,?_,?_,hm⟩
 · intro h
   apply hf.ne_zero
   have he:around (-y) (around y f)=f:=by simpa using amj (-y) f
   rw[←he,h,map_zero]
 have hh:(aeval x).comp (axc x)=aeval (0:Fin 3→E):=by
  ext i
  simp[axc,offset]
 rw[←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
 exact hx _ hm
theorem agC[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 3 H)≠0):∃e,afW P x 2 e:=by
 obtain⟨p,hp',h0,hm⟩:=axe hp hd hx hH hs
 obtain⟨e,v,hv,hv',hl,hr⟩:=apb hp' h0 2
 let D:=afE x 1
 let z:=offset x 2*C ((v 2)⁻¹)
 have hz:z∈D:=Ideal.mul_mem_right _ _ (apq _ _)
 let w (i:Fin 3):=offset x i.castSucc-z*C (v i)
 let L:=[w 0,w 1]
 let B:=an1 L
 have hw (i:Fin 3):w i∈B:=by
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  · have hh:w 2=0:=by
     change offset x 2-offset x 2*C ((v 2)⁻¹)*C (v 2)=0
     rw[mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
    change w 2∈B
    rw[hh];exact Ideal.zero_mem _
 have hd' (i:Fin 3):w i∈D:=Ideal.sub_mem _ (apq _ _)
  (Ideal.mul_mem_right _ _ hz)
 refine⟨e,L,rfl,?_,?_⟩
 · simp only[L,an1,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨hd' _,hd' _,bot_le⟩
 refine apD hz ?_ (ao7 (fun i=>by
  rw[axd];exact apq _ _) hm hz (fun i=>by
  rw[axd];exact hw i) hv' hl hr)
 apply apB hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
 intro i
 have hu:offset x i.castSucc∈B⊔Ideal.span {z}:=by
  exact Submodule.mem_sup.mpr ⟨_,hw i,_,
   Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
 exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right:B≤P⊔B) le_rfl) hu)
end aaa
end
end
section
/-! Coefficient forms and the ideals they generate.  Passing from
ideal generation to linear generation costs a single point factor. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
def awY(V:Submodule E (MvPolynomial σ E)):=Ideal.span (↑V:Set (MvPolynomial σ E))
theorem aw1(h:g∈V):g∈awY V:=Ideal.subset_span h
theorem awZ:awY V≤J↔V≤J.restrictScalars E:=
 Ideal.span_le
theorem aw2(h:V≤W):awY V≤awY W:=
 awZ.mpr fun _ hv=>aw1 (h hv)
theorem aw3(V W:Submodule E (MvPolynomial σ E)):
  awY (V*W)=awY V*awY W:=by
 refine le_antisymm (awZ.mpr ?_) ?_
 · intro p hp
   change p∈awY V*awY W
   exact Submodule.mul_induction_on hp
    (fun a ha b hb=>Ideal.mul_mem_mul (aw1 ha) (aw1 hb))
    (fun a b ha hb=>Ideal.add_mem _ ha hb)
 · change Submodule.span (MvPolynomial σ E) (↑V:Set (MvPolynomial σ E)) *
    Submodule.span (MvPolynomial σ E) (↑W:Set (MvPolynomial σ E))≤_
   rw[Submodule.span_mul_span]
   apply Submodule.span_le.mpr
   rintro _ ⟨a,ha,b,hb,rfl⟩
   exact aw1 (Submodule.mul_mem_mul ha hb)
theorem aw4(V:Submodule E (MvPolynomial σ E))(n:ℕ):
  awY (V^n)=awY V^n:=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top]
  exact(Ideal.eq_top_iff_one _).mpr (aw1 (Submodule.one_le.mp le_rfl))
 | succ n ih=>rw[pow_succ,pow_succ,aw3,ih]
theorem aw0(x:σ→E)(h:g∈awY V):
  ∃v∈V,g-v∈afE x 1*awY V:=by
 induction h using Submodule.span_induction with
 | mem p hp=>exact⟨p,hp,by simp⟩
 | zero=>exact⟨0,zero_mem _,by simp⟩
 | add p q _ _ hp hq=>
  obtain⟨a,ha,hpa⟩:=hp
  obtain⟨b,hb,hqb⟩:=hq
  exact⟨a+b,add_mem ha hb,by rw[add_sub_add_comm];exact add_mem hpa hqb⟩
 | smul r p hp ih=>
  obtain⟨a,ha,he⟩:=ih
  refine⟨eval x r•a,V.smul_mem _ ha,?_⟩
  have hr:r-C (eval x r)∈afE x 1:=by rw[afF,aeval_eq_eval];simp
  rw[smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
   show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end aaa
end
end
section
/-! Congruences of ideal generators modulo a point. Multiplication
preserves the order, so a fixed reserve suffices for all layers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{A' B' C':Ideal (MvPolynomial σ E)}
structure awN(P D A J:Ideal (MvPolynomial σ E)):Prop where
 first:A≤P⊔J⊔D*A
 sub:J≤P⊔A
theorem awP(h:J≤P⊔A)(D:Ideal (MvPolynomial σ E)):
  D*J≤P⊔D*A:=by
 have hh:=Ideal.mul_mono (le_refl D) h
 rw[Ideal.mul_sup] at hh
 exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem awN.refl(P D A:Ideal (MvPolynomial σ E)):awN P D A A:=
 ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem awN.trans(h:awN P D A' B')(g:awN P D B' C'):
  awN P D A' C':=by
 refine⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
  (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
  g.sub.trans (sup_le le_sup_left h.sub)⟩
 exact(awP h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem awN.left(h:awN P D A' B')(I:Ideal (MvPolynomial σ E)):
  awN P D (I*A') (I*B'):=by
 have hh:=Ideal.mul_mono (le_refl I) h.first
 rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
 exact⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
  awP h.sub I⟩
theorem awN.right(h:awN P D A' B')(I:Ideal (MvPolynomial σ E)):
  awN P D (A'*I) (B'*I):=by
 rw[mul_comm _ I,mul_comm _ I]
 exact h.left I
theorem awN.mul(h:awN P D A' B')(g:awN P D I J):
  awN P D (A'*I) (B'*J):=
 (h.right _).trans (g.left _)
theorem awN.pow(h:awN P D A' B')(r:ℕ):
  awN P D (A'^r) (B'^r):=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact awN.refl ..
 | succ r ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem awN.axa(h:awN P D (D*J^(l+1)) (A*J^l))
  (hn:l≤n)(r:ℕ):
  awN P D (D^r*J^(n+r)) (A^r*J^n):=by
 induction r with
 | zero=>simp;exact awN.refl ..
 | succ r ih=>
  have hr:=h.right (D^r*J^(n+r-l))
  have e₁:D*J^(l+1)*(D^r*J^(n+r-l))=D^(r+1)*J^(n+r.succ):=by
   rw[mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
  have e₂:A*J^l*(D^r*J^(n+r-l))=A*(D^r*J^(n+r)):=by
   rw[mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
  rw[e₁,e₂] at hr
  rw[pow_succ' A,mul_assoc A]
  exact hr.trans (ih.left A)
theorem awN.lift(h:awN P (afE x 1) A (awY W))(hg:g∈A):
  ∃v∈W,g-v∈P⊔afE x 1*A:=by
 obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp (h.first hg)
 obtain⟨p,hp,u,hu,rfl⟩:=Submodule.mem_sup.mp ha
 obtain⟨v,hv,he⟩:=aw0 x hu
 refine⟨v,hv,?_⟩
 rw[show p+u+b-v=p+(u-v)+b by ring]
 exact add_mem (add_mem (Ideal.mem_sup_left hp) (awP h.sub _ he))
  (Ideal.mem_sup_right hb)
end aaa
end
end
section
/-! Degree-one point conditions plus a block of squarefree site
products suffice to interpolate arbitrary thick local conditions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
theorem awR(h:I≤P⊔A')(h':J≤P⊔B'):
  I*J≤P⊔A'*B':=by
 refine(awP h' _).trans (sup_le le_sup_left ?_)
 rw[mul_comm I,mul_comm A']
 exact awP h _
theorem awQ(h:I≤P⊔A')(r:ℕ):I^r≤P⊔A'^r:=by
 induction r with
 | zero=>rw[pow_zero,pow_zero];exact le_sup_right
 | succ r ih=>rw[pow_succ,pow_succ];exact awR ih h
structure awM(P:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E))
  (T:Finset ι)(u:ι→σ→E)(z:ι)(l:ℕ)
  (U B:Submodule E (MvPolynomial σ E)):Prop where
 small:U≤V
 aaS:B≤V^159810
 point:awN P (afE (u z) 1) (afE (u z) 1*awY V^(l+1)) (awY U*awY V^l)
 block:awN P (afE (u z) 1) (awY V^159810) (awY B)
 adu:∀y∈T,y≠z→awY B≤aoi P (awY V^159810) (u y) 26635
variable(h:awM P V T u z l U B)
include h
theorem awM.approx(hn:l+i+159810*k≤n):
  awN P (afE (u z) 1) (afE (u z) 1^i*awY V^n)
   (awY (U^i*V^(n-i-159810*k)*B^k)):=by
 have hh:=(h.point.axa (n:=n-i-159810*k) (by omega) i).mul (h.block.pow k)
 rw[←pow_mul,mul_assoc,←pow_add,show n-i-159810*k+i+159810*k=n by omega] at hh
 rw[aw3,aw3,aw4,aw4,aw4]
 exact hh
theorem awM.sub(hn:l+i+159810*k≤n):
  U^i*V^(n-i-159810*k)*B^k≤V^n:=by
 have hh:=mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-159810*k)))) (pow_le_pow_left' h.aaS k)
 rwa[←pow_mul,←pow_add,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh
theorem awM.other(hn:l+i+159810*k≤n)(ht:t≤26635*k)
  (y:ι)(hy:y∈T)(h':y≠z):
  awY (U^i*V^(n-i-159810*k)*B^k)≤aoi P (awY V^n) (u y) t:=by
 have hb:=awQ (h.adu y hy h') k
 rw[mul_pow,←pow_mul,anC (u y),←pow_mul,←anC] at hb
 have hs:=aw2 (mul_le_mul' (pow_le_pow_left' h.small i)
  (le_refl (V^(n-i-159810*k))))
 rw[←pow_add,aw4] at hs
 rw[aw3,aw4 B]
 have hh:=awR (hs.trans (le_sup_right (a:=P))) hb
 rw[mul_left_comm,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh
 exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (al0 _ ht) le_rfl))
end aaa
end
end
section
/-! Lift the homogeneous layers successively. The separation cost is
at most six degrees per unit of precision, up to a fixed padding. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
theorem awM.lift(h:awM P V T u z l U B)
  (hn:l+t+159810*k≤n)(ht:t≤26635*k)
  (j:ℕ)(hi:i+j=t)
  (hg:g∈afE (u z) 1^i*awY V^n):
  ∃p∈V^n,g-p∈aoi P (awY V^n) (u z) t ∧
   ∀y∈T,y≠z→p∈aoi P (awY V^n) (u y) t:=by
 induction j generalizing i g with
 | zero=>
  have he:i=t:=by omega
  rw[he,←anC] at hg
  exact⟨0,zero_mem _,by rw[sub_zero];exact Ideal.mem_sup_right hg,
   fun _ _ _=>zero_mem _⟩
 | succ j ih=>
  have hl:l+i+159810*k≤n:=by omega
  obtain⟨p,hp,he⟩:=(h.approx hl).lift hg
  rw[←mul_assoc,←pow_succ'] at he
  obtain⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp he
  obtain⟨w,hw,he',hy⟩:=ih (i:=i+1) (by omega) hb
  refine⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
  · rw[←sub_sub,←hab,add_sub_assoc]
    exact add_mem (Ideal.mem_sup_left ha) he'
  · intro y hyt hyz
    exact add_mem (h.other hl ht y hyt hyz (aw1 hp)) (hy y hyt hyz)
theorem awM.separate(h:∀z∈T,∃l U B,awM P V T u z l U B):
  ∃L:ℕ,∀t n:ℕ,7*t+L≤n→anO P (awY V^n) (V^n) T u t:=by
 choose! l U B h' using h
 let a:=T.sup l
 refine⟨a+159810,fun t n hn=>⟨awZ.mp (aw4 V n).le,?_⟩⟩
 intro z hz p hp
 let k:=t/26635+1
 have ht:t≤26635*k:=by unfold k;omega
 have hl:l z≤a:=le_sup hz
 have hk:l z+t+159810*k≤n:=by
  have hv:159810*k≤6*t+159810:=by
   unfold k
   rw[mul_add,mul_one]
   exact Nat.add_le_add_right ((show 159810*(t/26635)=6*(26635*(t/26635))
    by rw[←mul_assoc,show 6*26635=159810 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
  generalize (159810*k)=b at hv ⊢
  generalize (159810:ℕ)=c at hv hn
  omega
 have hh:p∈afE (u z) 1^0*awY V^n:=by simpa using hp
 exact(h' z hz).lift hk ht t (zero_add _) hh
end aaa
end
end
section
/-! Homogeneous products of distinct members of a family of forms. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}
theorem aw5(f:Set (MvPolynomial σ E)):
  awY (Submodule.span E f)=Ideal.span f:=by
 exact le_antisymm (awZ.mpr (Submodule.span_le.mpr Ideal.subset_span))
  (Ideal.span_le.mpr fun _ hp=>aw1 (Submodule.subset_span hp))
def ard(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 {p | ∃b⊆s,b.card=n∧(∏i∈b,F i)=p}
def axn(F:κ→MvPolynomial σ E)(s:Finset κ)(n:ℕ):=
 Submodule.span E (ard F s n)
theorem axq(hF:∀i,F i∈V)(s:Finset κ)(n:ℕ):
  axn F s n≤V^n:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨b,hb,rfl,rfl⟩
 clear hb
 induction b using Finset.induction_on with
 | empty=>simp[Submodule.one_le.mp (le_refl (1:Submodule E (MvPolynomial σ E)))]
 | @insert i b hi ih=>
  rw[prod_insert hi,card_insert_of_notMem hi,pow_succ']
  exact Submodule.mul_mem_mul (hF _) ih
theorem axp(he:e∈s)(n:ℕ):
  Ideal.span {F e}*awY (axn F (s.erase e) n)≤awY (axn F s (n+1)):=by
 rw[axn,aw5,axn,aw5]
 change Submodule.span (MvPolynomial σ E) {F e} *
  Submodule.span (MvPolynomial σ E) _≤_
 rw[Submodule.span_mul_span]
 apply Submodule.span_le.mpr
 rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
 obtain rfl:=Set.mem_singleton_iff.mp ha
 have hn:e∉b:=fun h=>notMem_erase _ _ (hb h)
 exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
  card_insert_of_notMem hn,prod_insert hn⟩
theorem axm(F:κ→MvPolynomial σ E)(s:Finset κ):
  awY (axn F s 0)= ⊤ := by
 apply(Ideal.eq_top_iff_one _).mpr
 exact aw1 (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end aaa
end
end
section
/-! As long as every sufficiently large subset generates the original
ideal locally, products of distinct sites generate its powers locally. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}
def axK(F:κ→MvPolynomial σ E)(s:Finset κ):=Ideal.span (F '' (s:Set κ))
theorem axL(h:∀e∈s,Ideal.span {F e}*J≤A):
  axK F s*J≤A:=by
 apply Ideal.mul_le.mpr
 intro a ha b hb
 induction ha using Submodule.span_induction with
 | mem p hp=>
  obtain⟨i,hi,rfl⟩:=hp
  exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
 | zero=>simp
 | add p q _ _ hp hq=>rw[add_mul];exact add_mem hp hq
 | smul r p _ hp=>rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem axo(hF:∀i,F i∈V)
  (h:∀c⊆s,s.card<c.card+n→awY V≤P⊔axK F c⊔D*awY V):
  awN P D (awY V^n) (awY (axn F s n)):=by
 refine⟨?_,((aw2 (axq hF _ _)).trans (aw4 V n).le).trans le_sup_right⟩
 induction n generalizing s with
 | zero=>rw[axm];simp
 | succ n ih=>
  have hh:=Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (awY V^n))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
  apply axL
  intro i hi
  have hs:∀c⊆s.erase i,(s.erase i).card<c.card+n →
    awY V≤P⊔axK F c⊔D*awY V:=by
   intro c hc hn
   rw[card_erase_of_mem hi] at hn
   exact h c (hc.trans (erase_subset ..)) (by omega)
  have hm:=Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
  rw[Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
  refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (axp hi n)) ?_)
  rw[pow_succ']
  exact Ideal.mul_mono le_rfl (Ideal.mul_mono
   ((Ideal.span_singleton_le_iff_mem _).mpr (aw1 (hF i))) le_rfl)
end aaa
end
end
section
/-! Every product meeting a miss set many times has high order at
the corresponding coefficient point. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{W U B:Submodule E (MvPolynomial σ E)}{l m r:ℕ}
variable{z:ι}{k i:ℕ}{A' B':Ideal (MvPolynomial σ E)}
variable{κ:Type} [DecidableEq κ]{F:κ→MvPolynomial σ E}
 {s b c:Finset κ}{e:κ}{f:Set (MvPolynomial σ E)}
theorem axx(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*awY V)
  (b:Finset κ):
  Ideal.span {∏i∈b,F i}≤P⊔D^(b ∩ c).card*awY V^b.card:=by
 induction b using Finset.induction_on with
 | empty=>simp
 | @insert i b hi ih=>
  rw[prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
  by_cases hic:i∈c
  · have hn:i∉b ∩ c:=fun h=>hi (mem_inter.mp h).1
    rw[insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (awY V),
     mul_mul_mul_comm]
    exact awR ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
  · rw[insert_inter_of_notMem hic,pow_succ',mul_left_comm]
    exact awR ((Ideal.span_singleton_le_iff_mem _).mpr
     (Ideal.mem_sup_right (aw1 (hF _)))) ih
theorem axr(hF:∀i,F i∈V)(h:∀i∈c,F i∈P⊔D*awY V)
  (hb:∀b⊆s,b.card=n→t≤(b ∩ c).card):
  awY (axn F s n)≤P⊔D^t*awY V^n:=by
 rw[axn,aw5,Ideal.span_le]
 rintro _ ⟨b,hs,rfl,rfl⟩
 apply(Ideal.span_singleton_le_iff_mem _).mp
 exact(axx hF h b).trans (sup_le_sup le_rfl
  (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem axM(F:κ→MvPolynomial σ E)(s c:Finset κ):
  axK F (s ∪ c)=axK F s⊔axK F c:=by
 rw[axK,axK,axK,coe_union,Set.image_union,Ideal.span_union]
theorem axg(h:awY V≤P⊔axK F (s ∪ c)⊔D*awY V)
  (hc:∀i∈c,F i∈P⊔D*awY V):
  awY V≤P⊔axK F s⊔D*awY V:=by
 have hh:axK F c≤P⊔D*awY V:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact hc _ hi
 rw[axM,←sup_assoc] at h
 exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
  le_sup_right)
end aaa
end
end
end

import ProximityPrize.SubmissionLower.Arc029
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
section
/-! Normal forms of a cubic graph. Every leading term has a uniquely
determined pair of exponents and a polynomial coefficient of bounded degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Polynomial Finset
open scoped Classical
variable{F K:Type} [Field F][Field K][Algebra F K]
 {v a b c d e z:K}{i j k l p q r s W T R:ℕ}{P Q U V:K[X]}
/-- Polynomial of degree at most p in v. -/
def Small(F:Type)[Field F][Algebra F K](v:K)(p:ℕ)(a:K):=
 ∃f:F[X],f.natDegree≤p∧aeval v f=a
theorem Small.mono(ha:Small F v p a)(hp:p≤q):Small F v q a:=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨f,hf.trans hp,rfl⟩
theorem Small.zero:Small F v p 0:=⟨0,by simp,by simp⟩
theorem Small.const(x:F):Small F v 0 (algebraMap F K x):=
 ⟨C x,by simp,aeval_C ..⟩
theorem Small.self(F:Type)[Field F][Algebra F K](v:K):Small F v 1 v:=
 ⟨(Polynomial.X:Polynomial F),by simp,by simp⟩
theorem Small.add(ha:Small F v p a)(hb:Small F v p b):Small F v p (a+b):=by
 obtain⟨f,hf,rfl⟩:=ha
 obtain⟨g,hg,rfl⟩:=hb
 exact⟨f+g,(natDegree_add_le ..).trans (max_le hf hg),map_add ..⟩
theorem Small.neg(ha:Small F v p a):Small F v p (-a):=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨-f,by simpa using hf,map_neg ..⟩
theorem Small.mul(ha:Small F v p a)(hb:Small F v q b):Small F v (p+q) (a*b):=by
 obtain⟨f,hf,rfl⟩:=ha
 obtain⟨g,hg,rfl⟩:=hb
 exact⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),map_mul ..⟩
theorem Small.pow(ha:Small F v p a)(n:ℕ):Small F v (n*p) (a^n):=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨f^n,by rw[natDegree_pow];exact Nat.mul_le_mul_left _ hf,map_pow ..⟩
def weight(r:ℕ):=3*(r%3)+5*(r/3)
def atom(U V:K[X])(r:ℕ):=U^(r%3)*V^(r/3)
theorem fEC(r:ℕ):5*r≤3*weight r:=by unfold weight;omega
def Reduced(F:Type)[Field F][Algebra F K](v:K)(U V:K[X])
  (l:ℕ)(P:K[X]):=
 ∃f:ℕ→K,(∀r,Small F v (l-weight r) (f r)) ∧
  (∀r,f r≠0→weight r≤l) ∧
  P= ∑r∈range (l+1),C (f r)*atom U V r
theorem Reduced.zero:Reduced F v U V l 0:=
 ⟨fun _=>0,fun _=>Small.zero,fun _ h=>False.elim (h rfl),by simp⟩
theorem Reduced.add(hP:Reduced F v U V l P)(hQ:Reduced F v U V l Q):
  Reduced F v U V l (P+Q):=by
 obtain⟨f,hf,hf',rfl⟩:=hP
 obtain⟨g,hg,hg',rfl⟩:=hQ
 refine⟨fun r=>f r+g r,fun r=>(hf r).add (hg r),?_,?_⟩
 · intro r h
   by_contra he
   exact h (by dsimp;rw[not_ne_iff.mp (mt (hf' r) he),not_ne_iff.mp (mt (hg' r) he),add_zero])
 simp only[map_add,add_mul,Finset.sum_add_distrib]
theorem Reduced.basic(hi:i<3)(hz:Small F v p z)
  (hl:p+3*i+5*j≤l):Reduced F v U V l (C z*U^i*V^j):=by
 let n:=i+3*j
 have hn:n<l+1:=by unfold n;omega
 have h₁:n%3=i:=by unfold n;omega
 have h₂:n/3=j:=by unfold n;omega
 have hw:weight n=3*i+5*j:=by rw[weight,h₁,h₂]
 refine⟨fun r=>if r=n then z else 0, ?_, ?_, ?_⟩
 · intro r
   dsimp
   split
   · subst r
     exact hz.mono (by omega)
   exact Small.zero
 · intro r h
   dsimp at h
   split at h
   · subst r;omega
   exact False.elim (h rfl)
 rw[sum_eq_single_of_mem n (mem_range.mpr hn)]
 · simp[atom,h₁,h₂,mul_assoc]
 intro r hr he
 simp[he]
/-- Coefficient bounds for a monic cubic relation of weighted degree nine. -/
structure Law(F:Type) [Field F] [Algebra F K] (v:K) (U V:K[X]):Prop where
 fEK:U.natDegree=1
 fEL:V.natDegree=3
 cubic:∃a b c d:K,Small F v 4 a∧Small F v 3 b∧Small F v 6 c ∧
  Small F v 9 d∧U^3=C a*V+C b*U^2+C c*U+C d
theorem Law.term(h:Law F v U V)(hz:Small F v p z)
  (hl:p+3*i+5*j≤l):Reduced F v U V l (C z*U^i*V^j):=by
 induction i using Nat.strong_induction_on generalizing j p z with
 | ind i ih=>
  by_cases hi:i<3
  · exact Reduced.basic hi hz hl
  obtain⟨a,b,c,d,ha,hb,hc,hd,he⟩:=h.cubic
  have h₀:=ih (i-3) (by omega) (j:=j+1) (hz.mul ha) (by omega)
  have h₁:=ih (i-3+2) (by omega) (j:=j) (hz.mul hb) (by omega)
  have h₂:=ih (i-3+1) (by omega) (j:=j) (hz.mul hc) (by omega)
  have h₃:=ih (i-3) (by omega) (j:=j) (hz.mul hd) (by omega)
  have eq:U^i=U^(i-3)*U^3:=by rw[←pow_add,Nat.sub_add_cancel (by omega)]
  rw[eq,he]
  convert ((h₀.add h₁).add h₂).add h₃ using 1
  simp only[pow_add,map_mul,pow_one]
  ring
theorem fEJ(h:Law F v U V)(r:ℕ)(hz:z≠0):
  (C z*atom U V r).natDegree=r:=by
 have hu:U≠0:=fun e=>by have:=h.fEK;simp[e] at this
 have hv:V≠0:=fun e=>by have:=h.fEL;simp[e] at this
 rw[atom,natDegree_mul (C_ne_zero.mpr hz) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)),
  natDegree_mul (pow_ne_zero _ hu) (pow_ne_zero _ hv),natDegree_C,natDegree_pow,natDegree_pow,
  h.fEK,h.fEL]
 omega
theorem Reduced.leading(hP:Reduced F v U V l P)(h:Law F v U V)(hp:P≠0):
  weight P.natDegree≤l∧ ∃z:K,Small F v (l-weight P.natDegree) z∧z≠0 ∧
   P.leadingCoeff=z*(atom U V P.natDegree).leadingCoeff:=by
 obtain⟨f,hf,hw,he⟩:=hP
 let S:=(range (l+1)).filter fun r=>f r≠0
 have hS:S.Nonempty:=by
  by_contra hh
  apply hp
  rw[he]
  refine Finset.sum_eq_zero fun r hr=> ?_
  have:f r=0:=by_contra fun h₁=>hh ⟨r,mem_filter.mpr ⟨hr,h₁⟩⟩
  simp[this]
 obtain⟨r,hr,hm⟩:=exists_max_image S id hS
 obtain⟨hr,hne⟩:=mem_filter.mp hr
 let g (s:ℕ):=C (f s)*atom U V s
 have hd:P.natDegree≤r:=by
  rw[he]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  by_cases hz:f s=0
  · simp[hz]
  rw[fEJ h _ hz]
  exact hm s (mem_filter.mpr ⟨hs,hz⟩)
 have hc:P.coeff r=f r*(atom U V r).leadingCoeff:=by
  rw[he,finsetSum_coeff,sum_eq_single_of_mem r hr]
  · have hj:(g r).leadingCoeff=f r*(atom U V r).leadingCoeff:=by
     unfold g
     rw[leadingCoeff_mul,leadingCoeff_C]
    rw[leadingCoeff] at hj
    have hgr:(g r).natDegree=r:=fEJ h _ hne
    rw[hgr] at hj
    exact hj
  intro s hs he'
  by_cases hz:f s=0
  · simp[hz]
  apply coeff_eq_zero_of_natDegree_lt
  rw[fEJ h _ hz]
  exact lt_of_le_of_ne (hm s (mem_filter.mpr ⟨hs,hz⟩)) he'
 have hu:U≠0:=fun e=>by have:=h.fEK;simp[e] at this
 have hv:V≠0:=fun e=>by have:=h.fEL;simp[e] at this
 have hh:P.natDegree=r:=natDegree_eq_of_le_of_coeff_ne_zero hd (by
  rw[hc]
  exact mul_ne_zero hne (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))))
 rw[hh]
 exact⟨hw r hne,f r,hf r,hne,by rw[leadingCoeff,hh,hc]⟩
end aaa.Plane.fti
end
end
section
/-! A multiplicity estimate for a pencil of polynomials on a cubic graph. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Polynomial Finset Module
open scoped Classical
variable{F K:Type} [Field F][Field K][Algebra F K]
 {v a b c d e z B:K}{i j k l p q r s W T R M:ℕ}{P Q U V Y₃ D:K[X]}
inductive fEA(F:Type) [Field F] [Algebra F K] (v:K) (Y₃:K[X])
  (W T:ℕ):K[X]→ Prop where
 | zero:fEA F v Y₃ W T 0
 | add {P Q:K[X]}:fEA F v Y₃ W T P→fEA F v Y₃ W T Q→fEA F v Y₃ W T (P+Q)
 | term {p i j:ℕ} {z:K}:Small F v p z→p+2*i+3*j≤W→i+3*j≤T →
   fEA F v Y₃ W T (C z*Polynomial.X^i*Y₃^j)
theorem fEA.clear(hP:fEA F v Y₃ W T P)(hB:Small F v 1 B)
  (h:Law F v (C B*Polynomial.X) (C B^2*Y₃))(hR:R=(W+T)/3):
  Reduced F v (C B*Polynomial.X) (C B^2*Y₃) (W+R) (C (B^R)*P):=by
 induction hP with
 | zero=>rw[mul_zero];exact Reduced.zero
 | add _ _ ih jh=>rw[mul_add];exact ih.add jh
 | @term p i j z hz hp ht=>
  have hr:i+2*j≤R:=by omega
  have he:C (B^R)*(C z*Polynomial.X^i*Y₃^j) =
    C (B^(R-(i+2*j))*z)*(C B*Polynomial.X)^i*(C B^2*Y₃)^j:=by
   rw[map_mul,map_pow,map_pow,mul_pow,mul_pow,←pow_mul]
   have hr':(C B)^R=(C B)^(R-(i+2*j))*((C B)^i*(C B)^(2*j)):=by
    rw[←pow_add,←pow_add,Nat.sub_add_cancel hr]
   rw[hr']
   ring
  rw[he]
  exact h.term ((hB.pow _).mul hz) (by omega)
theorem Small.ate{x u:K}(hx:Transcendental F x)(hu:u≠0)
  (hr:∀i≤M,Small F v p (u*x^i)):M≤p:=by
 choose f hdeg hf using fun i:Fin (M+1)=>hr i.val (by omega)
 let g (i:Fin (M+1)):degreeLT F (p+1):=
  ⟨f i,by rw[degreeLT_succ_eq_degreeLE,mem_degreeLE,←natDegree_le_iff_degree_le];exact hdeg i⟩
 have hi:LinearIndependent F g:=by
  apply LinearIndependent.of_comp ((aeval v).toLinearMap.comp (degreeLT F (p+1)).subtype)
  convert aOU (aPc hx (M+1)) hu using 1
  funext i
  exact hf i
 have hi':=hi.map' (degreeLTEquiv F (p+1)).toLinearMap
  (LinearMap.ker_eq_bot.mpr (degreeLTEquiv F (p+1)).injective)
 have h:=hi'.fintype_card_le_finrank
 rw[finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
 omega
theorem fEB(hd:a*d-b*c≠0):
  IsCoprime (C c*Polynomial.X+C d) (C a*Polynomial.X+C b):=by
 refine⟨C ((a*d-b*c)⁻¹*a),C ((a*d-b*c)⁻¹*(-c)),?_⟩
 have hi:=congrArg (C:K →+* K[X]) (inv_mul_cancel₀ hd)
 simp only[map_neg,map_sub,map_mul,map_one] at hi ⊢
 linear_combination hi
theorem Law.bound(h:Law F v U V)(hD:Reduced F v U V l D)(hd:D≠0)
  (ha:a≠0)(hc:c≠0)(amJ:a*d-b*c≠0)
  (hx:Transcendental F (a/c))
  (hr:∀j≤M, ∃P,Reduced F v U V l P ∧
   P*(C c*Polynomial.X+C d)^j=D*(C a*Polynomial.X+C b)^j):
  8*M≤3*l:=by
 have hn:C a*Polynomial.X+C b≠0:=fun he=>by
  have ht:=natDegree_linear (b:=b) ha
  rw[he,natDegree_zero] at ht;omega
 have hq:C c*Polynomial.X+C d≠0:=fun he=>by
  have ht:=natDegree_linear (b:=d) hc
  rw[he,natDegree_zero] at ht;omega
 have hm:M≤D.natDegree:=by
  obtain⟨P,_,he⟩:=hr M le_rfl
  have h₀:(C c*Polynomial.X+C d)^M∣D*(C a*Polynomial.X+C b)^M:=by rw[←he];exact dvd_mul_left ..
  have h₁:IsCoprime ((C c*Polynomial.X+C d)^M) ((C a*Polynomial.X+C b)^M):=(fEB amJ).pow
  have h₂:=natDegree_le_of_dvd (h₁.dvd_of_dvd_mul_right h₀) hd
  rwa[natDegree_pow,natDegree_linear hc,mul_one] at h₂
 obtain⟨hw,z,hz,hzne,hz'⟩:=hD.leading h hd
 have hA:(atom U V D.natDegree).leadingCoeff≠0:=by
  intro he
  rw[he,mul_zero] at hz'
  exact leadingCoeff_ne_zero.mpr hd hz'
 have hh:∀j≤M,Small F v (l-weight D.natDegree) (z*(a/c)^j):=by
  intro j hj
  obtain⟨P,hP,he⟩:=hr j hj
  have hp:P≠0:=fun he₀=>
   (mul_ne_zero hd (pow_ne_zero _ hn)) (by rw[←he,he₀,zero_mul])
  have hdg:P.natDegree=D.natDegree:=by
   have hdg:=congrArg Polynomial.natDegree he
   rw[natDegree_mul hp (pow_ne_zero _ hq),natDegree_mul hd (pow_ne_zero _ hn),
    natDegree_pow,natDegree_pow,natDegree_linear hc,natDegree_linear ha] at hdg
   omega
  obtain⟨_,x,hx',_,hx''⟩:=hP.leading h hp
  rw[hdg] at hx' hx''
  have hlead:=congrArg Polynomial.leadingCoeff he
  rw[leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,
   leadingCoeff_linear ha,leadingCoeff_linear hc,hz',hx''] at hlead
  have heq:z*(a/c)^j=x:=by
   rw[div_pow,←mul_div_assoc]
   apply(div_eq_iff (pow_ne_zero j hc)).mpr
   apply mul_right_cancel₀ hA
   linear_combination -hlead
  rw[heq]
  exact hx'
 have:=Small.ate hx hzne hh
 have:=fEC D.natDegree
 omega
/-- The slope bound for powers of a fractional linear generator. -/
theorem fEA.bound(hD:fEA F v Y₃ W T D)(hd:D≠0)(hB:Small F v 1 B)(hB₀:B≠0)
  (h:Law F v (C B*Polynomial.X) (C B^2*Y₃))
  (ha:a≠0)(hc:c≠0)(amJ:a*d-b*c≠0)
  (hx:Transcendental F (a/c))
  (hr:∀j≤M, ∃P,fEA F v Y₃ W T P ∧
   P*(C c*Polynomial.X+C d)^j=D*(C a*Polynomial.X+C b)^j):
  8*M≤4*W+T:=by
 let R:=(W+T)/3
 have he:∀j≤M, ∃P,Reduced F v (C B*Polynomial.X) (C B^2*Y₃) (W+R) P ∧
   P*(C c*Polynomial.X+C d)^j=C (B^R)*D*(C a*Polynomial.X+C b)^j:=by
  intro j hj
  obtain⟨P,hP,hP'⟩:=hr j hj
  exact⟨_,hP.clear hB h rfl,by rw[mul_assoc,mul_assoc,hP']⟩
 have hh:=h.bound (hD.clear hB h (R:=R) rfl)
  (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hB₀)) hd) ha hc amJ hx he
 unfold R at hh
 omega
end aaa.Plane.fti
end
end
section
/-! A cubic vector field forces a fractional-linear first integral to have
a nonconstant value at infinity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Polynomial Finset Module
open scoped Classical
variable{F K Φ:Type} [Field F][Field K][Field Φ][Algebra F K][Algebra K Φ]
 {x z:Φ}{D:Derivation ℤ Φ Φ}{a b c d r:K}{Y₃:K[X]}
local notation "ι" => algebraMap K Φ
private theorem fEI(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)(hr:r≠0)
  (P:K[X])(hp:P.natDegree≤2)(he:ι r*D x=aeval x P):False:=by
 have hi:C r*Y₃=P:=transcendental_iff_injective.mp hx
  (by rw[map_mul,aeval_C,hy,he])
 rw[←hi,natDegree_C_mul hr,hd] at hp
 omega
theorem fEE(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)
  (hK:∀r:K, ∃P:K[X],P.natDegree≤1∧aeval x P=D (ι r))
  (hF:∀r:K,IsAlgebraic F r→ ∃s:K,D (ι r)=ι s)
  (hz:Transcendental K z)(hfix:D z=0)
  (hm:z*(ι c*x+ι d)=ι a*x+ι b)(hn:ι c*x+ι d≠0):
  a≠0∧c≠0∧a*d-b*c≠0∧Transcendental F (a/c):=by
 have amJ:a*d-b*c≠0:=by
  have h:ι (a*d-b*c)≠0:=by
   rw[map_sub,map_mul,map_mul]
   have he:ι a*ι d-ι b*ι c=(ι a-z*ι c)*(ι c*x+ι d):=by
    linear_combination ι c*hm
   rw[he]
   exact mul_ne_zero (aPm hz hm hn) hn
  exact fun he=>h (by rw[he,map_zero])
 obtain⟨P,hp,hP⟩:=hK a
 obtain⟨Q,hq,hQ⟩:=hK b
 obtain⟨S,hs,hS⟩:=hK c
 obtain⟨T,ht,hT⟩:=hK d
 have hc:c≠0:=by
  intro hc
  rw[hc,map_zero,zero_mul,zero_add] at hm hn
  rw[hc,mul_zero,sub_zero] at amJ
  have hv:=congrArg D hm
  simp only[map_add,D.leibniz,hfix,smul_zero,add_zero,smul_eq_mul] at hv
  refine fEI hx hd hy amJ ((C a*Polynomial.X+C b)*T -
   C d*(P*Polynomial.X+Q)) ?_ ?_
  · refine(natDegree_sub_le ..).trans (max_le
     (natDegree_mul_le.trans (Nat.add_le_add natDegree_linear_le ht)) ?_)
    refine natDegree_mul_le.trans ?_
    have hh:=natDegree_add_le (P*Polynomial.X) Q
    have hh':=natDegree_mul_le (p:=P) (q:=Polynomial.X)
    rw[natDegree_C]
    rw[natDegree_X] at hh'
    omega
  simp only[map_sub,map_add,map_mul,aeval_C,aeval_X,hP,hQ,hT]
  linear_combination D (ι d)*hm-ι d*hv
 have hu:Transcendental F (a/c):=by
  intro hu
  let u:=a/c
  obtain⟨f,hf⟩:=hF u hu
  let e:=b-u*d
  have hn':e≠0:=by
   intro hh
   apply amJ
   have he:b=a/c*d:=sub_eq_zero.mp hh
   rw[he];field_simp;ring
  have hh:(z-ι u)*(ι c*x+ι d)=ι e:=by
   have h:ι u*ι c=ι a:=by rw[←map_mul,show u*c=a from div_mul_cancel₀ _ hc]
   unfold e
   rw[map_sub,map_mul]
   linear_combination hm-x*h
  have hv:=congrArg D hh
  simp only[map_add,map_sub,D.leibniz,hfix,hf,zero_sub,smul_eq_mul] at hv
  obtain⟨L,hL₀,hL⟩:=hK e
  let J:K[X]:=C c*Polynomial.X+C d
  have hJ:J.natDegree≤1:=natDegree_linear_le
  refine fEI hx hd hy (mul_ne_zero hn' hc)
   (L*J+C f*J^2-C e*(S*Polynomial.X+T)) ?_ ?_
  · have ht₀:=natDegree_mul_le (p:=S) (q:=Polynomial.X)
    rw[natDegree_X] at ht₀
    have h₁:(S*Polynomial.X+T).natDegree≤2:=
     (natDegree_add_le ..).trans (by omega)
    have h₂:(C f*J^2).natDegree≤2:=natDegree_mul_le.trans
     (by rw[natDegree_C,natDegree_pow];omega)
    refine(natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
     (max_le (natDegree_mul_le.trans (Nat.add_le_add hL₀ hJ)) h₂)) ?_)
    exact natDegree_mul_le.trans (by rw[natDegree_C];omega)
  simp only[J,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X,hL,hS,hT]
  linear_combination -(ι c*D x+x*D (ι c)+D (ι d))*hh+(ι c*x+ι d)*hv
 exact⟨fun he=>hu.ne_zero (by rw[he,zero_div]),hc,amJ,hu⟩
theorem fEH{v e:K}(hb:b≠0)
  (h₁:Small F v 4 a)(h₂:Small F v 1 b)(h₃:Small F v 3 c)
  (h₄:Small F v 5 d)(h₅:Small F v 7 e)
  (hd:Y₃.natDegree=3)
  (he:C a*Y₃+C b*Polynomial.X^3+C c*Polynomial.X^2 +
    C d*Polynomial.X+C e=0):
  Law F v (C b*Polynomial.X) (C b^2*Y₃):=by
 refine⟨natDegree_C_mul_X _ hb,?_, -a,-c,-(d*b),-(e*b^2),
  h₁.neg,h₃.neg,(h₄.mul h₂).neg,(h₅.mul (h₂.pow 2)).neg,?_⟩
 · rw[←map_pow,natDegree_C_mul (pow_ne_zero _ hb),hd]
 simp only[map_neg,map_mul,map_pow]
 linear_combination (C b)^2*he
end aaa.Plane.fti
end
end
section
/-! The first two coordinates give a rational tower, and the vector field
is affine in the next coordinate on the second field. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Polynomial Finset Module aaf
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{D:Derivation ℤ Φ Φ}{x y:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
def uv(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(i:Fin 2):base φ 2:=
 ⟨axis φ i.castSucc.castSucc,acU (ι:=2) (j:=i.castSucc.castSucc) φ ⟨by fin_cases i<;>decide,by fin_cases i<;>decide⟩⟩
def ground(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):IntermediateField E (base φ 2):=
 IntermediateField.adjoin E {uv φ 0}
theorem fEy(hi:AlgebraicIndependent E (first φ)):
  Transcendental (ground φ) (uv φ 1):=by
 have hh:AlgebraicIndependent E (uv φ):=
  AlgebraicIndependent.of_comp (base φ 2).val
   (hi.comp Fin.castSucc (Fin.castSucc_injective 2))
 have ht:=hh.transcendental_adjoin (i:=1) (s:={0}) (by decide)
 rw[Set.image_singleton] at ht
 rw[ground,IntermediateField.transcendental_adjoin_iff]
 exact ht
theorem fEw(r:K):r∈IntermediateField.adjoin (ground φ) {uv φ 1}:=by
 change r∈(IntermediateField.adjoin (ground φ) {uv φ 1}).restrictScalars E
 rw[ground,IntermediateField.adjoin_adjoin_left]
 let S:=IntermediateField.adjoin E ({uv φ 0} ∪ {uv φ 1}:Set K)
 have he:K≤S.map (base φ 2).val:=by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
  apply IntermediateField.mem_map S |>.mpr
  rcases (show i=0∨i=1 by omega) with rfl|rfl
  · exact⟨uv φ 0,IntermediateField.subset_adjoin E _ (by simp),rfl⟩
  exact⟨uv φ 1,IntermediateField.subset_adjoin E _ (by simp),rfl⟩
 obtain⟨s,hs,he'⟩:=(IntermediateField.mem_map S).mp (he r.property)
 exact(show s=r from Subtype.ext he') ▸ hs
private theorem fEz{F L:Type} [Field F][Field L][Algebra F L]
  {v r:L}(hz:Transcendental F v)
  (ha:r∈IntermediateField.adjoin F {v})(hy:IsAlgebraic F r):
  ∃c:F,r=algebraMap F L c:=by
 obtain⟨R,hR⟩:=acr hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F) p/aeval (RatFunc.X:RatFunc F) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem fEx(hi:AlgebraicIndependent E (first φ))(hf:Flow φ d₀ D)
  (r:K)(hr:IsAlgebraic (ground φ) r):∃s:K,D (κ r)=κ s:=by
 obtain⟨f,rfl⟩:=fEz (fEy hi) (fEw r) hr
 have hh:D (κ f.val)∈K:=by
  refine IntermediateField.adjoin_induction (F:=E)
   (motive:=fun u _=>D (κ u)∈K) ?_ ?_ ?_ ?_ ?_ f.property
  · rintro _ (rfl:_=_)
    change D (axis φ 0)∈K
    rw[hf.next 0 (by decide)]
    exact acU φ ⟨by decide,by decide⟩
  · intro c
    rw[←IsScalarTower.algebraMap_apply,hf.start]
    exact(base φ 2).algebraMap_mem _
  · intro x y _ _ hx hy
    rw[map_add,map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw[map_inv₀,D.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem x.property) _)) hx
  intro x y _ _ hx hy
  rw[map_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem x.property hy) (mul_mem y.property hx)
 exact⟨⟨_,hh⟩,rfl⟩
def Affine(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(z:Φ):=
 ∃P:Polynomial (base φ 2),P.natDegree≤1∧aeval (axis φ 2) P=z
theorem Affine.constant(hz:x∈K):Affine φ x:=
 ⟨C ⟨_,hz⟩,by simp,aeval_C ..⟩
theorem Affine.mul(hz:x∈K)(hy:Affine φ y):Affine φ (x*y):=by
 obtain⟨P,hp,he⟩:=hy
 refine⟨C ⟨_,hz⟩*P,natDegree_mul_le.trans (by rw[natDegree_C];omega),?_⟩
 rw[map_mul,aeval_C,he]
 rfl
theorem Affine.add(hx:Affine φ x)(hy:Affine φ y):Affine φ (x+y):=by
 obtain⟨P,hp,he⟩:=hx
 obtain⟨Q,hq,hf⟩:=hy
 exact⟨P+Q,(natDegree_add_le ..).trans (max_le hp hq),by rw[map_add,he,hf]⟩
theorem fEv(hf:Flow φ d₀ D)(r:K):Affine φ (D (κ r)):=by
 change Affine φ (D r.val)
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>Affine φ (D x))
  ?_ ?_ ?_ ?_ ?_ r.property
 · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hf.next 0 (by decide)]
     exact Affine.constant (acU φ ⟨by decide,by decide⟩)
   rw[hf.next 1 (by decide)]
   exact⟨Polynomial.X,by simp,aeval_X ..⟩
 · intro c
   rw[hf.start]
   exact Affine.constant ((base φ 2).algebraMap_mem _)
 · intro x y _ _ hx hy
   rw[map_add]
   exact hx.add hy
 · intro x hx h
   rw[D.leibniz_inv,smul_eq_mul]
   exact Affine.mul (neg_mem (pow_mem (inv_mem hx) _)) h
 intro x y hx hy h k
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact(Affine.mul hx k).add (Affine.mul hy h)
end aaa.Plane.fti
end
end
section
/-! Passage from the graph's bihomogeneous bounds to the cubic chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Finset Module aaf abk.Geometry abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {i j k W T:ℕ}{z:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
def aOD(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 3 else 0
theorem fEQ(x:Coord →₀ ℕ):Finsupp.weight aOD x=x 2+3*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,aOD]
 omega
def entry(φ:MvPolynomial Coord E →ₐ[E] Φ)(e:E)(ν:Coord →₀ ℕ):base φ 2:=
 algebraMap E (base φ 2) e*uv φ 0^ν 0*uv φ 1^ν 1
theorem fEM(e:E)(ν:Coord →₀ ℕ):
  Small F (uv φ 1) (ν 1) (entry φ e ν):=by
 let a:=algebraMap E (base φ 2) e*uv φ 0^ν 0
 have ha:a∈F:=mul_mem ((ground φ).algebraMap_mem _)
  (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _)
 have h₀:Small F (uv φ 1) 0 a:=Small.const (⟨a,ha⟩:F)
 exact(h₀.mul ((Small.self F (uv φ 1)).pow (ν 1))).mono (by omega)
theorem fEN(e:E)(ν:Coord →₀ ℕ):
  φ (MvPolynomial.monomial ν e) =
   κ (entry φ e ν)*axis φ 2^ν 2*axis φ 3^ν 3:=by
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
   MvPolynomial.C_eq_algebraMap,φ.commutes,entry,map_mul,map_mul,
   ←IsScalarTower.algebraMap_apply]
 simp only[Fin.prod_univ_succ,map_mul,map_pow]
 change algebraMap E Φ e*(axis φ 0^ν 0*(axis φ 1^ν 1 *
  (axis φ 2^ν 2*(axis φ 3^ν 3*_))))=_
 simp only[Fin.prod_univ_zero,map_one,mul_one,mul_assoc]
 rfl
theorem fEG{Y₃:Polynomial K}(hY:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)
  (hz:z∈ag9 φ Fin.val aOD W T):
  ∃P,fEA F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P=z:=by
 obtain⟨Q,hq,ht,rfl⟩:=hz
 have lift (s:Finset (Coord →₀ ℕ)) (hs:s⊆Q.support):
   ∃P,fEA F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P =
    φ (∑ν∈s,MvPolynomial.monomial ν (Q.coeff ν)):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,.zero,by simp⟩
  | @insert ν s hn ih=>
   have hν:=hs (mem_insert_self ν s)
   have hu:adI.ord ν≤W:=hq ν hν
   rw[adI.ad8] at hu
   have hv:=ht ν hν
   rw[fEQ] at hv
   obtain⟨P,hP,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   refine⟨_,(fEA.term (fEM (φ:=φ) (Q.coeff ν) ν) hu hv).add hP,?_⟩
   rw[sum_insert hn,map_add,he,map_add,map_mul,map_mul,map_pow,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,hY,fEN]
 simpa only[←MvPolynomial.as_sum] using lift Q.support (fun _ h=>h)
def part(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (i j:ℕ):base φ 2:=
 ∑ν∈H.support,if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
theorem fEO(hw:abo Fin.val 7 H)(i j:ℕ):
  Small F (uv φ 1) (7-2*i-3*j) (part φ H i j):=by
 let f (ν:Coord →₀ ℕ):=if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
 have aux (s:Finset (Coord →₀ ℕ)) (hs:s⊆H.support):
   Small F (uv φ 1) (7-2*i-3*j) (∑ν∈s,f ν):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];exact Small.zero
  | @insert ν s hν ih=>
   rw[sum_insert hν]
   refine Small.add ?_ (ih (fun _ h=>hs (mem_insert_of_mem h)))
   have hj:adI.ord ν≤7:=hw ν (hs (mem_insert_self ν s))
   rw[adI.ad8] at hj
   unfold f
   split
   · exact(fEM _ _).mono (by omega)
   exact Small.zero
 exact aux _ (fun _ h=>h)
theorem fER(hp:aab.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:abo aOD 3 H)(h:4<aab.width H):part φ H 3 0≠0:=by
 have hh:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 obtain⟨ν,hν,hmax⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hh)
  (fun x=>Finsupp.weight aab.scale x)
 have hv:4<aab.tail ν:=by
  change 4<H.support.sup (fun x=>Finsupp.weight aab.scale x) at h
  rwa[hmax] at h
 rw[aab.aen] at hv
 have hu:=ht ν hν
 rw[fEQ] at hu
 have h₂:ν 2=3:=by omega
 have h₃:ν 3=0:=by omega
 let S:=H.support.filter fun μ=>μ 2=3∧μ 3=0
 let P:= ∑μ∈S,MvPolynomial.monomial μ (H.coeff μ)
 have hP:P≠0:=by
  intro he
  have hh':P.coeff ν=H.coeff ν:=by
   unfold P
   rw[MvPolynomial.coeff_sum]
   simp only[MvPolynomial.coeff_monomial,sum_ite_eq',S,mem_filter,hν,h₂,h₃,
    and_self,↓reduceIte]
  exact MvPolynomial.mem_support_iff.mp hν (by rw[←hh',he,MvPolynomial.coeff_zero];rfl)
 have hd:P.degreeOf 3=0:=by
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le ..).trans
   (Finset.sup_le fun μ hμ=> ?_))
  obtain⟨hm,_,h₀⟩:=mem_filter.mp hμ
  rw[MvPolynomial.degreeOf_monomial_eq _ _ (MvPolynomial.mem_support_iff.mp hm),h₀]
 intro he
 have hd₃:MvPolynomial.pderiv 3 H≠0:=fun h=>hn (by rw[h,map_zero])
 apply Projection.independent hP hd hd₃
 apply Ideal.mem_span_singleton.mpr
 apply(hp P).mp
 have ht':φ P=κ (part φ H 3 0)*axis φ 2^3:=by
  unfold part P S
  rw[←sum_filter,map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro μ hμ
  obtain⟨_,h₁,h₂⟩:=mem_filter.mp hμ
  rw[fEN,h₁,h₂,pow_zero,mul_one]
 rw[ht',he,map_zero,zero_mul]
theorem fEP(ht:abo aOD 3 H):
  φ H=κ (part φ H 0 1)*axis φ 3+κ (part φ H 3 0)*axis φ 2^3 +
   κ (part φ H 2 0)*axis φ 2^2+κ (part φ H 1 0)*axis φ 2 +
   κ (part φ H 0 0):=by
 conv_lhs=>rw[H.as_sum,map_sum]
 simp only[part,map_sum,sum_mul,←sum_add_distrib]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 have hu:=ht ν hν
 rw[fEQ] at hu
 rw[fEN]
 have hh:(ν 2=0∧ν 3=1)∨(ν 2=3∧ν 3=0)∨(ν 2=2∧ν 3=0) ∨
   (ν 2=1∧ν 3=0)∨(ν 2=0∧ν 3=0):=by omega
 rcases hh with ⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩<;>simp[h₂,h₃]
open Polynomial in
theorem aeX(hp:aab.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (hw:abo Fin.val 7 H)(ht:abo aOD 3 H)(h:4<aab.width H):
  ∃(B:K) (Y₃:Polynomial K),B≠0∧Small F (uv φ 1) 1 B ∧
   Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3 ∧
   Law F (uv φ 1) (C B*Polynomial.X) (C B^2*Y₃):=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=fER hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(fEP (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=acT (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨b,Y₃,hb,fEO hw 3 0,hd,?_,fEH (a:=a) (c:=c) (d:=d) (e:=e)
  hb (fEO hw 0 1) (fEO hw 3 0) (fEO hw 2 0)
  (fEO hw 1 0) (fEO hw 0 0) hd ?_⟩
 · have hne:κ a≠0:=(map_ne_zero_iff _ (algebraMap (base φ 2) Φ).injective).mpr ha
   unfold Y₃
   rw[map_mul,aeval_C,map_neg,map_inv₀,eq_neg_of_add_eq_zero_right he]
   field_simp
 have hy:C a*Y₃= -Q:=by
  unfold Y₃
  rw[←mul_assoc,←map_mul,mul_neg,mul_inv_cancel₀ ha,map_neg,map_one]
  ring
 rw[hy]
 unfold Q
 ring
end aaa.Plane.fti
end
end
section
/-! Multiplicities of constant factors on a cubic graph. The two weights
are the usual index and the exponents of the last two axes with weights 1 and 3. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.fti
open Finset Module aaf Gauge abm abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem fEF(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈aPO φ:=by
 have hi (i:Coord):axis φ i∈aPO φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (acG φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈aPO φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (acF φ (aca.mp (abo.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
theorem a6w(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hw:abo Fin.val 7 H)(ht:abo aOD 3 H)(hq:4<aab.width H)
  (hz:δ z=0)(htr:Transcendental K z)(hg:axis φ 2∈IntermediateField.adjoin K {z})
  (hu:u≠0)(hs:∀j≤M,u*z^j∈ag9 φ Fin.val aOD W T):
  8*M≤4*W+T:=by
 obtain⟨B,Y₃,hB,hB',hd₃,hy,hL⟩:=aeX hp hn hw ht hq
 have hi:=independent hp hn
 have hx:Transcendental K (axis φ 2):=acT hi 2
 obtain⟨D,hD,hDz⟩:=ae9 hd hn
 obtain⟨a,b,c,d,he,hne⟩:=abU hx (fEF hφ hy z) hg
 have hxy:aeval (axis φ 2) Y₃=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact hy
 obtain⟨ha,hc,amJ,htrans⟩:=fEE hx hd₃ hxy (fEv hD)
  (fEx hi hD) htr (hDz z hz) he hne
 obtain⟨Q,hQ,hQe⟩:=fEG hy (show u∈ag9 φ Fin.val aOD W T by
  simpa using hs 0 (Nat.zero_le M))
 have hQ₀:Q≠0:=fun he=>hu (by rw[←hQe,he,map_zero])
 refine hQ.bound hQ₀ hB' hB hL ha hc amJ htrans ?_
 intro j hj
 obtain⟨P,hP,hPe⟩:=fEG hy (hs j hj)
 refine⟨P,hP,transcendental_iff_injective.mp hx ?_⟩
 simp only[map_mul,map_pow,map_add,aeval_C,aeval_X,hPe,hQe]
 rw[mul_assoc,←mul_pow,he]
theorem fED(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hw:abo Fin.val 7 H)(ht:abo aOD 3 H)(hq:4<aab.width H)
  (hh:h≠0)(hf:f∈parts h)
  (hcloud:agT E h≤ag9 φ Fin.val aOD w n)
  (hz:δ (f.coeff i)=0)(htr:Transcendental K (f.coeff i))
  (hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}):
  8*agW h f≤4*w+n:=by
 obtain⟨y,c,hy,hs⟩:=aOO hφ hh hcloud
 apply aO1 (c:=5*c)
 intro N
 have ht' (j:ℕ) (hj:j≤N*agW h f):
   y*h.leadingCoeff^N*f.coeff i^j∈ag9 φ Fin.val aOD (N*w+c) (N*n+c):=by
  rw[mul_assoc]
  exact hs N _ (aOT E hh hf i N j hj)
 have h:=a6w hp hφ hn hd hw ht hq hz htr hg
  (mul_ne_zero hy (pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hh))) ht'
 convert h using 1<;>ring
/-- The only extra cost beyond the two affine sheets is a bound on total degree,
as in the ordinary guard. -/
theorem ae8[CharP Φ p](hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:abo Fin.val 7 H)(ht:abo aOD 3 H)(hq:4<aab.width H)
  (hh:h≠0)(hmain:agT E h≤ag9 φ (fun _=>1) (fun _=>1) a a)
  (hcloud:agT E h≤ag9 φ Fin.val aOD w n)
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  agQ E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (ag6 hφ hh hf hmain i)
  (agX hf) ha ?_ hz
 by_contra htr
 change Transcendental K (f.coeff i) at htr
 have hcut:Cut φ 2 aOD 3:=ag4 (by decide) (by decide) (by decide) ht
  ((hp H).mpr (dvd_refl _)) hn
 have hlast:agT E h≤ag9 φ aOD aOD n n:=by
  intro z hz
  obtain⟨P,_,hP,he⟩:=hcloud hz
  exact⟨P,hP,hP,he⟩
 have hr:=ag6 hφ hh hf hlast i
 rcases hk with hk | ⟨hk,hk'⟩
 · obtain⟨v,hv⟩:=single φ δ _ hz htr
   have h:=hcut.ahg hφ hr (ahd htr hv)
   change 1*agW _ _*(1*3)≤3*n at h
   omega
 by_cases hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}
 · have:=fED hp hφ hn hd hw ht hq hh hf hcloud hz htr hg
   omega
 have hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i})
   (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
  apply linearIndependent_fin2.mpr
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun b hb=>hg ?_⟩
  rw[←hb,Algebra.smul_def,mul_one]
  exact b.property
 have h:=hcut.ahg hφ hr (ahd htr hi)
 change 2*agW _ _*(1*3)≤3*n at h
 omega
end aaa.Plane.fti
end
end

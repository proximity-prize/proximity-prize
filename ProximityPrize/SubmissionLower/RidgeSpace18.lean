import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AnglePrefix18
import ProximityPrize.SubmissionLower.HingeEdges
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Normal forms of a cubic graph. Every leading term has a uniquely
determined pair of exponents and a polynomial coefficient of bounded degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {v a b c d e z : K} {i j k l p q r s W T R : ℕ} {P Q U V : K[X]}
/-- Polynomial of degree at most p in v. -/
def Small (F : Type) [Field F] [Algebra F K] (v : K) (p : ℕ) (a : K) :=
  ∃ f : F[X], f.natDegree ≤ p ∧ aeval v f = a
theorem Small.mono (ha : Small F v p a) (hp : p ≤ q) : Small F v q a := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact ⟨f,hf.trans hp,rfl⟩
theorem Small.zero : Small F v p 0 := ⟨0,by simp,by simp⟩
theorem Small.const (x : F) : Small F v 0 (algebraMap F K x) :=
  ⟨C x,by simp,aeval_C ..⟩
theorem Small.self (F : Type) [Field F] [Algebra F K] (v : K) : Small F v 1 v :=
  ⟨(Polynomial.X : Polynomial F),by simp,by simp⟩
theorem Small.add (ha : Small F v p a) (hb : Small F v p b) : Small F v p (a+b) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨f+g,(natDegree_add_le ..).trans (max_le hf hg),map_add ..⟩
theorem Small.neg (ha : Small F v p a) : Small F v p (-a) := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact ⟨-f,by simpa using hf,map_neg ..⟩
theorem Small.mul (ha : Small F v p a) (hb : Small F v q b) : Small F v (p+q) (a*b) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),map_mul ..⟩
theorem Small.pow (ha : Small F v p a) (n : ℕ) : Small F v (n*p) (a^n) := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact ⟨f^n,by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hf,map_pow ..⟩
def weight (r : ℕ) := 3*(r%3) + 5*(r/3)
def atom (U V : K[X]) (r : ℕ) := U^(r%3)*V^(r/3)
theorem weight_le (r : ℕ) : 5*r ≤ 3*weight r := by unfold weight; omega
def Reduced (F : Type) [Field F] [Algebra F K] (v : K) (U V : K[X])
    (l : ℕ) (P : K[X]) :=
  ∃ f : ℕ → K, (∀ r, Small F v (l-weight r) (f r)) ∧
    (∀ r, f r ≠ 0 → weight r ≤ l) ∧
    P = ∑ r ∈ range (l+1), C (f r) * atom U V r
theorem Reduced.zero : Reduced F v U V l 0 :=
  ⟨fun _ => 0,fun _ => Small.zero,fun _ h => False.elim (h rfl),by simp⟩
theorem Reduced.add (hP : Reduced F v U V l P) (hQ : Reduced F v U V l Q) :
    Reduced F v U V l (P+Q) := by
  obtain ⟨f,hf,hf',rfl⟩ := hP
  obtain ⟨g,hg,hg',rfl⟩ := hQ
  refine ⟨fun r => f r+g r, fun r => (hf r).add (hg r),?_,?_⟩
  · intro r h
    by_contra he
    exact h (by dsimp;rw [not_ne_iff.mp (mt (hf' r) he),not_ne_iff.mp (mt (hg' r) he),add_zero])
  simp only [map_add,add_mul,Finset.sum_add_distrib]
theorem Reduced.basic (hi : i<3) (hz : Small F v p z)
    (hl : p+3*i+5*j ≤ l) : Reduced F v U V l (C z * U^i * V^j) := by
  let n := i+3*j
  have hn : n < l+1 := by unfold n;omega
  have h₁ : n%3=i := by unfold n; omega
  have h₂ : n/3=j := by unfold n; omega
  have hw : weight n = 3*i+5*j := by rw [weight,h₁,h₂]
  refine ⟨fun r => if r=n then z else 0, ?_, ?_, ?_⟩
  · intro r
    dsimp
    split
    · subst r
      exact hz.mono (by omega)
    exact Small.zero
  · intro r h
    dsimp at h
    split at h
    · subst r; omega
    exact False.elim (h rfl)
  rw [sum_eq_single_of_mem n (mem_range.mpr hn)]
  · simp [atom,h₁,h₂,mul_assoc]
  intro r hr he
  simp [he]
/-- Coefficient bounds for a monic cubic relation of weighted degree nine. -/
structure Law (F : Type) [Field F] [Algebra F K] (v : K) (U V : K[X]) : Prop where
  degreeU : U.natDegree = 1
  degreeV : V.natDegree = 3
  cubic : ∃ a b c d : K, Small F v 4 a ∧ Small F v 3 b ∧ Small F v 6 c ∧
    Small F v 9 d ∧ U^3 = C a*V + C b*U^2 + C c*U + C d
theorem Law.term (h : Law F v U V) (hz : Small F v p z)
    (hl : p+3*i+5*j ≤ l) : Reduced F v U V l (C z * U^i * V^j) := by
  induction i using Nat.strong_induction_on generalizing j p z with
  | ind i ih =>
    by_cases hi : i<3
    · exact Reduced.basic hi hz hl
    obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := h.cubic
    have h₀ := ih (i-3) (by omega) (j:=j+1) (hz.mul ha) (by omega)
    have h₁ := ih (i-3+2) (by omega) (j:=j) (hz.mul hb) (by omega)
    have h₂ := ih (i-3+1) (by omega) (j:=j) (hz.mul hc) (by omega)
    have h₃ := ih (i-3) (by omega) (j:=j) (hz.mul hd) (by omega)
    have eq : U^i = U^(i-3)*U^3 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    rw [eq,he]
    convert ((h₀.add h₁).add h₂).add h₃ using 1
    simp only [pow_add,map_mul,pow_one]
    ring
theorem atom_degree (h : Law F v U V) (r : ℕ) (hz : z ≠ 0) :
    (C z * atom U V r).natDegree = r := by
  have hu : U ≠ 0 := fun e => by have := h.degreeU; simp [e] at this
  have hv : V ≠ 0 := fun e => by have := h.degreeV; simp [e] at this
  rw [atom,natDegree_mul (C_ne_zero.mpr hz) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)),
    natDegree_mul (pow_ne_zero _ hu) (pow_ne_zero _ hv),natDegree_C,natDegree_pow,natDegree_pow,
    h.degreeU,h.degreeV]
  omega
theorem Reduced.leading (hP : Reduced F v U V l P) (h : Law F v U V) (hp : P ≠ 0) :
    weight P.natDegree ≤ l ∧ ∃ z : K, Small F v (l-weight P.natDegree) z ∧ z ≠ 0 ∧
      P.leadingCoeff = z * (atom U V P.natDegree).leadingCoeff := by
  obtain ⟨f,hf,hw,he⟩ := hP
  let S := (range (l+1)).filter fun r => f r ≠ 0
  have hS : S.Nonempty := by
    by_contra hh
    apply hp
    rw [he]
    refine Finset.sum_eq_zero fun r hr => ?_
    have : f r = 0 := by_contra fun h₁ => hh ⟨r,mem_filter.mpr ⟨hr,h₁⟩⟩
    simp [this]
  obtain ⟨r,hr,hm⟩ := exists_max_image S id hS
  obtain ⟨hr,hne⟩ := mem_filter.mp hr
  let g (s : ℕ) := C (f s) * atom U V s
  have hd : P.natDegree ≤ r := by
    rw [he]
    apply natDegree_sum_le_of_forall_le
    intro s hs
    by_cases hz : f s = 0
    · simp [hz]
    rw [atom_degree h _ hz]
    exact hm s (mem_filter.mpr ⟨hs,hz⟩)
  have hc : P.coeff r = f r * (atom U V r).leadingCoeff := by
    rw [he,finsetSum_coeff,sum_eq_single_of_mem r hr]
    · have hj : (g r).leadingCoeff = f r * (atom U V r).leadingCoeff := by
        unfold g
        rw [leadingCoeff_mul,leadingCoeff_C]
      rw [leadingCoeff] at hj
      have hgr : (g r).natDegree=r := atom_degree h _ hne
      rw [hgr] at hj
      exact hj
    intro s hs he'
    by_cases hz : f s = 0
    · simp [hz]
    apply coeff_eq_zero_of_natDegree_lt
    rw [atom_degree h _ hz]
    exact lt_of_le_of_ne (hm s (mem_filter.mpr ⟨hs,hz⟩)) he'
  have hu : U ≠ 0 := fun e => by have := h.degreeU; simp [e] at this
  have hv : V ≠ 0 := fun e => by have := h.degreeV; simp [e] at this
  have hh : P.natDegree = r := natDegree_eq_of_le_of_coeff_ne_zero hd (by
    rw [hc]
    exact mul_ne_zero hne (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))))
  rw [hh]
  exact ⟨hw r hne,f r,hf r,hne,by rw [leadingCoeff,hh,hc]⟩
end Aster71.Plane.Cubic18
end
end
section
/-! A multiplicity estimate for a pencil of polynomials on a cubic graph. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module
open scoped Classical
variable{F K:Type} [Field F][Field K][Algebra F K]
 {v a b c d e z B:K}{i j k l p q r s W T R M:ℕ}{P Q U V Y₃ D:K[X]}
inductive Stripe(F:Type) [Field F] [Algebra F K] (v:K) (Y₃:K[X])
  (W T:ℕ):K[X]→ Prop where
 | zero:Stripe F v Y₃ W T 0
 | add {P Q:K[X]}:Stripe F v Y₃ W T P→ Stripe F v Y₃ W T Q→ Stripe F v Y₃ W T (P+Q)
 | term {p i j:ℕ} {z:K}:Small F v p z→p+2*i+3*j≤W→i+3*j≤T →
   Stripe F v Y₃ W T (C z*Polynomial.X^i*Y₃^j)
theorem Stripe.clear(hP:Stripe F v Y₃ W T P)(hB:Small F v 1 B)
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
theorem Small.rays{x u:K}(hx:Transcendental F x)(hu:u≠0)
  (hr:∀i≤M,Small F v p (u*x^i)):M≤p:=by
 choose f hdeg hf using fun i:Fin (M+1)=>hr i.val (by omega)
 let g (i:Fin (M+1)):degreeLT F (p+1):=
  ⟨f i,by rw[degreeLT_succ_eq_degreeLE,mem_degreeLE,←natDegree_le_iff_degree_le];exact hdeg i⟩
 have hi:LinearIndependent F g:=by
  apply LinearIndependent.of_comp ((aeval v).toLinearMap.comp (degreeLT F (p+1)).subtype)
  convert independent_times (trans_powers hx (M+1)) hu using 1
  funext i
  exact hf i
 have hi':=hi.map' (degreeLTEquiv F (p+1)).toLinearMap
  (LinearMap.ker_eq_bot.mpr (degreeLTEquiv F (p+1)).injective)
 have h:=hi'.fintype_card_le_finrank
 rw[finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
 omega
theorem linear_coprime(hd:a*d-b*c≠0):
  IsCoprime (C c*Polynomial.X+C d) (C a*Polynomial.X+C b):=by
 refine⟨C ((a*d-b*c)⁻¹*a),C ((a*d-b*c)⁻¹*(-c)),?_⟩
 have hi:=congrArg (C:K →+* K[X]) (inv_mul_cancel₀ hd)
 simp only[map_neg,map_sub,map_mul,map_one] at hi ⊢
 linear_combination hi
theorem Law.bound(h:Law F v U V)(hD:Reduced F v U V l D)(hd:D≠0)
  (ha:a≠0)(hc:c≠0)(hdet:a*d-b*c≠0)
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
  have h₁:IsCoprime ((C c*Polynomial.X+C d)^M) ((C a*Polynomial.X+C b)^M):=(linear_coprime hdet).pow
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
 have:=Small.rays hx hzne hh
 have:=weight_le D.natDegree
 omega
/-- The slope bound for powers of a fractional linear generator. -/
theorem Stripe.bound(hD:Stripe F v Y₃ W T D)(hd:D≠0)(hB:Small F v 1 B)(hB₀:B≠0)
  (h:Law F v (C B*Polynomial.X) (C B^2*Y₃))
  (ha:a≠0)(hc:c≠0)(hdet:a*d-b*c≠0)
  (hx:Transcendental F (a/c))
  (hr:∀j≤M, ∃P,Stripe F v Y₃ W T P ∧
   P*(C c*Polynomial.X+C d)^j=D*(C a*Polynomial.X+C b)^j):
  8*M≤4*W+T:=by
 let R:=(W+T)/3
 have he:∀j≤M, ∃P,Reduced F v (C B*Polynomial.X) (C B^2*Y₃) (W+R) P ∧
   P*(C c*Polynomial.X+C d)^j=C (B^R)*D*(C a*Polynomial.X+C b)^j:=by
  intro j hj
  obtain⟨P,hP,hP'⟩:=hr j hj
  exact⟨_,hP.clear hB h rfl,by rw[mul_assoc,mul_assoc,hP']⟩
 have hh:=h.bound (hD.clear hB h (R:=R) rfl)
  (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hB₀)) hd) ha hc hdet hx he
 unfold R at hh
 omega
end Aster71.Plane.Cubic18
end
end
section
/-! A cubic vector field forces a fractional-linear first integral to have
a nonconstant value at infinity. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module
open scoped Classical
variable{F K Φ:Type} [Field F][Field K][Field Φ][Algebra F K][Algebra K Φ]
 {x z:Φ}{D:Derivation ℤ Φ Φ}{a b c d r:K}{Y₃:K[X]}
local notation "ι" => algebraMap K Φ
private theorem not_quadratic(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)(hr:r≠0)
  (P:K[X])(hp:P.natDegree≤2)(he:ι r*D x=aeval x P):False:=by
 have hi:C r*Y₃=P:=transcendental_iff_injective.mp hx
  (by rw[map_mul,aeval_C,hy,he])
 rw[←hi,natDegree_C_mul hr,hd] at hp
 omega
theorem generator_data(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)
  (hK:∀r:K, ∃P:K[X],P.natDegree≤1∧aeval x P=D (ι r))
  (hF:∀r:K,IsAlgebraic F r→ ∃s:K,D (ι r)=ι s)
  (hz:Transcendental K z)(hfix:D z=0)
  (hm:z*(ι c*x+ι d)=ι a*x+ι b)(hn:ι c*x+ι d≠0):
  a≠0∧c≠0∧a*d-b*c≠0∧Transcendental F (a/c):=by
 have hdet:a*d-b*c≠0:=by
  have h:ι (a*d-b*c)≠0:=by
   rw[map_sub,map_mul,map_mul]
   have he:ι a*ι d-ι b*ι c=(ι a-z*ι c)*(ι c*x+ι d):=by
    linear_combination ι c*hm
   rw[he]
   exact mul_ne_zero (denom_ne hz hm hn) hn
  exact fun he=>h (by rw[he,map_zero])
 obtain⟨P,hp,hP⟩:=hK a
 obtain⟨Q,hq,hQ⟩:=hK b
 obtain⟨S,hs,hS⟩:=hK c
 obtain⟨T,ht,hT⟩:=hK d
 have hc:c≠0:=by
  intro hc
  rw[hc,map_zero,zero_mul,zero_add] at hm hn
  rw[hc,mul_zero,sub_zero] at hdet
  have hv:=congrArg D hm
  simp only[map_add,D.leibniz,hfix,smul_zero,add_zero,smul_eq_mul] at hv
  refine not_quadratic hx hd hy hdet ((C a*Polynomial.X+C b)*T -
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
   apply hdet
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
  refine not_quadratic hx hd hy (mul_ne_zero hn' hc)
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
 exact⟨fun he=>hu.ne_zero (by rw[he,zero_div]),hc,hdet,hu⟩
theorem law_of_graph{v e:K}(hb:b≠0)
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
end Aster71.Plane.Cubic18
end
end
section
/-! The first two coordinates give a rational tower, and the vector field
is affine in the next coordinate on the second field. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module Deck
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{D:Derivation ℤ Φ Φ}{x y:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
def uv(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(i:Fin 2):base φ 2:=
 ⟨axis φ i.castSucc.castSucc,base_axis (ι:=2) (j:=i.castSucc.castSucc) φ ⟨by fin_cases i<;>decide,by fin_cases i<;>decide⟩⟩
def ground(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):IntermediateField E (base φ 2):=
 IntermediateField.adjoin E {uv φ 0}
theorem ground_trans(hi:AlgebraicIndependent E (first φ)):
  Transcendental (ground φ) (uv φ 1):=by
 have hh:AlgebraicIndependent E (uv φ):=
  AlgebraicIndependent.of_comp (base φ 2).val
   (hi.comp Fin.castSucc (Fin.castSucc_injective 2))
 have ht:=hh.transcendental_adjoin (i:=1) (s:={0}) (by decide)
 rw[Set.image_singleton] at ht
 rw[ground,IntermediateField.transcendental_adjoin_iff]
 exact ht
theorem ground_all(r:K):r∈IntermediateField.adjoin (ground φ) {uv φ 1}:=by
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
private theorem pure_simple{F L:Type} [Field F][Field L][Algebra F L]
  {v r:L}(hz:Transcendental F v)
  (ha:r∈IntermediateField.adjoin F {v})(hy:IsAlgebraic F r):
  ∃c:F,r=algebraMap F L c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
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
theorem ground_motion(hi:AlgebraicIndependent E (first φ))(hf:Flow φ d₀ D)
  (r:K)(hr:IsAlgebraic (ground φ) r):∃s:K,D (κ r)=κ s:=by
 obtain⟨f,rfl⟩:=pure_simple (ground_trans hi) (ground_all r) hr
 have hh:D (κ f.val)∈K:=by
  refine IntermediateField.adjoin_induction (F:=E)
   (motive:=fun u _=>D (κ u)∈K) ?_ ?_ ?_ ?_ ?_ f.property
  · rintro _ (rfl:_=_)
    change D (axis φ 0)∈K
    rw[hf.next 0 (by decide)]
    exact base_axis φ ⟨by decide,by decide⟩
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
theorem base_motion(hf:Flow φ d₀ D)(r:K):Affine φ (D (κ r)):=by
 change Affine φ (D r.val)
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>Affine φ (D x))
  ?_ ?_ ?_ ?_ ?_ r.property
 · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hf.next 0 (by decide)]
     exact Affine.constant (base_axis φ ⟨by decide,by decide⟩)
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
end Aster71.Plane.Cubic18
end
end
section
/-! Passage from the graph's bihomogeneous bounds to the cubic chart. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Finset Module Deck Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {i j k W T:ℕ}{z:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
def tilt(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 3 else 0
theorem tilt_eq(x:Coord →₀ ℕ):Finsupp.weight tilt x=x 2+3*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,tilt]
 omega
def entry(φ:MvPolynomial Coord E →ₐ[E] Φ)(e:E)(ν:Coord →₀ ℕ):base φ 2:=
 algebraMap E (base φ 2) e*uv φ 0^ν 0*uv φ 1^ν 1
theorem entry_small(e:E)(ν:Coord →₀ ℕ):
  Small F (uv φ 1) (ν 1) (entry φ e ν):=by
 let a:=algebraMap E (base φ 2) e*uv φ 0^ν 0
 have ha:a∈F:=mul_mem ((ground φ).algebraMap_mem _)
  (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _)
 have h₀:Small F (uv φ 1) 0 a:=Small.const (⟨a,ha⟩:F)
 exact(h₀.mul ((Small.self F (uv φ 1)).pow (ν 1))).mono (by omega)
theorem entry_value(e:E)(ν:Coord →₀ ℕ):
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
theorem sheet_lift{Y₃:Polynomial K}(hY:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)
  (hz:z∈sheet φ Fin.val tilt W T):
  ∃P,Stripe F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P=z:=by
 obtain⟨Q,hq,ht,rfl⟩:=hz
 have lift (s:Finset (Coord →₀ ℕ)) (hs:s⊆Q.support):
   ∃P,Stripe F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P =
    φ (∑ν∈s,MvPolynomial.monomial ν (Q.coeff ν)):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,.zero,by simp⟩
  | @insert ν s hn ih=>
   have hν:=hs (mem_insert_self ν s)
   have hu:Contact.ord ν≤W:=hq ν hν
   rw[Contact.ord_eq] at hu
   have hv:=ht ν hν
   rw[tilt_eq] at hv
   obtain⟨P,hP,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   refine⟨_,(Stripe.term (entry_small (φ:=φ) (Q.coeff ν) ν) hu hv).add hP,?_⟩
   rw[sum_insert hn,map_add,he,map_add,map_mul,map_mul,map_pow,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,hY,entry_value]
 simpa only[←MvPolynomial.as_sum] using lift Q.support (fun _ h=>h)
def part(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (i j:ℕ):base φ 2:=
 ∑ν∈H.support,if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
theorem part_small(hw:WeightCap Fin.val 7 H)(i j:ℕ):
  Small F (uv φ 1) (7-2*i-3*j) (part φ H i j):=by
 let f (ν:Coord →₀ ℕ):=if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
 have aux (s:Finset (Coord →₀ ℕ)) (hs:s⊆H.support):
   Small F (uv φ 1) (7-2*i-3*j) (∑ν∈s,f ν):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];exact Small.zero
  | @insert ν s hν ih=>
   rw[sum_insert hν]
   refine Small.add ?_ (ih (fun _ h=>hs (mem_insert_of_mem h)))
   have hj:Contact.ord ν≤7:=hw ν (hs (mem_insert_self ν s))
   rw[Contact.ord_eq] at hj
   unfold f
   split
   · exact(entry_small _ _).mono (by omega)
   exact Small.zero
 exact aux _ (fun _ h=>h)
theorem top_nonzero(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:WeightCap tilt 3 H)(h:4<Banner.width H):part φ H 3 0≠0:=by
 have hh:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 obtain⟨ν,hν,hmax⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hh)
  (fun x=>Finsupp.weight Banner.scale x)
 have hv:4<Banner.tail ν:=by
  change 4<H.support.sup (fun x=>Finsupp.weight Banner.scale x) at h
  rwa[hmax] at h
 rw[Banner.tail_eq] at hv
 have hu:=ht ν hν
 rw[tilt_eq] at hu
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
  rw[entry_value,h₁,h₂,pow_zero,mul_one]
 rw[ht',he,map_zero,zero_mul]
theorem part_total(ht:WeightCap tilt 3 H):
  φ H=κ (part φ H 0 1)*axis φ 3+κ (part φ H 3 0)*axis φ 2^3 +
   κ (part φ H 2 0)*axis φ 2^2+κ (part φ H 1 0)*axis φ 2 +
   κ (part φ H 0 0):=by
 conv_lhs=>rw[H.as_sum,map_sum]
 simp only[part,map_sum,sum_mul,←sum_add_distrib]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 have hu:=ht ν hν
 rw[tilt_eq] at hu
 rw[entry_value]
 have hh:(ν 2=0∧ν 3=1)∨(ν 2=3∧ν 3=0)∨(ν 2=2∧ν 3=0) ∨
   (ν 2=1∧ν 3=0)∨(ν 2=0∧ν 3=0):=by omega
 rcases hh with ⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩<;>simp[h₂,h₃]
open Polynomial in
theorem chart(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(h:4<Banner.width H):
  ∃(B:K) (Y₃:Polynomial K),B≠0∧Small F (uv φ 1) 1 B ∧
   Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3 ∧
   Law F (uv φ 1) (C B*Polynomial.X) (C B^2*Y₃):=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=top_nonzero hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(part_total (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨b,Y₃,hb,part_small hw 3 0,hd,?_,law_of_graph (a:=a) (c:=c) (d:=d) (e:=e)
  hb (part_small hw 0 1) (part_small hw 3 0) (part_small hw 2 0)
  (part_small hw 1 0) (part_small hw 0 0) hd ?_⟩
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
end Aster71.Plane.Cubic18
end
end
section
/-! Multiplicities of constant factors on a cubic graph. The two weights
are the usual index and the exponents of the last two axes with weights 1 and 3. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem graph_mem(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈roofField φ:=by
 have hi (i:Coord):axis φ i∈roofField φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈roofField φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
theorem pencil(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hz:δ z=0)(htr:Transcendental K z)(hg:axis φ 2∈IntermediateField.adjoin K {z})
  (hu:u≠0)(hs:∀j≤M,u*z^j∈sheet φ Fin.val tilt W T):
  8*M≤4*W+T:=by
 obtain⟨B,Y₃,hB,hB',hd₃,hy,hL⟩:=chart hp hn hw ht hq
 have hi:=independent hp hn
 have hx:Transcendental K (axis φ 2):=axis_trans hi 2
 obtain⟨D,hD,hDz⟩:=has_flow hd hn
 obtain⟨a,b,c,d,he,hne⟩:=mobius hx (graph_mem hφ hy z) hg
 have hxy:aeval (axis φ 2) Y₃=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact hy
 obtain⟨ha,hc,hdet,htrans⟩:=generator_data hx hd₃ hxy (base_motion hD)
  (ground_motion hi hD) htr (hDz z hz) he hne
 obtain⟨Q,hQ,hQe⟩:=sheet_lift hy (show u∈sheet φ Fin.val tilt W T by
  simpa using hs 0 (Nat.zero_le M))
 have hQ₀:Q≠0:=fun he=>hu (by rw[←hQe,he,map_zero])
 refine hQ.bound hQ₀ hB' hB hL ha hc hdet htrans ?_
 intro j hj
 obtain⟨P,hP,hPe⟩:=sheet_lift hy (hs j hj)
 refine⟨P,hP,transcendental_iff_injective.mp hx ?_⟩
 simp only[map_mul,map_pow,map_add,aeval_C,aeval_X,hPe,hQe]
 rw[mul_assoc,←mul_pow,he]
theorem copy_bound(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hh:h≠0)(hf:f∈parts h)
  (hcloud:cloud E h≤ sheet φ Fin.val tilt w n)
  (hz:δ (f.coeff i)=0)(htr:Transcendental K (f.coeff i))
  (hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}):
  8*copies h f≤4*w+n:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hcloud
 apply natural_coeff (c:=5*c)
 intro N
 have ht' (j:ℕ) (hj:j≤N*copies h f):
   y*h.leadingCoeff^N*f.coeff i^j∈sheet φ Fin.val tilt (N*w+c) (N*n+c):=by
  rw[mul_assoc]
  exact hs N _ (factor_member E hh hf i N j hj)
 have h:=pencil hp hφ hn hd hw ht hq hz htr hg
  (mul_ne_zero hy (pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hh))) ht'
 convert h using 1<;>ring
/-- The only extra cost beyond the two affine sheets is a bound on total degree,
as in the ordinary guard. -/
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hh:h≠0)(hmain:cloud E h≤ sheet φ (fun _=>1) (fun _=>1) a a)
  (hcloud:cloud E h≤ sheet φ Fin.val tilt w n)
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  Guarded E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_factor hφ hh hf hmain i)
  (copies_pos hf) ha ?_ hz
 by_contra htr
 change Transcendental K (f.coeff i) at htr
 have hcut:Cut φ 2 tilt 3:=make_cut (by decide) (by decide) (by decide) ht
  ((hp H).mpr (dvd_refl _)) hn
 have hlast:cloud E h≤ sheet φ tilt tilt n n:=by
  intro z hz
  obtain⟨P,_,hP,he⟩:=hcloud hz
  exact⟨P,hP,hP,he⟩
 have hr:=ribbon_factor hφ hh hf hlast i
 rcases hk with hk | ⟨hk,hk'⟩
 · obtain⟨v,hv⟩:=single φ δ _ hz htr
   have h:=hcut.width_bound hφ hr (trans_block htr hv)
   change 1*copies _ _*(1*3)≤3*n at h
   omega
 by_cases hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}
 · have:=copy_bound hp hφ hn hd hw ht hq hh hf hcloud hz htr hg
   omega
 have hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i})
   (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
  apply linearIndependent_fin2.mpr
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun b hb=>hg ?_⟩
  rw[←hb,Algebra.smul_def,mul_one]
  exact b.property
 have h:=hcut.width_bound hφ hr (trans_block htr hi)
 change 2*copies _ _*(1*3)≤3*n at h
 omega
end Aster71.Plane.Cubic18
end
end
section
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
abbrev scale:=Plane.Cubic18.tilt
def tail(x:Shape):=Finsupp.weight scale x
theorem tail_eq(x:Shape):tail x=x 2+3*x 3:=Plane.Cubic18.tilt_eq x
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega
def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)
def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)
theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega
theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E
theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner.Tilt18
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)
def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance
theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega
theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg
end Aster71.Banner.Tilt18
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)
theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]
end Aster71.Banner.Tilt18
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
end Aster71.Banner.Tilt18
end
end
end
section
/-! Relate the new roof to the full space and the cubic guard. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {k l a w n m p:ℕ}{h:Polynomial Φ}
theorem width_lower(hn:pderiv 3 H≠0):3≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=highest scale H _ hν
 rw[tail_eq] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem width_three(hn:pderiv 3 H≠0)
  (ht:∀ν∈H.support,ν 2+3*ν 3≤3):width H=3:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (width_lower hn)
 change tail ν≤3
 rw[tail_eq]
 exact ht ν hν
theorem roof_cloud(hr:h∈roof φ l a w (n+1)):
  cloud E h≤ sheet φ Fin.val scale w n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 exact⟨P,fun x hx=>(strip_mem.mp (tail_mem.mp hP x hx)).2.1,
  fun x hx=>Nat.le_of_lt_succ (strip_mem.mp (tail_mem.mp hP x hx)).2.2,he⟩
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:WeightCap Fin.val 7 H)(ht:width H=3)(hq:4<Banner.width H)
  (hh:h≠0)(hr:h∈roof φ l a w (n+1))
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  Guarded E δ h k:=by
 refine Plane.Cubic18.guarded hp hφ hn hd hv ha hw
  (cap_equiv.mp ht.le) hq hh ?_ (roof_cloud hr) hk
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 have hA:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(strip_mem.mp (tail_mem.mp hP x hx)).1
 exact⟨P,hA,hA,he⟩
end Aster71.Banner.Tilt18
end
end
section
/-! Kernel-computable prefixes for the weight (1,3). -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Tilt18
open Finset Contact
open scoped Classical
def «prefix» (a w h : ℕ) := Slope18.tally 3 a w h
theorem prefix_eq{a w:ℕ}(ha:w≤a)(h:ℕ):
  (strip a w h).card = «prefix» a w h := by
 rw [«prefix»,←Slope18.tally_eq (Or.inr rfl) ha]
 congr 1
 ext x
 simp only[strip,mem_filter,tail_eq,Slope18.strip,Slope18.grade]
end Aster71.Banner.Tilt18
end
section
/-! Tiers with inclusive thresholds in the (1,3) weight. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Tilt18
open Finset Biv Contact Swell.Tiers
open scoped Classical
variable{a b u w i j t z n k q:ℕ}{o:Swell.Tiers}
theorem strip_all(ha:w≤a):(strip a w (w+1)).card=massFast a w:=by
 rw[←mass_fast ha,sizeBox]
 refine congrArg Finset.card (filter_true_of_mem ?_)
 intro x hx
 rw[tail_eq]
 rw[entry,ord_eq] at hx
 omega
theorem row_sum(a w q j:ℕ):
  (∑t∈range j,(row a w q t).card)=(strip a w (j-q)).card:=by
 induction j with
 | zero=>simp[strip]
 | succ j ih=>rw[sum_range_succ,ih,row_split]
theorem inc_sum(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)(j:ℕ):
  (∑t∈range j,increment a w b u q t) =
   (strip a w j).card-(strip (a-b) (w-u) (j-q)).card:=by
 have he:=sum_congr (s₁:=range j) rfl (fun t _=>
  show increment a w b u q t+(row (a-b) (w-u) q t).card=(row a w 0 t).card from
   Nat.sub_add_cancel (hf t))
 rw[sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
 omega
theorem strip_mono(a w:ℕ)(h:i≤ j):
  (strip a w i).card≤(strip a w j).card:=
 card_le_card (fun _ hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
  (mem_filter.mp hx).2 h⟩)
theorem inc_full(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:q≤u)(hu:u≤w):
  (∑t∈range (w+1),increment a w b u q t)≤ massFast a w-massFast (a-b) (w-u):=by
 rw[inc_sum hf,strip_all ha,←strip_all hr]
 exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _
def reach(w r:ℕ):=min w r
def mark(w r:ℕ):=min r ((4*w+r)/8)
def feeAt(w z t:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::ps=>if t≤reach w p.1 then p.2 else feeAt w z t ps
def rowFee(o:Swell.Tiers)(w t:ℕ):=feeAt w o.z t o.levels
def rebate(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=reach w p.1
  («prefix» a w (s+1) - «prefix» (a-b) (w-u) (s+1-q))*(first z ps-p.2) +
   rebate a w b u z q ps
theorem lowFee{ps:List (ℕ×ℕ)}(hv:valid z ps):
  first z ps≤feeAt w z t ps:=by
 induction ps with
 | nil=>exact le_rfl
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw[feeAt,first]
  split
  · exact le_rfl
  exact hv.1.trans (ih hv.2)
theorem savings{ps:List (ℕ×ℕ)}
  (hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hu:q≤u)(huw:u≤w)
  (hv:valid z ps):
  (∑t∈range (w+1),increment a w b u q t*feeAt w z t ps) +
   rebate a w b u z q ps≤(massFast a w-massFast (a-b) (w-u))*z:=by
 induction ps with
 | nil=>
  simp only[rebate,feeAt,add_zero,←sum_mul]
  exact Nat.mul_le_mul_right _ (inc_full hf ha hr hu huw)
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  let s:=reach w p.1
  have hs:s≤w:=min_le_left ..
  let g:=first z ps-p.2
  let f:=increment a w b u q
  have h₁:=sum_le_sum (s:=range (w+1)) (fun t _=>
   show f t*feeAt w z t (p::ps)+f t*(if t≤s then g else 0) ≤
    f t*feeAt w z t ps by
    rw[←mul_add,feeAt]
    have ht:=lowFee (w:=w) (t:=t) hv.2
    change f t*((if t≤s then p.2 else _)+_)≤_
    apply Nat.mul_le_mul_left
    unfold g
    split<;>omega)
  rw[sum_add_distrib,Swell.piece_sum f (by omega:s≤w)] at h₁
  have h₂:=ih hv.2
  unfold f g at h₁
  rw[inc_sum hf,prefix_eq ha,prefix_eq hr] at h₁
  unfold s at h₁
  rw[rebate]
  omega
def test(o:Swell.Tiers)(N:ℕ→ℕ→Bool)(a w b u:ℕ):Bool:=
 decide (w≤a∧3≤u∧u≤w∧w-u≤a-b) &&
 (valid o.z o.levels &&
  decide ((massFast a w-massFast (a-b) (w-u))*o.z≤o.cap+rebate a w b u o.z 3 o.levels)) &&
 N (mark w w) o.z &&
 o.levels.all (fun p=>N (mark w (reach w p.1)) p.2)
theorem bound{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)
  (hf:∀t,(row (a-b) (w-u) 3 t).card≤(row a w 0 t).card):
  (∑t∈range (w+1),increment a w b u 3 t*rowFee o w t)≤o.cap:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨ha,h3,hu,hr⟩,hv,hc⟩,_⟩,_⟩:=h
 exact Nat.le_of_add_le_add_right ((savings hf ha hr h3 hu hv).trans hc)
theorem mark_valid(hn:n≤t)(ht:t≤w):
  n≤mark w t∨(n<2*(mark w t+1)∧4*w+n<8*(mark w t+1)):=by
 unfold mark
 omega
theorem node{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)(hn:n≤w):
  ∃k,(n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1)))∧N k (rowFee o w n)=true:=by
 simp only[test,Bool.and_eq_true] at h
 obtain⟨⟨_,hz⟩,hs⟩:=h
 unfold rowFee
 generalize o.levels=xs at hs ⊢
 induction xs with
 | nil=>exact⟨mark w w,mark_valid hn le_rfl,hz⟩
 | cons p ps ih=>
  simp only[List.all_cons,Bool.and_eq_true] at hs
  rw[feeAt]
  split
  · rename_i ht
    exact⟨_,mark_valid ht (min_le_left ..),hs.1⟩
  exact ih hs.2
end Aster71.Banner.Tilt18
end
section
/-! Strengthening the (1,3) slice by adjoining a narrow strip on each higher row. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F H:MvPolynomial Coord E}
 {x:Shape}{a b u w i j t z n k q r l p:ℕ}
def strip(a w k n:ℕ):=
 (Tilt18.strip a w (n+1)).filter (fun x=>Tilt18.tail x≤k∨x 2<3∧x 1≤k)
def box(E:Type)[Field E](a w k n:ℕ):=
 restrictSupport E (↑(strip a w k n):Set Shape)
def view(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):=
 (box E a w k n).map φ.toLinearMap
theorem strip_mem:x∈strip a w k n↔x.degree≤a∧ord x≤w∧Tilt18.tail x≤n ∧
  (Tilt18.tail x≤k∨x 2<3∧x 1≤k):=by
 rw[strip,mem_filter,Tilt18.strip_mem]
 omega
theorem box_mem:F∈box E a w k n↔ ∀x∈F.support,x∈strip a w k n:=
 mem_restrictSupport_iff E
instance finite_box:Module.Finite E (box E a w k n):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance finite_view:Module.Finite E (view φ a w k n):=by unfold view;infer_instance
theorem box_size(E:Type)[Field E](a w k n:ℕ):
  finrank E (box E a w k n)=(strip a w k n).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem box_le(E:Type)[Field E](a w k n:ℕ):
  box E a w k n≤Tilt18.tailBox E a w (n+1):=by
 intro P hP
 exact Tilt18.tail_mem.mpr (fun x hx=>(mem_filter.mp (box_mem.mp hP x hx)).1)
theorem view_le_tilt(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤Tilt18.tailView φ a w (n+1):=
 Submodule.map_mono (box_le ..)
theorem view_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro P hP
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=strip_mem.mp (box_mem.mp hP x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[ord_eq] at hw;omega⟩
theorem small_le(E:Type)[Field E](a w k n:ℕ)(h:k≤n):
  Tilt18.tailBox E a w (k+1)≤box E a w k n:=by
 intro P hP
 refine box_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,ht⟩:=Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hP x hx)
 exact strip_mem.mpr ⟨ha,hw,by omega,Or.inl (by omega)⟩
def slope(k:ℕ)(i:Coord):ℕ:=if i=2 then k+2 else if i=3 then 3*(k+1) else 0
theorem slope_eq(k:ℕ)(x:Shape):
  Finsupp.weight (slope k) x=(k+1)*Tilt18.tail x+x 2:=by
 rw[Finsupp.weight_eq_sum,Tilt18.tail_eq]
 simp[Fin.sum_univ_succ,smul_eq_mul,slope]
 ring
theorem slope_lower(ht:Tilt18.width H=3)(hq:4<Banner.width H)(k:ℕ):
  (k+1)*3+3≤weightedTotalDegree (slope k) H:=by
 have hh:H≠0:=fun he=>by simp[he,Banner.width,weightedTotalDegree] at hq
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh)
  (fun x=>Finsupp.weight Banner.scale x)
 have hz:4<Banner.tail x:=by rw[Banner.width,weightedTotalDegree,he] at hq;exact hq
 have hu:Tilt18.tail x≤3:=(highest Tilt18.scale H _ hx).trans ht.le
 rw[Banner.tail_eq] at hz
 rw[Tilt18.tail_eq] at hu
 refine le_trans ?_ (highest (slope k) H _ hx)
 rw[slope_eq,Tilt18.tail_eq,show x 2=3 by omega,show x 3=0 by omega]
theorem slope_floor(hF:F≠0)(k:ℕ):
  (k+1)*Tilt18.width F≤weightedTotalDegree (slope k) F:=by
 obtain⟨x,hx,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>Finsupp.weight Tilt18.scale x)
 refine le_trans ?_ (highest (slope k) F _ hx)
 rw[slope_eq,Tilt18.width,weightedTotalDegree,he]
 exact Nat.le_add_right ..
theorem slope_upper(hf:F∈box E a w k n)(hr:k<Tilt18.width F):
  weightedTotalDegree (slope k) F≤(k+1)*Tilt18.width F+2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[slope_eq]
 have ht:Tilt18.tail x≤Tilt18.width F:=highest Tilt18.scale F _ hx
 rcases (strip_mem.mp (box_mem.mp hf x hx)).2.2.2 with h|h
 · have hh:=Nat.mul_le_mul_left (k+1) (show Tilt18.tail x+1≤Tilt18.width F by omega)
   rw[Nat.mul_add,Nat.mul_one] at hh
   rw[Tilt18.tail_eq] at h hh ⊢
   omega
 exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (by omega)
theorem product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H):
  H*F∈box E a w k (2*k)↔F∈Tilt18.residualTail H a w (k+1):=by
 rw[←Tilt18.tail_product hh hb hu]
 refine⟨fun hf=> ?_,fun hf=>small_le E a w k (2*k) (by omega) hf⟩
 by_cases hF:F=0
 · rw[hF,mul_zero];exact zero_mem _
 have hc:=box_le _ _ _ _ _ hf
 rw[Tilt18.tail_iff (mul_ne_zero hh hF)] at hc ⊢
 refine⟨hc.1,hc.2.1,?_⟩
 by_contra! hn
 have h:=slope_upper hf (by omega)
 rw[weight_mul _ hh hF,Tilt18.width,weight_mul _ hh hF] at h
 have he:weightedTotalDegree Tilt18.scale H=3:=ht
 rw[he,Nat.mul_add] at h
 have h₀:=slope_lower ht hq k
 have h₁:=slope_floor hF k
 unfold Tilt18.width at h₁
 omega
theorem rank_sum(hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Tilt18.width H=3)(hq:4<Banner.width H)(k:ℕ):
  finrank E (view φ a w k (2*k))+
   (Tilt18.strip (a-H.totalDegree) (w-idx H) (k+1-3)).card =
   (strip a w k (2*k)).card:=by
 have hk:box E a w k (2*k)⊓LinearMap.ker φ.toLinearMap =
   (Tilt18.residualTail H a w (k+1)).map (LinearMap.mulLeft E H):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E a w k (2*k)∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(product hh hb hu ht hq).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(product hh hb hu ht hq).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E a w k (2*k))).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,inj_map_dim _ hx,
  Tilt18.residualTail,Tilt18.tail_size,box_size,ht] at hg
 exact hg
end Aster71.Banner.Ridge18
end
end

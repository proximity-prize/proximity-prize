import ProximityPrize.SubmissionLower.FlatCount20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry Finset
open scoped Classical
/-- b is the cardinality of the second seed interval, before division by 88024. -/
structure hXb(b:ℚ):Prop where
 lo:235000≤b
 hi:b≤343392
namespace hXb
variable{b:ℚ}{F:R}{P:Ideal R}{d:ℕ}
def unit(b:ℚ):ℚ:=88024/(4*b)
def rate(b:ℚ)(F:R):ℚ:=3/4*intrinsic F+bbg F*unit b
def weak(b:ℚ):ℚ:=
 3/4*((2*14448^2/88024^2*5+14448*(2*73576-14448)/88024^2)/Dual.V)+unit b
def aSA(F:R):Prop:=
 1≤bbi F∧((4≤bbh F∧6≤bbg F)∨(1≤bbh F∧23≤bbg F))
def deep(F:R):Prop:=
 1≤bbi F∧((4≤bbh F∧9≤bbg F)∨(1≤bbh F∧23≤bbg F))
variable(B:hXb b)
include B
theorem aay:88024/(4*343392:ℚ)≤unit b∧unit b≤88024/(4*235000:ℚ):=by
 have hb:0<b:=lt_of_lt_of_le (by norm_num) B.lo
 exact⟨div_le_div_of_nonneg_left (by norm_num) (by positivity)
   (mul_le_mul_of_nonneg_left B.hi (by norm_num)),
  div_le_div_of_nonneg_left (by norm_num) (by norm_num)
   (mul_le_mul_of_nonneg_left B.lo (by norm_num))⟩
theorem abu:weak b≤hXd:=by
 unfold weak hXd Dual.V
 linarith only[B.aay.2]
theorem low(p:baC P F d)(hy:1≤bbi F)(hx:5≤bbh F)
  (hb:1≤bbg F):weak b≤rate b F:=by
 have hs:0≤unit b:=le_trans (by norm_num) B.aay.1
 have ha:(1:ℚ)≤bbg F:=by exact_mod_cast hb
 have h₀:(1:ℚ)≤bbi F:=by exact_mod_cast hy
 have h₁:(5:ℚ)≤bbh F:=by exact_mod_cast hx
 rw[weak,rate,p.hXe,Dual.V]
 linarith only[h₀,h₁,mul_le_mul_of_nonneg_right ha hs]
theorem regular(p:baC P F d)(h:aSA F):weak b≤rate b F:=by
 have hs:0≤unit b:=le_trans (by norm_num) B.aay.1
 have h₀:(1:ℚ)≤bbi F:=by exact_mod_cast h.1
 rw[weak,rate,p.hXe,Dual.V]
 rcases h.2 with ⟨hx,hb⟩|⟨hx,hb⟩
 · have ha:(6:ℚ)≤bbg F:=by exact_mod_cast hb
   have h₁:(4:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[h₀,h₁,mul_le_mul_of_nonneg_right ha hs,B.aay.1]
 have ha:(23:ℚ)≤bbg F:=by exact_mod_cast hb
 have h₁:(1:ℚ)≤bbh F:=by exact_mod_cast hx
 linarith only[h₀,h₁,mul_le_mul_of_nonneg_right ha hs,B.aay.1]
theorem avN(p:baC P F d)(h:deep F):1026/1000*hXd≤rate b F:=by
 have hs:0≤unit b:=le_trans (by norm_num) B.aay.1
 have h₀:(1:ℚ)≤bbi F:=by exact_mod_cast h.1
 rw[hXd,rate,p.hXe,Dual.V]
 rcases h.2 with ⟨hx,hb⟩|⟨hx,hb⟩
 · have ha:(9:ℚ)≤bbg F:=by exact_mod_cast hb
   have h₁:(4:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[h₀,h₁,mul_le_mul_of_nonneg_right ha hs,B.aay.1]
 have ha:(23:ℚ)≤bbg F:=by exact_mod_cast hb
 have h₁:(1:ℚ)≤bbh F:=by exact_mod_cast hx
 linarith only[h₀,h₁,mul_le_mul_of_nonneg_right ha hs,B.aay.1]
end hXb
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.hXb
open baw baw.baA baw.avW abk.Geometry Finset
open scoped Classical
variable{F:R}{P:Ideal R}{d:ℕ}{Q:aeH}
def a6J(P:Ideal R):= ∃F d,baC P F d∧aSA F
def h4n(P:Ideal R):= ∃F d,baC P F d∧deep F
theorem a9j:hXb hHf.m:=by
 constructor
 · exact_mod_cast (by decide:235000≤hHf.m)
 · exact_mod_cast (by decide:hHf.m≤343392)
theorem h4o(F:R):hHf.lens.h4x F=rate hHf.m F:=by
 change hHf.rate F=_
 have he:(adu hHf.o baw.avW.baD.aEO 0:ℚ)+1 =
   (hHf.m:ℚ):=by exact_mod_cast hHf.lim
 rw[Projection.rate,fy9,he,rate,unit,mul_div_assoc]
 rfl
theorem h4C(h:h4n P):a6J P:=by
 obtain⟨F,d,p,hy,hh⟩:=h
 exact⟨F,d,p,hy,by omega⟩
theorem h4r(h:h4n P)(hn:F≠0)(hm:F∈P)(hz:MvPolynomial.degreeOf 2 F=0):
  1026/1000*hXd≤hHf.lens.h4x F:=by
 obtain⟨A,d,p,hf⟩:=h
 refine le_trans ?_ (hHf.lens.dvd ((p.test F hz).mp hm) hn)
 rw[h4o]
 exact a9j.avN p hf
theorem h4D(h:h4n P)(hy:Q.Y=hXd):
  hHf.lens.h4A Q P:=by
 obtain⟨F,d,p,hf⟩:=h
 refine⟨F,d,p,?_⟩
 rw[h4o,hy]
 exact le_trans (by norm_num[hXd]) (a9j.avN p hf)
theorem h4E(h:a6J P)(hy:Q.Y=weak hHf.m):
  hHf.lens.h4A Q P:=by
 obtain⟨F,d,p,hf⟩:=h
 refine⟨F,d,p,?_⟩
 rw[h4o,hy]
 exact a9j.regular p hf
theorem h4B(p:baC P F d)(hy:1≤bbi F)(hx:5≤bbh F)
  (hb:1≤bbg F)(hq:Q.Y=weak hHf.m):
  hHf.lens.h4A Q P:=by
 refine⟨F,d,p,?_⟩
 rw[h4o,hq]
 exact a9j.low p hy hx hb
end ahk.Geo.hXb
end
end
section
noncomputable section
namespace ahk.Geo.Flow.m8X
open MvPolynomial Module
private abbrev Ex:=Fin 5 →₀ ℕ
abbrev Poly(k:Type*) [Field k]:=MvPolynomial (Fin 5) k
variable{k:Type*} [Field k]
private def ix(d v a b:ℕ):Set Ex:=
 {i | i 0≤d∧i 1≤v∧i 2=0∧i 3≤a∧i 4≤b}
private def perm(d v a b:ℕ):
  ix d v a b ≃ Fin (d+1)×Fin (v+1)×Fin (a+1)×Fin (b+1) where
 toFun i:=(⟨i.val 0,Nat.lt_succ_of_le i.property.1⟩,
  ⟨i.val 1,Nat.lt_succ_of_le i.property.2.1⟩,
  ⟨i.val 3,Nat.lt_succ_of_le i.property.2.2.2.1⟩,
  ⟨i.val 4,Nat.lt_succ_of_le i.property.2.2.2.2⟩)
 invFun j:=⟨Finsupp.equivFunOnFinite.symm ![j.1.val,j.2.1.val,0,j.2.2.1.val,j.2.2.2.val],by
  simp[ix];exact⟨Nat.le_of_lt_succ j.1.isLt,Nat.le_of_lt_succ j.2.1.isLt,
   Nat.le_of_lt_succ j.2.2.1.isLt,Nat.le_of_lt_succ j.2.2.2.isLt⟩⟩
 left_inv j:=by
  apply Subtype.ext
  ext i
  fin_cases i<;>simp[j.property.2.2.1]
 right_inv j:=by ext<;>simp
private instance ixFintype (d v a b:ℕ):Fintype (ix d v a b):=
 Fintype.ofEquiv _ (perm d v a b).symm
private def box(k:Type*)[Field k](d v a b:ℕ):Submodule k (Poly k):=
 restrictSupport k (ix d v a b)
private instance finiteBox (d v a b:ℕ):Module.Finite k (box k d v a b):=
 Module.Finite.of_basis (basisRestrictSupport k (ix d v a b))
private theorem dimension(d v a b:ℕ):
  finrank k (box k d v a b)=(d+1)*((v+1)*((a+1)*(b+1))):=by
 rw[box,Module.finrank_eq_card_basis (basisRestrictSupport k (ix d v a b)),
  Fintype.card_congr (perm d v a b)]
 simp
private theorem m81{d v a b:ℕ}{F:Poly k}:
  F∈box k d v a b↔degreeOf 0 F≤d∧degreeOf 1 F≤v∧degreeOf 2 F≤0 ∧
   degreeOf 3 F≤a∧degreeOf 4 F≤b:=by
 simp only[box,mem_restrictSupport_iff,degreeOf_le_iff]
 constructor
 · exact fun h=>⟨fun _ hm=>(h hm).1,fun _ hm=>(h hm).2.1,
    fun _ hm=>(h hm).2.2.1.le,fun _ hm=>(h hm).2.2.2.1,fun _ hm=>(h hm).2.2.2.2⟩
 · exact fun h _ hm=>⟨h.1 _ hm,h.2.1 _ hm,Nat.eq_zero_of_le_zero (h.2.2.1 _ hm),
    h.2.2.2.1 _ hm,h.2.2.2.2 _ hm⟩
private theorem mEx{d v a b m u c e:ℕ}{F G:Poly k}
  (hf:F∈box k d v a b)(hg:G∈box k m u c e):
  F*G∈box k (d+m) (v+u) (a+c) (b+e):=by
 obtain⟨d₀,d₁,d₂,d₃,d₄⟩:=m81.mp hf
 obtain⟨e₀,e₁,e₂,e₃,e₄⟩:=m81.mp hg
 exact m81.mpr ⟨(degreeOf_mul_le 0 F G).trans (Nat.add_le_add d₀ e₀),
  (degreeOf_mul_le 1 F G).trans (Nat.add_le_add d₁ e₁),
  (degreeOf_mul_le 2 F G).trans (Nat.add_le_add d₂ e₂),
  (degreeOf_mul_le 3 F G).trans (Nat.add_le_add d₃ e₃),
  (degreeOf_mul_le 4 F G).trans (Nat.add_le_add d₄ e₄)⟩
private theorem dec{i j:Fin 5}{F:Poly k}{m:Ex}(h:m∈(pderiv i F).support):
  m j+Finsupp.single i (1:ℕ) j≤degreeOf j F:=by
 rw[←Finsupp.add_apply]
 apply degreeOf_le_iff.mp (le_refl (degreeOf j F)) (m+Finsupp.single i 1)
 apply MvPolynomial.mem_support_iff.mpr
 have he:=MvPolynomial.mem_support_iff.mp h
 rw[coeff_pderiv] at he
 exact left_ne_zero_of_mul he
private theorem m8Y(i j:Fin 5)(F:Poly k):
  degreeOf j (pderiv i F)≤degreeOf j F:=
 degreeOf_le_iff.mpr fun _ h=>(Nat.le_add_right _ _).trans (dec h)
private theorem m8Z{F:Poly k}(hy:degreeOf 1 F=1):
  degreeOf 1 (pderiv 1 F)=0:=by
 apply Nat.eq_zero_of_le_zero
 apply degreeOf_le_iff.mpr
 intro m h
 have hd:=dec (j:=1) h
 rw[Finsupp.single_eq_same,hy] at hd
 omega
private theorem m80{F:Poly k}(hy:degreeOf 1 F=1):pderiv 1 F≠0:=by
 intro he
 have hb:degreeOf 1 F≤0:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  have hu:=degreeOf_le_iff.mp hy.le _ hm
  by_contra! h
  have hi:m 1=1:=by omega
  let q:=m-Finsupp.single 1 1
  have hq:q+Finsupp.single 1 1=m:=by
   ext i
   by_cases ho:i=1
   · subst i;simp[q,hi]
   simp[q,ho]
  have hz:=congrArg (fun g:Poly k=>g.coeff q) he
  rw[coeff_pderiv,hq,show q 1=0 by simp[q,hi]] at hz
  exact MvPolynomial.mem_support_iff.mp hm (by simpa using hz)
 omega
private theorem m83{d:ℕ}(hd:d≤5)(hp:0<d)(a b:ℕ):
  finrank k (box k (d+(d-1)) (1+98) (a+1+(99*a+98)) (b+1+(99*b+98))) <
  finrank k ((box k (d-1) 98 (99*a+98) (99*b+98)) ×
    (box k (d-1) 98 (99*a+98) (99*b+98)) ×
    (box k 0 (1+98) (a+1+(99*a+98)) (b+1+(99*b+98)))):=by
 rw[Module.finrank_prod,Module.finrank_prod,dimension,dimension,dimension]
 rw[show d+(d-1)+1=2*d by omega,show d-1+1=d by omega]
 have hdim:0<(1000000-59402*(d:ℤ))*((a:ℤ)+1)*((b:ℤ)+1):=
  mul_pos (mul_pos (by omega) (by omega)) (by omega)
 zify
 linarith only[hdim]
private theorem ab6{F:Poly k}(hF:Prime F)
  (hf:degreeOf 2 F=0)(hy:degreeOf 1 F=1)
  {d a b:ℕ}(hd:degreeOf 0 F=d)(hp:0<d)(hu:d≤5)
  (ha:degreeOf 3 F≤a+1)(hb:degreeOf 4 F≤b+1):
  ∃(R A B:Poly k),R≠0∧degreeOf 0 R=0∧degreeOf 3 R≤a+1+(99*a+98) ∧
    R=F*A+pderiv 1 F*B:=by
 let U:=box k (d-1) 98 (99*a+98) (99*b+98)
 let V:=box k 0 (1+98) (a+1+(99*a+98)) (b+1+(99*b+98))
 let W:=box k (d+(d-1)) (1+98) (a+1+(99*a+98)) (b+1+(99*b+98))
 have hm:F∈box k d 1 (a+1) (b+1):=m81.mpr ⟨hd.le,hy.le,hf.le,ha,hb⟩
 have hdv:pderiv 1 F∈box k d 1 (a+1) (b+1):=
  m81.mpr ⟨(m8Y _ _ _).trans hd.le,(m8Y _ _ _).trans hy.le,
    (m8Y _ _ _).trans hf.le,(m8Y _ _ _).trans ha,(m8Y _ _ _).trans hb⟩
 have hincl:V≤W:=by
  intro R hR
  have h:=m81.mp hR
  exact m81.mpr ⟨h.1.trans (Nat.zero_le _),h.2⟩
 let l:(U×U×V) →ₗ[k] Poly k:=
  { toFun:=fun v=>F*v.1.val+pderiv 1 F*v.2.1.val-v.2.2.val
    map_add':=by intro a b;simp only[Prod.fst_add,Prod.snd_add,
      Submodule.coe_add,mul_add];abel
    map_smul':=by intro c a;simp[mul_smul_comm,smul_add,smul_sub] }
 let t:(U×U×V) →ₗ[k] W:=l.codRestrict W
  (fun v=>W.sub_mem (W.add_mem (mEx hm v.1.property) (mEx hdv v.2.1.property))
   (hincl v.2.2.property))
 have hk:t.ker≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (m83 hu hp a b)
 rw[Ne,LinearMap.ker_eq_bot'] at hk
 push Not at hk
 obtain⟨⟨A,B,R⟩,ht,hn⟩:=hk
 have e:R.val=F*A.val+pderiv 1 F*B.val:=by
  have:=congrArg Subtype.val ht
  exact(sub_eq_zero.mp this).symm
 obtain⟨h₀,_,_,h₃,_⟩:=m81.mp R.property
 refine⟨R.val,A.val,B.val,?_,Nat.eq_zero_of_le_zero h₀,h₃,e⟩
 intro hr
 have hq:F*A.val+pderiv 1 F*B.val=0:=e.symm.trans hr
 have hv:F∣pderiv 1 F*B.val:=by
  have hh:pderiv 1 F*B.val= -(F*A.val):=by linear_combination hq
  rw[hh];exact dvd_neg.mpr (dvd_mul_right _ _)
 have hb₀:B.val=0:=by
  rcases hF.dvd_or_dvd hv with ⟨J,hJ⟩|⟨J,hJ⟩
  · have hj:=m80 hy
    rw[hJ] at hj
    have hz:=m8Z hy
    rw[hJ,degreeOf_mul_eq hF.ne_zero (right_ne_zero_of_mul hj)] at hz
    omega
  · by_contra hne
    have hh:=(m81.mp B.property).1
    rw[hJ] at hne
    rw[hJ,degreeOf_mul_eq hF.ne_zero (right_ne_zero_of_mul hne)] at hh
    omega
 rw[hb₀,mul_zero,add_zero] at hq
 have ha₀:=(mul_eq_zero.mp hq).resolve_left hF.ne_zero
 exact hn (Prod.ext (Subtype.ext ha₀) (Prod.ext (Subtype.ext hb₀) (Subtype.ext hr)))
def width(F:Poly k):=F.support.sup fun m=>m 0+m 1+m 2
def shift(k:Type*)[Field k](n:ℕ):Poly k →ₐ[k] Poly k:=
 aeval (fun i=>if i=(4:Fin 5) then MvPolynomial.X 3^n else MvPolynomial.X i)
private theorem aoA(i:Fin 5)(n:ℕ):
  shift k n (MvPolynomial.X i)=if i=4 then MvPolynomial.X 3^n else MvPolynomial.X i:=
 aeval_X _ _
private theorem aoz(c:k)(n:ℕ):shift k n (C c)=C c:=aeval_C _ _
private def move(n:ℕ)(m:Ex):Ex:=
 Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3+n*m 4,0]
private theorem five(m:Ex)(c:k):
  monomial m c=C c*(MvPolynomial.X 0^(m 0)*MvPolynomial.X 1^(m 1)*MvPolynomial.X 2^(m 2)*(MvPolynomial.X 3^(m 3)*MvPolynomial.X 4^(m 4))):=by
 simp only[MvPolynomial.X_pow_eq_monomial,monomial_mul_monomial,one_mul,C_mul_monomial,mul_one]
 apply congrArg (fun m=>monomial m c)
 ext i
 fin_cases i<;>simp
private theorem m88(m:Ex)(c:k)(n:ℕ):
  shift k n (monomial m c)=monomial (move n m) c:=by
 rw[five m,five (move n m)]
 simp only[map_mul,map_pow,aoz,aoA]
 simp[move,pow_add,pow_mul]
private theorem m82{n:ℕ}{m l:Ex}(hm:m 3<n)(hl:l 3<n)
  (h:move n m=move n l):m=l:=by
 have eq:m 3+n*m 4=l 3+n*l 4:=DFunLike.congr_fun h 3
 have h₄:m 4=l 4:=by
  rcases lt_trichotomy (m 4) (l 4) with hlt|e|hlt
  · have:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
    rw[Nat.mul_succ] at this
    omega
  · exact e
  · have:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
    rw[Nat.mul_succ] at this
    omega
 rw[h₄] at eq
 ext i
 fin_cases i
 · exact DFunLike.congr_fun h 0
 · exact DFunLike.congr_fun h 1
 · exact DFunLike.congr_fun h 2
 · exact Nat.add_right_cancel eq
 · exact h₄
private theorem m87(n:ℕ)(F:Poly k):
  shift k n F= ∑m∈F.support,monomial (move n m) (F.coeff m):=by
 simpa only[map_sum,m88] using congrArg (shift k n) F.as_sum
private theorem lAJ{n:ℕ}{F:Poly k}(ha:degreeOf 3 F<n):
  (shift k n F).support=F.support.image (move n):=by
 have low {m:Ex} (hm:m∈F.support):m 3<n:=
  lt_of_le_of_lt (degreeOf_le_iff.mp (le_refl (degreeOf 3 F)) m hm) ha
 apply Finset.Subset.antisymm
 · intro l hl
   by_contra h
   apply MvPolynomial.mem_support_iff.mp hl
   rw[m87,coeff_sum]
   apply Finset.sum_eq_zero
   intro m hm
   exact(coeff_monomial ..).trans (if_neg fun h'=>h (Finset.mem_image.mpr ⟨m,hm,h'⟩))
 · intro l hl
   obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hl
   apply MvPolynomial.mem_support_iff.mpr
   rw[m87,coeff_sum,Finset.sum_eq_single_of_mem m hm]
   · rw[coeff_monomial,if_pos rfl]
     exact MvPolynomial.mem_support_iff.mp hm
   · intro l hl hn
     rw[coeff_monomial,if_neg (fun h=>hn (m82 (low hl) (low hm) h))]
private theorem j4J{n:ℕ}{F:Poly k}(ha:degreeOf 3 F<n)(hf:F≠0):
  shift k n F≠0:=by
 rw[←MvPolynomial.support_nonempty,lAJ ha]
 exact(MvPolynomial.support_nonempty.mpr hf).image _
private theorem m89{n:ℕ}{F:Poly k}(ha:degreeOf 3 F<n):
  width (shift k n F)=width F:=by
 rw[width,lAJ ha,Finset.sup_image]
 rfl
private theorem m84{n:ℕ}{F:Poly k}(ha:degreeOf 3 F<n)
  {i:Fin 5}(hi:i<3):degreeOf i (shift k n F)=degreeOf i F:=by
 rw[degreeOf_eq_sup,lAJ ha,Finset.sup_image,degreeOf_eq_sup]
 fin_cases i<;>first | rfl | contradiction
private theorem m85(n:ℕ)(F:Poly k):
  pderiv 1 (shift k n F)=shift k n (pderiv 1 F):=by
 induction F using MvPolynomial.induction_on with
 | C a=>rw[aoz,pderiv_C,map_zero]
 | add f g ha hb=>rw[map_add,map_add,ha,hb,map_add,map_add]
 | mul_X f i h=>
  rw[map_mul,pderiv_mul,pderiv_mul,h,map_add,map_mul,map_mul]
  congr 2
  fin_cases i<;>simp[aoA,pderiv_X,pderiv_pow,Pi.single_apply]
private theorem degree_dvd{F G:Poly k}(i:Fin 5)
  (h:F∣G)(hn:G≠0):degreeOf i F≤degreeOf i G:=by
 obtain⟨Q,rfl⟩:=h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
 omega
private theorem thin{F H:Poly k}{n:ℕ}(hF:Prime F)
  (hf:degreeOf 2 F=0)(hy:degreeOf 1 F=1)
  (hd:0<degreeOf 0 F)(hu:degreeOf 0 F≤5)
  (ha:100*(degreeOf 3 F+1)≤n)
  (hh:H∣shift k n F)(hz:degreeOf 1 H=0):
  degreeOf 0 H=0:=by
 obtain⟨R,A,B,hr,h₀,h₃,he⟩:=ab6 hF hf hy rfl hd hu
  (Nat.le_succ _) (Nat.le_succ _)
 have hrn:degreeOf 3 R<n:=by omega
 have hv:H∣shift k n (pderiv 1 F):=by
  rw[←m85]
  obtain⟨G,hg⟩:=hh
  have hv:pderiv 1 H=0:=
   pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hz)
  rw[hg,pderiv_mul,hv,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have hdv:H∣shift k n R:=by
  rw[he,map_add,map_mul,map_mul]
  exact dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hv _)
 have hU:=degree_dvd 0 hdv (j4J hrn hr)
 rw[m84 hrn (by decide:(0:Fin 5)<3),h₀] at hU
 exact Nat.eq_zero_of_le_zero hU
private theorem m9c(F:Poly k):
  width F≤degreeOf 0 F+degreeOf 1 F+degreeOf 2 F:=by
 apply Finset.sup_le
 intro m hm
 exact Nat.add_le_add (Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
  (degreeOf_le_iff.mp le_rfl _ hm)) (degreeOf_le_iff.mp le_rfl _ hm)
private theorem m9b(F:Poly k):degreeOf 0 F≤width F:=by
 apply degreeOf_le_iff.mpr
 intro m hm
 exact le_trans (show m 0≤ m 0+m 1+m 2 by omega)
  (Finset.le_sup (f:=fun m=>m 0+m 1+m 2) hm)
private theorem m9d(F G:Poly k):width (F*G)≤width F+width G:=by
 apply Finset.sup_le
 intro m hm
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
 have a:u 0+u 1+u 2≤width F:=Finset.le_sup (f:=fun m=>m 0+m 1+m 2) hu
 have b:v 0+v 1+v 2≤width G:=Finset.le_sup (f:=fun m=>m 0+m 1+m 2) hv
 simp only[Finsupp.add_apply]
 omega
/-- Once the branch has positive plane width, a height bound rules out
    all losses of plane width in a first-degree vertical projection. -/
theorem alf{F H:Poly k}{n:ℕ}(hF:Prime F)
  (hf:degreeOf 2 F=0)(hy:degreeOf 1 F=1)
  (hx:2≤width F)(hu:width F≤5)
  (ha:100*(degreeOf 3 F+1)≤n)
  (hh:H∣shift k n F)(hp:0<width H):
  width F≤width H∧degreeOf 1 H=1:=by
 have hn:degreeOf 3 F<n:=by omega
 have hd:0<degreeOf 0 F:=by have:=m9c F;omega
 have ht {H:Poly k}:=thin (H:=H) hF hf hy hd ((m9b _).trans hu) ha
 have hnz:=j4J hn hF.ne_zero
 have h1:=m84 hn (by decide:(1:Fin 5)<3)
 have h2:=m84 hn (by decide:(2:Fin 5)<3)
 have hs:=m89 hn
 have hb:0<degreeOf 1 H:=by
  by_contra! h
  have hz:=ht hh (Nat.eq_zero_of_le_zero h)
  have:=degree_dvd 2 hh hnz
  have:=m9c H
  omega
 obtain⟨L,hl⟩:=hh
 rw[hl] at hnz
 rw[hl,degreeOf_mul_eq (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz)] at h1 h2
 have h₀:=ht (H:=L) (by rw[hl];exact dvd_mul_left _ _) (by omega)
 have hm:=m9d H L
 have hz:=m9c L
 rw[hl] at hs
 exact⟨by omega,by omega⟩
theorem small{j z:ℚ}{d a:ℕ}
  (hd:0<d)(hj:j≤300000)(hz:1/2≤z)
  (hi:z*((d:ℚ)*a)≤j):100*(a+1)≤2130706433:=by
 have h₁:(1:ℚ)≤d:=by exact_mod_cast hd
 have h₂:(a:ℚ)≤(d:ℚ)*a:=le_mul_of_one_le_left (Nat.cast_nonneg _) h₁
 have h₃:(1/2:ℚ)*a≤z*((d:ℚ)*a):=
  mul_le_mul hz h₂ (Nat.cast_nonneg _) (by linarith)
 have h:(a:ℚ)≤600000:=by linarith only[h₃,hi,hj]
 have h₄:a≤600000:=by exact_mod_cast h
 omega
end ahk.Geo.Flow.m8X
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open baw baw.baA abk.Geometry
open ahk.Dual (θ)
variable{Z₀ C:Ideal R}{F H Q:R}{d:ℕ}{m n:ℚ}
private theorem m86(t:ℕ):m8X.shift Ω t=put Ω t:=rfl
/-- No loss of width on any nonconstant graph component. -/
theorem Branch.m7T(b:Branch C H)
  (hg:(MvPolynomial.X 3:R)^bb9-MvPolynomial.X 4∈C)
  (q:baC Z₀ F d)(hl:Z₀≤C)
  (hp:C.IsPrime)(hs:gdy C 3)
  (ha:100*(bbf F+1)≤bb9)
  (hx:2≤bbh F)(hu:bbh F≤5)(hy:bbi F=1):
  bbh H=bbh F∧bbi H=1:=by
 have hw:0<bbh H:=by
  by_cases h:bbi H=0
  · rw[b.dOj h]
    exact b.m9a hp hs h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero h) b.xy
 have h₁:H∣put Ω bb9 F:=b.specializes hg (hl q.mem) q.free
 rw[←m86] at h₁
 have h₂:bbh F≤bbh H∧bbi H=1:=
  m8X.alf (F:=F) (H:=H) (n:=bb9) q.prime q.free hy hx hu ha h₁ hw
 exact⟨le_antisymm (b.gxn hg q hl (by omega)).1 h₂.1,h₂.2⟩
/-- The original graph assumptions already pay the specialization height. -/
theorem gc5.m7T(b:gc5 C H Q m n)(q:baC Z₀ F d)
  (hl:Z₀≤C)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hv:dim (ggH Z₀)=3)(hj:ggq Z₀≤300000)
  (hx:2≤bbh F)(hu:bbh F≤5)(hy:bbi F=1):
  bbh H=bbh F∧bbi H=1:=by
 have ha:100*(bbf F+1)≤bb9:=
  m8X.small (z:=2*θ-θ^2) q.pos hj (by norm_num[θ]) (q.h5y hp hd hv)
 exact b.branch.m7T b.graph q hl b.prime b.seed ha hx hu hy
end ahk.Geo.Flow
end
end
section
namespace ahk.Geo.Flow.m7j
/-- We take a lower endpoint of θ to accommodate all the proposed larger values. -/
def dNn(m n:ℚ):=61/10*(28896/88024*m+(1-28896/88024)*n)
private theorem carry{q e t d a f s u r z:ℚ}
  (hq:0≤q)(he:0≤e)(hw:2*t≤q)
  (hm:t*u≤2*(q+e)*r)(hd:0≤d)(hf:0≤f)
  (hu:0<u)(hs:d*s≤z*(196/1000))
  (hp:0<d*(2*a+f)-2*z →
   (d*(2*a+f)-2*z)*u≤(u-4*r)*d*f)
  (hb:0<d*(2*a+f)-2*z →
   2*(d*(2*a+f)-2*z)*r≤(u-4*r)*(z*(196/1000)-s*d)):
  d*(a*q+f*t+s*e)≤z*(q+196/1000*e):=by
 by_cases h:0<d*(2*a+f)-2*z
 · have hx:0<u-4*r:=by
    by_contra! h'
    linarith only[mul_pos h hu,hp h,
     mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h' hd) hf]
   apply le_of_mul_le_mul_left _ hx
   linarith only[mul_le_mul_of_nonneg_left hm h.le,
    mul_nonneg (sub_nonneg.mpr (hp h)) (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_right (hb h) he]
 linarith only[mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hq,
  mul_le_mul_of_nonneg_right hs he,mul_le_mul_of_nonneg_left hw (mul_nonneg hd hf)]
theorem m8L{m n q b t:ℚ}(hm:n≤ m)(hn:0<n)
  (hq:0≤q)(he:0≤b-q/2)(hw:2*t≤q)
  (htm:t*(2*m+n*2)≤(2*b+q)*(n*2)):
  (2*m+0*n)*((1+(0)/2)*q+(1-(0)*2)*t+(0)*(b-q/2)) ≤
   ((109/100)*dNn m n)*(q+196/1000*(b-q/2)):=by
 apply carry (r:=n*2) (u:=2*m+n*2) hq he hw
  (by linarith only[htm]) (by linarith only[hm,hn]) (by norm_num)
  (by linarith only[hm,hn])
 · unfold dNn
   linarith only[hm,hn]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(-7140947/4020376)*n),sq_nonneg n]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(10115196445/2353586424)*n),sq_nonneg n]
theorem m8M{m n q b t:ℚ}(hm:n≤ m)(hn:0<n)
  (hq:0≤q)(he:0≤b-q/2)(hw:2*t≤q)
  (htm:t*(2*m+n*3)≤(2*b+q)*(n*3)):
  (2*m+1*n)*((1+(1/8)/2)*q+(1-(1/8)*3)*t+(1/8)*(b-q/2)) ≤
   ((1101/1000)*dNn m n)*(q+196/1000*(b-q/2)):=by
 apply carry (r:=n*3) (u:=2*m+n*3) hq he hw
  (by linarith only[htm]) (by linarith only[hm,hn]) (by norm_num)
  (by linarith only[hm,hn])
 · unfold dNn
   linarith only[hm,hn]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(19974751/17543564)*n),sq_nonneg n]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(91655101207/10019632136)*n),sq_nonneg n]
theorem m8N{m n q b t:ℚ}(hm:n≤ m)(hn:0<n)
  (hq:0≤q)(he:0≤b-q/2)(hw:2*t≤q)
  (htm:t*(2*m+n*4)≤(2*b+q)*(n*4)):
  (2*m+2*n)*((1+(9/50)/2)*q+(1-(9/50)*4)*t+(9/50)*(b-q/2)) ≤
   ((1101/1000)*dNn m n)*(q+196/1000*(b-q/2)):=by
 apply carry (r:=n*4) (u:=2*m+n*4) hq he hw
  (by linarith only[htm]) (by linarith only[hm,hn]) (by norm_num)
  (by linarith only[hm,hn])
 · unfold dNn
   linarith only[hm,hn]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(-15494615/5440264)*n),sq_nonneg n]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(17886740603/1322660712)*n),sq_nonneg n]
theorem m8O{m n q b t:ℚ}(hm:n≤ m)(hn:0<n)
  (hq:0≤q)(he:0≤b-q/2)(hw:2*t≤q)
  (htm:t*(2*m+n*5)≤(2*b+q)*(n*5)):
  (2*m+3*n)*((1+(9/50)/2)*q+(1-(9/50)*5)*t+(9/50)*(b-q/2)) ≤
   ((109/100)*dNn m n)*(q+196/1000*(b-q/2)):=by
 apply carry (r:=n*5) (u:=2*m+n*5) hq he hw
  (by linarith only[htm]) (by linarith only[hm,hn]) (by norm_num)
  (by linarith only[hm,hn])
 · unfold dNn
   linarith only[hm,hn]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(15/2)*n),mul_nonneg (sub_nonneg.mpr (show(15/2)*n≤ m from by linarith only[ht,hn])) hn.le,sq_nonneg n]
 · intro ht
   unfold dNn at ht ⊢
   linarith only[sq_nonneg (m-(3152963899/373046424)*n),sq_nonneg n]
theorem m8P{m n q b t d x:ℚ}
  (hm:n≤ m)(hn:0<n)(hm₀:75≤ m)
  (hd:250≤d)(hs:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (hx:x≤2)(htm:t*(2*m+n*x)≤(2*b+q)*(n*x)):
  (2*m-1)*(q+t)+(1/8)*(b+x*q)≤1101/1000*d*(q+196/1000*(b-q/2)):=by
 have h₂:=m8L hm hn hq he hw
  (by linarith only[htm,mul_nonneg (show 0≤2*b+q-t by linarith only[hq,he,hw]) (mul_nonneg hn.le (sub_nonneg.mpr hx))])
 have hn₁:0≤q+196/1000*(b-q/2):=by linarith only[hq,he]
 linarith only[h₂,ht,hq,he,mul_le_mul_of_nonneg_right hx hq,
  mul_le_mul_of_nonneg_right hs hn₁,mul_le_mul_of_nonneg_right hd hn₁]
theorem m8Q{m n q b t d:ℚ}{M N:ℕ}
  (hm:n≤ m)(hn:0<n)(hm₀:75≤ m)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:250≤d)(hs:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*3)≤(2*b+q)*(n*3)):
  ∃L W:ℕ,1≤W∧W≤L∧3+W≤L+2 ∧
   2*m+max 0 ((3:ℚ)-2)*n≤L+(W:ℚ)*((3:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤16200*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+3*q)≤1101/1000*d*(q+196/1000*(b-q/2)):=by
 let D:=M+1*N
 let W:= ⌊(1/8:ℚ)*D⌋₊
 let L:=D-1-2*W
 have hD:(D:ℚ)=2*m+1*n:=by unfold D;push_cast;rw[hM,hN]
 have hD₁:(150:ℚ)≤D:=by linarith only[hm₀,hn,hD]
 have hD₂:(D:ℚ)≤d:=by unfold dNn at hs;linarith only[hm,hn,hs,hD]
 have hw₁:(W:ℚ)≤(1/8:ℚ)*D:=Nat.floor_le (by positivity)
 have hw₂:(1/8:ℚ)*D<W+1:=Nat.lt_floor_add_one _
 have hw₃:1≤W:=by
  exact_mod_cast (show(1:ℚ)≤W by linarith only[hD₁,hw₂])
 have hL:L+1+2*W=D:=by
  have he:2*W+1≤D:=by
   exact_mod_cast (show 2*(W:ℚ)+1≤D by linarith only[hw₁,hD₁])
  unfold L
  omega
 have hLc:(L:ℚ)+1+2*W=D:=by exact_mod_cast hL
 have hx:3+W≤L+2:=by
  exact_mod_cast (show 3+(W:ℚ)≤L+2 by linarith only[hw₁,hD₁,hLc])
 refine⟨L,W,hw₃,by omega,hx,?_,?_,?_⟩
 · norm_num
   linarith only[hLc,hD]
 · linarith only[hD₂,hLc,hw₁]
 have hb:=m8M hm hn hq he hw htm
 rw[←hD] at hb
 let f:=(1/8:ℚ)*D-W
 have hf:0≤f:=sub_nonneg.mpr hw₁
 have hf':f≤1:=by unfold f;linarith only[hw₂]
 have hr:f*(3*t-b)≤1/2*q+t:=by
  have h:=mul_le_mul_of_nonneg_left
   (show 2*t-b≤1/2*q by linarith only[hw,he]) hf
  linarith only[h,mul_le_mul_of_nonneg_right hf' ht,mul_le_mul_of_nonneg_right hf' hq]
 unfold f at hr
 have hn₁:0≤q+196/1000*(b-q/2):=by linarith only[hq,he]
 have hd₁:=mul_le_mul_of_nonneg_right hs hn₁
 have hd₂:=mul_le_mul_of_nonneg_right hd hn₁
 linarith only[hD₂,hLc,hb,hr,hd₁,hd₂,he,hq,congrArg (· *(q+t)) hLc]
theorem m8R{m n q b t d:ℚ}{M N:ℕ}
  (hm:n≤ m)(hn:0<n)(hm₀:75≤ m)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:250≤d)(hs:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*4)≤(2*b+q)*(n*4)):
  ∃L W:ℕ,1≤W∧W≤L∧4+W≤L+2 ∧
   2*m+max 0 ((4:ℚ)-2)*n≤L+(W:ℚ)*((4:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤16200*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+4*q)≤1101/1000*d*(q+196/1000*(b-q/2)):=by
 let D:=M+2*N
 let W:= ⌊(9/50:ℚ)*D⌋₊
 let L:=D-1-3*W
 have hD:(D:ℚ)=2*m+2*n:=by unfold D;push_cast;rw[hM,hN]
 have hD₁:(150:ℚ)≤D:=by linarith only[hm₀,hn,hD]
 have hD₂:(D:ℚ)≤d:=by unfold dNn at hs;linarith only[hm,hn,hs,hD]
 have hw₁:(W:ℚ)≤(9/50:ℚ)*D:=Nat.floor_le (by positivity)
 have hw₂:(9/50:ℚ)*D<W+1:=Nat.lt_floor_add_one _
 have hw₃:1≤W:=by
  exact_mod_cast (show(1:ℚ)≤W by linarith only[hD₁,hw₂])
 have hL:L+1+3*W=D:=by
  have he:3*W+1≤D:=by
   exact_mod_cast (show 3*(W:ℚ)+1≤D by linarith only[hw₁,hD₁])
  unfold L
  omega
 have hLc:(L:ℚ)+1+3*W=D:=by exact_mod_cast hL
 have hx:4+W≤L+2:=by
  exact_mod_cast (show 4+(W:ℚ)≤L+2 by linarith only[hw₁,hD₁,hLc])
 refine⟨L,W,hw₃,by omega,hx,?_,?_,?_⟩
 · norm_num
   linarith only[hLc,hD]
 · linarith only[hD₂,hLc,hw₁]
 have hb:=m8N hm hn hq he hw htm
 rw[←hD] at hb
 let f:=(9/50:ℚ)*D-W
 have hf:0≤f:=sub_nonneg.mpr hw₁
 have hf':f≤1:=by unfold f;linarith only[hw₂]
 have hr:f*(4*t-b)≤2/2*q+t:=by
  have h:=mul_le_mul_of_nonneg_left
   (show 3*t-b≤2/2*q by linarith only[hw,he]) hf
  linarith only[h,mul_le_mul_of_nonneg_right hf' ht,mul_le_mul_of_nonneg_right hf' hq]
 unfold f at hr
 have hn₁:0≤q+196/1000*(b-q/2):=by linarith only[hq,he]
 have hd₁:=mul_le_mul_of_nonneg_right hs hn₁
 have hd₂:=mul_le_mul_of_nonneg_right hd hn₁
 linarith only[hD₂,hLc,hb,hr,hd₁,hd₂,he,hq,congrArg (· *(q+t)) hLc]
theorem m8S{m n q b t d:ℚ}{M N:ℕ}
  (hm:n≤ m)(hn:0<n)(hm₀:75≤ m)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hd:250≤d)(hs:dNn m n≤d)
  (hq:0≤q)(he:0≤b-q/2)(ht:0≤t)(hw:2*t≤q)
  (htm:t*(2*m+n*5)≤(2*b+q)*(n*5)):
  ∃L W:ℕ,1≤W∧W≤L∧5+W≤L+2 ∧
   2*m+max 0 ((5:ℚ)-2)*n≤L+(W:ℚ)*((5:ℚ)-1)+1 ∧
   11699*(L:ℚ)+59370*W≤14000*d ∧
   ((L:ℚ)-W)*(q+t)+W*(b+5*q)≤1092/1000*d*(q+196/1000*(b-q/2)):=by
 let D:=M+3*N
 let W:= ⌊(9/50:ℚ)*D⌋₊
 let L:=D-1-4*W
 have hD:(D:ℚ)=2*m+3*n:=by unfold D;push_cast;rw[hM,hN]
 have hD₁:(150:ℚ)≤D:=by linarith only[hm₀,hn,hD]
 have hD₂:(D:ℚ)≤d:=by unfold dNn at hs;linarith only[hm,hn,hs,hD]
 have hw₁:(W:ℚ)≤(9/50:ℚ)*D:=Nat.floor_le (by positivity)
 have hw₂:(9/50:ℚ)*D<W+1:=Nat.lt_floor_add_one _
 have hw₃:1≤W:=by
  exact_mod_cast (show(1:ℚ)≤W by linarith only[hD₁,hw₂])
 have hL:L+1+4*W=D:=by
  have he:4*W+1≤D:=by
   exact_mod_cast (show 4*(W:ℚ)+1≤D by linarith only[hw₁,hD₁])
  unfold L
  omega
 have hLc:(L:ℚ)+1+4*W=D:=by exact_mod_cast hL
 have hx:5+W≤L+2:=by
  exact_mod_cast (show 5+(W:ℚ)≤L+2 by linarith only[hw₁,hD₁,hLc])
 refine⟨L,W,hw₃,by omega,hx,?_,?_,?_⟩
 · norm_num
   linarith only[hLc,hD]
 · linarith only[hD₂,hLc,hw₁]
 have hb:=m8O hm hn hq he hw htm
 rw[←hD] at hb
 let f:=(9/50:ℚ)*D-W
 have hf:0≤f:=sub_nonneg.mpr hw₁
 have hf':f≤1:=by unfold f;linarith only[hw₂]
 have hr:f*(5*t-b)≤3/2*q+t:=by
  have h:=mul_le_mul_of_nonneg_left
   (show 4*t-b≤3/2*q by linarith only[hw,he]) hf
  linarith only[h,mul_le_mul_of_nonneg_right hf' ht,mul_le_mul_of_nonneg_right hf' hq]
 unfold f at hr
 have hn₁:0≤q+196/1000*(b-q/2):=by linarith only[hq,he]
 have hd₁:=mul_le_mul_of_nonneg_right hs hn₁
 have hd₂:=mul_le_mul_of_nonneg_right hd hn₁
 linarith only[hD₂,hLc,hb,hr,hd₁,hd₂,he,hq,congrArg (· *(q+t)) hLc]
end ahk.Geo.Flow.m7j
end
section
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/-- A mixed U,V window used only after proving width retention on the graph. -/
structure hEF(h x L W:ℕ) (m n k:ℚ):Prop where
 lo:2≤x
 hi:x≤5
 pos:1≤W
 sub:W≤L
 wide:x+W≤L+2
 size:2*m+max 0 ((x:ℚ)-2)*n≤L+(W:ℚ)*((x:ℚ)-1)+1
 agx:((hEw h:ℚ)+513)*L+59370*W≤k
variable{h x L W:ℕ}{m n k:ℚ}
theorem hEF.dSc(q:hEF h x L W m n k):
  0≤k∧0≤(L:ℚ)-W∧(1:ℚ)/8≤W:=by
 have hp:(1:ℚ)≤W:=by exact_mod_cast q.pos
 exact⟨le_trans (by positivity) q.agx,sub_nonneg.mpr (Nat.cast_le.mpr q.sub),
  le_trans (by norm_num) hp⟩
theorem hEF.m7H(q:hEF h x L W m n k){j:ℕ}
  (hj:(j:ℚ)≤L+(W:ℚ)*((x:ℚ)-1)+1):Plane.ajh x 1 j L W:=by
 have hx:1≤x:=le_trans (by decide) q.lo
 have hj':j≤L+W*(x-1)+1:=by
  apply(Nat.cast_le (α:=ℚ)).mp
  simpa only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_one] using hj
 refine⟨by omega,by have:=q.wide;omega,?_⟩
 simp only[mul_one,one_pow]
 omega
theorem hEF.aN9(hh:h≤1144)(hx:2≤x)(hx':x≤5)
  (hw:1≤W)(hl:W≤L)(hr:x+W≤L+2)
  (hd:2*m+max 0 ((x:ℚ)-2)*n≤L+(W:ℚ)*((x:ℚ)-1)+1)
  (hk:11699*(L:ℚ)+59370*W≤k):
  hEF h x L W m n k:=by
 refine⟨hx,hx',hw,hl,hr,hd,?_⟩
 norm_num[hEw,show h≤1336 by omega]
 exact hk
end ahk.Geo.Flow
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h L W:ℕ}{k m n:ℚ}
theorem Flow.Branch.m7N(q:Flow.Branch C F)(hp:C.IsPrime)
  (hs:gdy C 3)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (he:geN∈J)(hs':gdy J 3)(hu:gdy J 0)(hn:gdJ J<bb9)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hv:bbi F=1)(ew:Flow.hEF h (bbh F) L W m n k)
  (hb:gdJ J≤L+(W:ℚ)*((bbh F:ℚ)-1)+1):
  a5d k*Γ.card≤((L:ℚ)-W)*mixed J [gdh]+W*mixed J [frame 1 1]:=by
 obtain⟨A,hA,hy,hx,ha⟩:=q.over hp hs
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs' true) (gdV hs' true)
 intro E' _ _ _ _ _ f' hf'
 have hfit:Plane.ajh (Plane.total A) A.natDegree (finrank (Generic 1) E') L W:=by
  rw[hx,hy,hv]
  apply ew.m7H
  rw[←hf'.degree]
  exact(gdK hj hd hs' true).trans hb
 have ha':0<A.natDegree:=by rw[hy,hv];decide
 have hr:=hfit.span hA (hf'.mMP (hl q.mem) q.free ha) ha' (hf'.m7E he)
 have htop:afd f' L W= ⊤ := top_unique (hr.ge.trans (m7M f'))
 have hs₀:=hf.m7I (d:=L) (w:=W) hf' htop
 simp only[gdD,ite_true] at hs₀
 exact hf.m7J (w:=W) (d:=L) (x:=k) hd.le hu hz pk ht hΓ hn ew.sub
  (ew.pos.trans ew.sub) ew.agx hs₀
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h L W:ℕ}{m n k:ℚ}
theorem gc5.m7L(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hy:bbi F=1)(ew:hEF h (bbh F) L W m n k):
  a5d k*Γ.card≤((L:ℚ)-W)*mixed J [gdh]+W*mixed J [frame 1 1]:=by
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,A,hc⟩
 · omega
 rw[hy] at hc
 have h₂:=b.bound hc
 rw[Nat.cast_one] at h₂
 have h₃:=m7P h₂ b.lower b.value ew.size
 exact b.branch.m7N b.prime b.seed hl hj hd (hl b.graph) hs hu hn hz pk ht hΓ
  hy ew ((m7F b.prime b.size b.cut.proper hj hd hl hq (gdW geD) rfl
   (m6V _) (m7W _)).trans h₃)
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval)
variable{J C Z₀:Ideal R}{L:List (Ideal R)}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l:ℚ}
variable{L₁ W₁:ℕ}
theorem gc5.hMH(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:gc8 G s t h)
  (ht:gdb P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)
  (hx:bbh F=x)(hy:bbi F=y)(hunit:y=1)
  (q:hEF h x L₁ W₁ m n k):
  a5d k*Γ.card≤((L₁:ℚ)-W₁)*mixed C [j4Q Ω Q,gdh]+(W₁:ℚ)*mixed C [j4Q Ω Q,frame 1 1]+
   a5d k*mixed C [j4Q Ω Q,S]:=by
 obtain⟨L,hL⟩:=gds b.prime b.cut.proper (show dim C=1+1 from b.size)
 have h₀:=q.dSc
 have hl₀:=(m7R k).trans h₀.2.2
 have hl₁:=(m7S k).trans hl₀
 apply le_trans _ (m7V hL b.size h₀.2.1 hl₁ (m7S k))
 apply ggx hL b.prime b.size b.cut.proper hz
  (fun z hz'=>b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (m7S k)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=gdM (gdW gdi) hj'.le
 have hv:=hu.trans (m7O hj'.le)
 have hs:=mul_nonneg (m7S k) (ggN hj'.le)
 by_cases h₃:gdy J 3
 · by_cases h₁:gdy J 0
   · exact(b.m7L hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) (hy.trans hunit) (L:=L₁) (W:=W₁) (k:=k) (by rw[hx];exact q)).trans
      (le_add_of_nonneg_right hs)
   have hh:=m7G h' h₁ pk ht (hsub.trans hΓ)
   exact(mul_le_mul_of_nonneg_left (hh.trans (hGK hJ hj' h₃)) (m7S k)).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
 have hh:=(hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
 exact(mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
  ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l a w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable{L₁ W₁:ℕ}
theorem gc5.hHP(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:gc8 G s t h)
  (ht:gdb P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)
  (hx:bbh F=x)(hy:bbi F=y)(hunit:y=1)
  (q:hEF h x L₁ W₁ m n k)(ha:(bbf F:ℚ)≤a)(hw:0≤w):
  a5d k*Γ.card≤row x y a k ((L₁:ℚ)-W₁) (W₁:ℚ) w (area C):=by
 have h₀:=q.dSc
 apply(b.hMH hz pk ht hΓ hr hx hy hunit q).trans
 apply add_le_add
 · exact add_le_add
    (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy.le)) h₀.2.1)
    (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx.le))
     (le_trans (by norm_num) h₀.2.2))
 exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
  (Nat.cast_le.mpr hx.le) (Nat.cast_le.mpr hy.le)).trans (le_add_of_nonneg_right
   (mul_nonneg hw (gdr b.size.le (gdo ..) geD)))) (m7S k)
end
section
open baw baw.baA abk.Geometry ahk.Height ahk.Dual MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable{L₁ W₁:ℕ}
theorem m7q(q:baC Z₀ F d)(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<bb9)(hb:1≤bbg F)
  (hg:a7k Z₀=g)(h₁:g≤3400)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hy:bbi F=1)(hf:hEF h (bbh F) L₁ W₁ (geE Z₀) (geF Z₀) k):
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k ((L₁:ℚ)-W₁) (W₁:ℚ) (ggp (geE Z₀)) (geH Z₀):=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=((ggy hp.size).trans hg).le
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have hpos:=hf.dSc
 have hpos':=(m7R k).trans hpos.2.2
 have hpos'':=(m7S k).trans hpos'
 have hw:0≤ggp (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have ha':0≤ m7Q F:=by unfold m7Q;positivity
 apply m7K hL hp.prime hp.size hp.dGM hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=m7U (k:=k) (y:=bbi F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=ggE q hp hl hb' (hg.le.trans h₁) ha hi hu
     obtain⟨eX,eY⟩:=b.m7T q hl hp.prime hp.size hv hj hf.lo hf.hi hy
     exact b.hHP h' pk ht (hsub.trans hΓ) hr' eX (eY.trans hy.symm) hy hf hA hw
   have hu:=ggJ hb' hp (ggF q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (m7S k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (ggF q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (m7S k)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
end
end ahk.Geo.Flow
end
end
section
namespace ahk.Geo.Flow.m7j
set_option backward.isDefEq.respectTransparency false
open ahk.Dual ahk.Plane ahk.gc6
def m7o(x:ℕ):ℚ:=if x=5 then 1092/1000 else 1101/1000
def m7D(x:ℕ):ℚ:=if x=5 then 14000 else 16200
theorem m7p(x:ℕ):0< m7o x:=by unfold m7o;split<;>norm_num
theorem m9s(x:ℕ):1092/1000≤ m7o x:=
 by unfold m7o;split<;>norm_num
theorem m9u(x:ℕ):0< m7D x:=by unfold m7D;split<;>norm_num
variable{q b t m n z g K A:ℚ}{x M N h:ℕ}
theorem kSe(hi:Index b q)(hA:0≤A):
  A*(q+196/1000*(b-q/2))≤(A/a θ)*gc6.jet θ b q:=by
 have h:196/1000*A/c θ≤A/a θ:=by
  norm_num[θ,c,a]
  linarith only[hA]
 apply le_trans _ (hi.factor Dual.slope h (le_refl _))
 exact le_of_eq (by ring)
theorem span_le(hg:Plane.fee θ m n≤g)(hm:n≤ m):
  dNn m n≤gbL g:=by
 have hb:val 610000000*g≤gbL g:=le_max_right _ _
 norm_num[val,Certificate.rat,unit] at hb
 norm_num[Plane.fee,θ] at hg
 unfold dNn
 linarith only[hb,hm,hg]
theorem m9r(hh:h≤1144)(hx:x≤5)(hi:Index b q)
  (hm:n≤ m)(hn:0<n)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=n)
  (hg:Plane.fee θ m n=g)(h₀:75≤g)(hz:g≤z)(hK:m7D x≤K)
  (ht:0≤t)(hw:2*t≤q)(htm:t*(2*m+n*x)≤(2*b+q)*(n*x)):
  (x≤2∧(2*m-1)*(q+t)+(1/8)*(b+x*q) ≤
    ((m7o x*gbL z)/a θ)*gc6.jet θ b q) ∨
  ∃L W:ℕ,hEF h x L W m n (K*gbL z) ∧
    ((L:ℚ)-W)*(q+t)+W*(b+x*q)≤((m7o x*gbL z)/a θ)*gc6.jet θ b q:=by
 have hm₀:=h₀.trans (hg.ge.trans (Dual.slope.hJt hm))
 have hd:250≤gbL z:=by
  have hb:val 610000000*z≤gbL z:=le_max_right _ _
  norm_num[val,Certificate.rat,unit] at hb
  linarith only[h₀,hz,hb]
 have hs:=span_le (hg.le.trans hz) hm
 have hd₀:0≤gbL z:=le_trans (by norm_num) hd
 have hr:=kSe hi (mul_nonneg (m7p x).le hd₀)
 have hkd:=mul_le_mul_of_nonneg_right hK hd₀
 by_cases h₂:x≤2
 · left
   refine⟨h₂,le_trans ?_ hr⟩
   rw[m7o,if_neg (by omega)]
   exact m8P hm hn hm₀ hd hs hi.pos hi.base ht hw (by exact_mod_cast h₂) htm
 right
 have h₃:3≤x:=by omega
 interval_cases x
 · norm_num only[Nat.cast_ofNat] at htm ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8Q hm hn hm₀ hM hN hd hs hi.pos hi.base ht hw htm
   exact⟨L,W,hEF.aN9 hh (by decide) (by decide) hW hL hR hu (hk.trans hkd),ha.trans hr⟩
 · norm_num only[Nat.cast_ofNat] at htm ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8R hm hn hm₀ hM hN hd hs hi.pos hi.base ht hw htm
   exact⟨L,W,hEF.aN9 hh (by decide) (by decide) hW hL hR hu (hk.trans hkd),ha.trans hr⟩
 · norm_num only[Nat.cast_ofNat] at htm ⊢
   obtain⟨L,W,hW,hL,hR,hu,hk,ha⟩:=m8S hm hn hm₀ hM hN hd hs hi.pos hi.base ht hw htm
   exact⟨L,W,hEF.aN9 hh (by decide) (by decide) hW hL hR hu (hk.trans hkd),ha.trans hr⟩
end ahk.Geo.Flow.m7j
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open baw baw.baA abk.Geometry ahk.Dual m7j
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F:R}{d h:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
/-- A second menu, leaving all pre-existing Trial72 data unchanged. -/
def m7i (Z₀ : Ideal R) (F : R) (Γ : Finset K) (h : ℕ) : Prop :=
  ∀ (L W : ℕ) (k : ℚ), bbi F = 1 →
    hEF h (bbh F) L W (geE Z₀) (geF Z₀) k →
    a5d k*Γ.card ≤ row (bbh F) (bbi F) (m7Q F) k
      ((L:ℚ)-W) (W:ℚ) (ggp (geE Z₀)) (geH Z₀)
theorem ggo.m9p(q:ggo P z Z₀ F d Γ)(aKV:m7i Z₀ F Γ h)
  {L W:ℕ}{k v:ℚ}(hy:bbi F=1)
  (hf:hEF h (bbh F) L W (geE Z₀) (geF Z₀) k)(hv:0≤v)
  (hr:((L:ℚ)-W)*(geL Z₀+geH Z₀ (frame 1 1) (frame 1 1))+
    W*(geK Z₀+bbh F*geL Z₀)≤v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤ inflate*aae.p*z.I*v:=by
 have h₀:=hf.dSc
 have hh:=(aKV L W k hy hf).trans (m9t q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total hy h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
theorem ggo.m7A(q:ggo P z Z₀ F d Γ)(aKV:m7i Z₀ F Γ h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)(hnn:0≤z.N)
  {u c:ℚ}(hK:m7D (bbh F)≤c)(hP:(P.L₀:ℚ)≤c)
  (hu:z.G≤u)(hmin:75≤z.G∨100≤u):
  a5d (c*gbL u)*z.N*aae.scale ≤
   inflate*aae.p*z.I*((m7o (bbh F)*gbL u)/Plane.a θ):=by
 have hv:=div_nonneg (mul_nonneg (m7p (bbh F)).le (gbO u).le) Dual.slope.ap.le
 have hd:gbL z.G≤gbL u:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hu (gcn _))
 have hi:a5d (c*gbL u)*z.N*aae.scale ≤
   a5d (P.L₀*gbL z.G)*z.N*aae.scale:=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (m7e ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg P.L₀)).trans
    (mul_le_mul_of_nonneg_right hP (gbO u).le))) hnn) aae.gj8.le
 by_cases hz:75≤z.G
 · obtain⟨hw,hw',hm,hn,_⟩:=q.agt hy
   have ho:=ggu q.parent.size
   have hg:=(ggy q.parent.size).trans q.size
   obtain⟨M,hM⟩:=ggt q.parent.size
   have hN:(d:ℚ)=geF Z₀:=by rw[ggv q.law,hy,Nat.cast_one,mul_one]
   rcases m9r hh hx (ggz q.parent.size) ho hn hM hN hg hz hu hK hw hw' hm with
    ⟨hs,hcharge⟩ | ⟨L,W,hf,hcharge⟩
   · have ha:75≤geE Z₀:=hz.trans (hg.ge.trans (Dual.slope.hJt ho))
     have h₂:2*geE Z₀≤gbL z.G:=by
      have ht:=span_le hg.le ho
      unfold dNn at ht
      linarith only[ht,hn,ho]
     have he:max 0 ((bbh F:ℚ)-2)=0:=
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast hs))
     exact hi.trans (q.m9q hy
      (.cut (D:=2*geE Z₀) (by omega) hy.le (by linarith only[ha]) h₂ (by rw[he,zero_mul,add_zero]))
      hv hcharge)
   exact q.m9p aKV hy hf hv hcharge
 have hu':100≤u:=hmin.resolve_left hz
 have hd₁:gbL z.G≤915/2:=by
  unfold gbL
  apply max_le (by norm_num)
  norm_num[val,Certificate.rat,unit]
  linarith only[hz]
 have hd₂:610≤gbL u:=by
  have h:val 610000000*u≤gbL u:=le_max_right _ _
  norm_num[val,Certificate.rat,unit] at h
  linarith only[hu',h]
 have hm:1413/1000*gbL z.G≤ m7o (bbh F)*gbL u:=by
  linarith only[hd₁,hd₂,mul_le_mul_of_nonneg_right (m9s (bbh F))
   (gbO u).le]
 exact(hi.trans (q.m65 hx hy)).trans (mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right hm Dual.slope.ap.le)
  (((ggz q.parent.size).ggD Dual.slope).trans q.factor))
end ahk.Geo.Flow
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c
set_option backward.isDefEq.respectTransparency false
open ahk.Dual ahk.Geo ahk.aae ahk.gc6 ahk.Plane
open abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def m7d(u k x:ℚ):ℚ:=u*a5d (k*gbL x)/gbL x
theorem m8G{r:Entry}{x u k v:ℚ}(hf:r.G/2≤r.H)(hu:0≤u)
  (hh:a5d (k*gbL x)*r.N*aae.scale ≤
   inflate*aae.p*(m8I r).I*(v*gbL x/a θ))
  (hc:u*inflate*aae.p*(4*hDi.B)*v≤ scale*a θ):
  r.G/2+m7d u k x*r.N≤r.H:=by
 rw[m8H,←mul_div_assoc] at hh
 have ht:=(le_div_iff₀ Dual.slope.ap).mp hh
 rw[add_comm,←le_sub_iff_add_le,m7d,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos gj8 Dual.slope.ap)
 linarith only[mul_le_mul_of_nonneg_left ht hu,mul_le_mul_of_nonneg_right hc
  (mul_nonneg (sub_nonneg.mpr hf) (gbO x).le)]
end ahk.Certificate.a9e.a9c
end
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:gin g w t Γ h P r)
include q
variable{b:af2}
theorem m8K(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b)(ht:gdb b.phase h):
  ∃Γ',ggo b.phase (m8I r) P F d Γ'∧m7i P F Γ' h:=by
 have hx:1≤bbh F:=by have h₁:=p.xy;have h₂:=q.m8E hv p;omega
 have hp:Parent P false:=by simpa only[axis] using q.parent
 obtain⟨hi,hu,hj,hw,he⟩:=q.bfR axis hv p hb
 obtain⟨f,a,l,hf⟩:=m7s hp
 have data:gc8 g w t h:=q.data
 obtain⟨Γ',hs,hr,hc⟩:=m8F hp hf (m7u hf p hb) hi hu data ht q.subset
 have hJ:=q.agv axis
 have h₁:=hJ.2.1.trans (m8H r).symm
 have h₂:=hJ.2.2.trans (m8J r).symm
 have ha:bbf F<bb9:=by
  have hd:=(q.adp hv p).2.1
  exact_mod_cast (show(bbf F:ℚ)<bb9 by
   apply lt_of_le_of_lt _ (show(450000:ℚ)<bb9 by norm_num[bb9]);linarith only[hd,q.right,q.degrees.1])
 refine⟨Γ',⟨hp,hv,p,hx,hb,hJ.1,h₁,h₂,h₂.ge.trans hj,.inr ?_,?_⟩,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   linarith only[he,hc]
 · intro k u l fare
   exact m7r p hp hv hx ha hb hJ.1 (q.degrees.2.1.trans (by norm_num)) hj hw hn
    data ht cfg.balance (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr fare
 intro L W k hy ew
 exact m7q p hp hv hx ha hb hJ.1 (q.degrees.2.1.trans (by norm_num)) hj hw hn
  data ht (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr hy ew
open m7j
theorem m7y(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b)(ht:gdb b.phase h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  {z u k:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z)
  (h₀:0≤u)(hk:m7D (bbh F)≤k)(hp:(b.phase.L₀:ℚ)≤k)
  (hc:u*inflate*aae.p*(4*hDi.B)*m7o (bbh F)≤aae.scale*Plane.a θ):
  r.G/2+m7d u k z*r.N≤r.H:=by
 obtain⟨Γ',c,hpast⟩:=q.m8K axis hv p hb hn cfg ht
 have hN:=(mul_nonneg (Dual.gcn _) q.degrees.2.2.1).trans q.high.le
 exact m8G q.front h₀ (c.m7A hpast hh hy hx hN hk hp hz hmin) hc
theorem m7v(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b)(ht:gdb b.phase h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F=5)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z):
  r.G/2+m7d 7668 (max (b.phase.L₀:ℚ) 14000) z*r.N≤r.H:=by
 refine q.m7y axis hv p hb hn cfg ht hh hy hx.le hz hmin (by norm_num) ?_ (le_max_left _ _) ?_
 · rw[m7D,hx,if_pos rfl]
   exact le_max_right _ _
 · norm_num[m7o,hx,inflate,aae.p,hDi.B,aae.scale,Plane.a,θ]
theorem m7w(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b)(ht:gdb b.phase h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤4)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z):
  r.G/2+m7d 7606 (max (b.phase.L₀:ℚ) 16200) z*r.N≤r.H:=by
 have he:bbh F≠5:=by omega
 refine q.m7y axis hv p hb hn cfg ht hh hy (by omega) hz hmin (by norm_num) ?_ (le_max_left _ _) ?_
 · rw[m7D,if_neg he]
   exact le_max_right _ _
 · norm_num[m7o,he,inflate,aae.p,hDi.B,aae.scale,Plane.a,θ]
end ahk.Certificate.a9e.Section.gin
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
/-- An admissible top for a shear quote, in 10^8 units. -/
def t5c(l d:ℕ):=if 75*unit≤l then d else max (73*unit) d
def m8y(u K L₀ l d:ℕ):=
 let n:=gbM (t5c l d)
 «over» (u * gb1 (max L₀ K * n)) n
theorem t5b(u K L₀ l d:ℕ):
  val (m8y u K L₀ l d)≤ m7d u K (val (t5c l d)):=by
 unfold m7d m8y
 apply(le_div_iff₀ (gbO _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left (gbN _) (gcn _))
 apply le_trans (gbW _ _)
 rw[gcp]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 apply gb2
 rw[gcp]
 exact mul_le_mul (Nat.cast_le.mpr (le_max_right _ _)) (gbN _)
  (gbO _).le (Nat.cast_nonneg _)
theorem t5d{l d:ℕ}{x:ℚ}(hl:val l≤x)(hd:x≤val d):
  x≤val (t5c l d)∧(75≤x∨73≤val (t5c l d)):=by
 have ho (n:ℕ):val (n*unit)=n:=gcq n
 unfold t5c
 split
 next h=>
  have h₀:=(val_le.mpr h).trans hl
  rw[ho,Nat.cast_ofNat] at h₀
  exact⟨hd,Or.inl h₀⟩
 next=>
  rw[val_max,ho,Nat.cast_ofNat]
  exact⟨hd.trans (le_max_right _ _),Or.inr (le_max_left _ _)⟩
theorem m8U{r:Entry}{u K L₀ l d old:ℕ}
  (hn:0≤r.N)(hl:val l≤r.G)(hd:r.G≤val d)
  (hold:r.G/2+val old*r.N≤r.H)
  (hnew:∀z:ℚ,r.G≤z→75≤r.G∨73≤z →
   r.G/2+m7d u K z*r.N≤r.H):
  r.G/2+val (max old (m8y u K L₀ l d))*r.N≤r.H:=by
 rw[val_max,max_mul_of_nonneg _ _ hn,add_max]
 obtain⟨ha,hb⟩:=t5d hl hd
 exact max_le hold ((add_le_add le_rfl
  (mul_le_mul_of_nonneg_right (t5b u K L₀ l d) hn)).trans (hnew _ ha hb))
end ahk.Certificate.a9e.a9c
end
end
section
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
open baw baw.baA abk.Geometry ahk.Height ahk.Dual MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{Z₀ J J':Ideal R}{f:lI2}{a b:ℕ}
variable{G:a5j}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
theorem m7m(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<hDJ Z₀)(hu:hDJ Z₀≤24000)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(hDJ Z₀/gc6.c θ)^2:=by
 have hj:=m7t hf hi
 have hd:f.totalDegree<bb9:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (gc6.hGw Dual.slope).le)
  exact_mod_cast he.trans_lt (show(24000:ℚ)/gc6.c θ<bb9 by norm_num[gc6.c,θ,bb9])
 have hh:=(m7C hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,m7l Z₀ G s Γ,?_⟩
 have ha:m7B Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end ahk.Geo.Flow
end
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
open m7j
/-- Inputs to the projected graph quote, independent of the tariffs for other branches.
    ρ denotes the physical B coefficient after division by the width denominator. -/
structure h5m(g:a5j) (w:K) (t Γ:Finset K) (h:ℕ) (P:Ideal R)
  (r:Entry)(ρ:ℚ):Prop where
 parent:Parent P false
 cover:On g w P Γ
 subset:Γ⊆t
 data:gc8 g w t h
 aK5:r.N*f8Q.scale+30000000000*r.H≤Γ.card
 size:a7k P=r.G
 first:hDJ P≤4*ρ*(r.H-r.G/2)
 second:ggq P≤300000
 front:r.G/2≤r.H
 left:r.H≤1460
 nonneg:0≤r.N
 base:ρ≤4
namespace h5m
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{ρ:ℚ}
def aqL(r:Entry)(P:Ideal R):Entry:=
 {r with H:=r.G/2+hDJ P/(4*Dual.B),J:=r.G/2+ggq P/(4*Dual.A)}
theorem m68(r:Entry)(P:Ideal R):(aqL r P).I=hDJ P:=by
 norm_num[Entry.I,aqL,Dual.B]
<;>ring
theorem m7x(r:Entry)(P:Ideal R):(aqL r P).R=ggq P:=by
 norm_num[Entry.R,aqL,Dual.A]
<;>ring
def phase:Phase:={Dual.first with L:=31009,L₀:=11186,L₂:=142138}
theorem arY(hl:1097≤h)(hh:h≤1144):gdb phase h:=by
 have h':h≤1336:=by omega
 refine⟨hl,by omega,?_,?_,?_⟩ <;>
  simp[hEw,hEy,hh,h',phase]
theorem balance:2*max (59883+(phase.L₀:ℚ)) ((513+phase.L₀)/θ)≤phase.L₂:=by
 norm_num[max_def,phase,θ]
variable(q:h5m g w t Γ h P r ρ)
include q
theorem agE(hv:dim (ggH P)=3)(p:baC P F d)(hb:1≤bbg F)
  (hx:bbh F≤5):
  0<hDJ P∧hDJ P≤24000∧r.G≤3400 ∧
  (bbh F:ℚ)*ggq P≤570000000∧bbf F<bb9 ∧
  r.N*f8Q.scale+(Flow.m7n r.G+(hDJ P/gc6.c θ)^2)≤Γ.card:=by
 have hd:0≤r.G:=(hDI q.parent).trans q.size.le
 have hn:=(div_nonneg hd (show 0≤(2:ℚ) by norm_num)).trans q.front
 have hu:r.G≤2920:=by linarith only[q.left,q.front]
 have hi:0<hDJ P:=by
  have h₁:0<2*θ-θ^2:=by norm_num[θ]
  have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
  have h₃:(0:ℚ)<bbg F:=by exact_mod_cast hb
  exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.aRU q.parent.prime q.parent.size hv)
 have hm:hDJ P≤16*r.H:=by
  linarith only[q.first,hd,mul_le_mul_of_nonneg_right q.base (sub_nonneg.mpr q.front)]
 have hh:hDJ P≤24000:=by linarith only[hm,q.left]
 refine⟨hi,hh,hu.trans (by norm_num),?_,?_,?_⟩
 · have hw:(bbh F:ℚ)≤5:=by exact_mod_cast hx
   linarith only[hw,mul_le_mul_of_nonneg_left q.second (Nat.cast_nonneg (bbh F))]
 · have hp:=p.h5y q.parent.prime q.parent.size hv
   have ha:(bbf F:ℚ)≤(d:ℚ)*bbf F:=le_mul_of_one_le_left
    (Nat.cast_nonneg _) (by exact_mod_cast p.pos)
   norm_num[θ] at hp
   have hnat:(bbf F:ℚ)<(2130706433:ℚ):=by linarith only[ha,hp,q.second]
   unfold bb9
   exact_mod_cast hnat
 apply le_trans _ q.aK5
 have hs:=mul_le_mul hh hm hi.le (show(0:ℚ)≤24000 by decide)
 have he:=mul_le_mul hu (show r.G≤2*r.H by linarith only[q.front]) hd
  (show(0:ℚ)≤2920 by decide)
 norm_num[Flow.m7n,gc6.c,θ]
 linarith only[hs,he,hn]
theorem aNw(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  {b:Phase}(hc:2*max (59883+(b.L₀:ℚ)) ((513+b.L₀)/θ)≤b.L₂)(ht:gdb b h)
  (hy:bbi F=1)(hx':bbh F≤5):
  ∃Γ',ggo b (aqL r P) P F d Γ'∧m7i P F Γ' h:=by
 have hx:1≤bbh F:=hy.ge.trans p.xy
 obtain⟨hi,hu,hg,hw,ha,he⟩:=q.agE hv p hb hx'
 obtain⟨f,a,l,hf⟩:=m7s q.parent
 obtain⟨Γ',hs,hr,hl⟩:=m7m q.parent hf (m7u hf p hb) hi hu q.data ht q.subset
 refine⟨Γ',⟨q.parent,hv,p,hx,hb,q.size,(m68 _ _).symm,(m7x _ _).symm,
  (m7x r P).le.trans q.second,.inr ?_,?_⟩,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   linarith only[he,hl]
 · intro k u l fare
   exact m7r p q.parent hv hx ha hb q.size hg q.second hw hn
    q.data ht hc (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr fare
 intro L W k hy ew
 exact m7q p q.parent hv hx ha hb q.size hg q.second hw hn
  q.data ht (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr hy ew
theorem m7z(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  {b:Phase}(hc:2*max (59883+(b.L₀:ℚ)) ((513+b.L₀)/θ)≤b.L₂)(ht:gdb b h)
  (hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  {z u k:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z)
  (h₀:0≤u)(hk:m7D (bbh F)≤k)(hp:(b.L₀:ℚ)≤k)
  (hu:u*inflate*aae.p*(4*ρ)*m7o (bbh F)≤aae.scale*Plane.a θ):
  r.G/2+m7d u k z*r.N≤r.H:=by
 obtain⟨Γ',c,hpast⟩:=q.aNw hv p hb hn hc ht hy hx
 have ht':=c.m7A hpast hh hy hx q.nonneg hk hp hz hmin
 rw[m68] at ht'
 have hv':=div_nonneg (mul_nonneg (m7p (bbh F)).le (gbO z).le) Dual.slope.ap.le
 have h₁:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.first
  (mul_nonneg m66.le aae.p_pos.le)) hv'
 have h₂:=ht'.trans h₁
 change a5d (k*gbL z)*r.N*aae.scale≤_ at h₂
 rw[←mul_div_assoc] at h₂
 have ht₁:=(le_div_iff₀ Dual.slope.ap).mp h₂
 rw[add_comm,←le_sub_iff_add_le,m7d,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos aae.gj8 Dual.slope.ap)
 linarith only[mul_le_mul_of_nonneg_left ht₁ h₀,mul_le_mul_of_nonneg_right hu
  (mul_nonneg (sub_nonneg.mpr q.front) (gbO z).le)]
theorem m7y(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤5)
  {z u:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z)(h₀:0≤u)
  (hu:u*inflate*aae.p*(4*ρ)*m7o (bbh F)≤aae.scale*Plane.a θ):
  r.G/2+m7d u (m7D (bbh F)) z*r.N≤r.H:=by
 apply q.m7z hv p hb hn balance (arY hl hh) hh hy hx hz hmin h₀ le_rfl _ hu
 unfold m7D
 split<;>norm_num[phase]
theorem m7v(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F=5)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z)(hρ:ρ≤343000/88024):
  r.G/2+m7d 7563 14000 z*r.N≤r.H:=by
 have hrate:(7563:ℚ)*inflate*aae.p*(4*ρ)*m7o (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[m7o,hx,inflate,aae.p,aae.scale,Plane.a,θ]
  linarith only[hρ]
 simpa only[m7D,if_pos hx] using
  q.m7y hv p hb hn hl hh hy (by omega) hz hmin (by norm_num) hrate
theorem m7w(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)
  (hl:1097≤h)(hh:h≤1144)(hy:bbi F=1)(hx:bbh F≤4)
  {z:ℚ}(hz:r.G≤z)(hmin:75≤r.G∨100≤z)(hρ:ρ≤343000/88024):
  r.G/2+m7d 7502 16200 z*r.N≤r.H:=by
 have he:bbh F≠5:=by omega
 have hrate:(7502:ℚ)*inflate*aae.p*(4*ρ)*m7o (bbh F)≤aae.scale*Plane.a θ:=by
  norm_num[m7o,he,inflate,aae.p,aae.scale,Plane.a,θ]
  linarith only[hρ]
 simpa only[m7D,if_neg he] using
  q.m7y hv p hb hn hl hh hy (by omega) hz hmin (by norm_num) hrate
end h5m
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
/-- The actual public data used for a low, non-axial plane.  In particular
there is no auxiliary identity in terms of the older nominal widths. -/
structure hG8(g:a5j) (w:K) (t Γ:Finset K) (h:ℕ) (P:Ideal R)
  (r:Entry)(ρ:ℚ):Prop where
 bnd:h5m g w t Γ h P r ρ
 low:1097≤h
 high:h≤1144
 a9j:ggq P≤4*(4000000/88024)*(1200-r.G/2)
 aK5:r.N*f8Q.scale+586300000000*r.H≤Γ.card
namespace hG8
variable{ρ:ℚ}(q:hG8 g w t Γ h P r ρ)
include q
theorem count:r.N*f8Q.scale≤Γ.card:=by
 have hG:0≤r.G:=(hDI q.bnd.parent).trans_eq q.bnd.size
 linarith only[hG,q.bnd.front,q.aK5]
theorem h5x:∃u B V J a,a6I.Input u g t B V J a w:=by
 obtain⟨u,B,V,J,a,ch,hit,ha⟩:=q.bnd.data
 have:=q.low
 have:=q.high
 refine⟨u,B,V,J,a,ch,hit,?_,?_⟩<;>have:=q.low<;>omega
theorem h5C{D:ℕ}(hm:∀z∈Γ,aeval (point g w z) F=0)
  (hn:F≠0)(hf:degreeOf 2 F=0)(hy:bbi F=0)
  (ha:bbf F<bb9)(hx:bbh F≤D)(hd:2≤D)(hu:D≤448):
  10000*Γ.card≤10000*D+10000*(bbf F+bb9*bbg F) +
   89000*(D-1)*(bbf F+bb9*bbg F):=by
 obtain⟨u,B,V,J,a,i⟩:=q.h5x
 obtain⟨G,hG,hx',hy',ha',hb',hc⟩:=f2k.h5u hn hf hm
 exact i.h5F q.bnd.subset hG ((a6I.h5p G).trans (hx'.trans hx))
  (Nat.eq_zero_of_le_zero (hy'.trans hy.le)) (ha'.trans_lt ha)
  (by unfold a6I.a8L;exact Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')) hd hu hc
theorem h5t{H:Flow.Raw}(p:baC P F d)(hy:bbi F=1)
  (hx:bbh F≤6)(ha:bbf F≤450000)(hb:bbg F≤30)
  (l:Flow.Lift F H)(h₀:¬ F∣Flow.bb4 H):Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (Flow.bb4 H)≤degreeOf i F:=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm=>MvPolynomial.degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:bbh (Flow.bb4 H)≤bbh F:=Finset.sup_mono l.small
 let R₀:=Slope.det F (Flow.bb4 H)
 have hA:bbf R₀≤900000:=(Slope.h5q 3).trans
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans Dp)
 have hB:bbg R₀≤60:=(Slope.h5q 4).trans
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans Dp)
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.h5q 2).trans (by have:=hi 2;rw[p.free] at *;omega))
 have hY:=Slope.h5r hy.le ((hi 1).trans hy.le)
 have hX:=Slope.h5s hx (hu.trans hx)
 have hn:=Slope.amA p.prime hy h₀
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.bnd.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,Flow.h5A,
   l.zeros _ _ _ hF,hF,map_zero,mul_zero,zero_mul,sub_self]
 have hq:=q.h5C (D:=11) hz hn hW hY (hA.trans_lt Dp) hX Dp Dp
 unfold bb9 at hq
 omega
/-- The last-tick cap suffices even at A = 4000000. -/
theorem h5D(hv:dim (ggH P)=3)(p:baC P F d)
  : bbf F≤450000:=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast p.pos
 have hpos:0≤2*θ-θ^2:=by norm_num[θ]
 have hj:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbf F)) hd) hpos).trans
   ((p.h5y q.bnd.parent.prime q.bnd.parent.size hv).trans q.a9j)
 have hG:0≤r.G:=(hDI q.bnd.parent).trans_eq q.bnd.size
 unfold θ at hj
 exact_mod_cast (show(bbf F:ℚ)≤450000 by linarith only[hj,hG])
private theorem h5z{z:ℕ}(p:baC P F d)
  (hx:bbh F≤4)(hy:bbi F=1)(ha:bbf F≤450000)
  (hb:1≤bbg F)(h₂:bbg F≤22)(h₃:bbh F=4→ bbg F≤z)
  (hz:5≤z):Γ.card≤392000*(bb9*z+450100):=by
 obtain⟨H,l⟩:=Flow.h5o p.prime.ne_zero
 by_cases he:F∣Flow.bb4 H
 · obtain⟨G,j⟩:=Slope.h5B l he p q.bnd.cover
   obtain⟨u,B,V,J,a,i⟩:=q.h5x
   by_cases h₁:bbh F=4
   · exact(i.h5G q.bnd.subset j.dZ7 (j.width.trans_le hx) (j.slope.trans hy)
      (j.first.trans_le ha) (j.second.symm ▸ hb) (j.second.trans_le (h₃ h₁)) j.afs).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by have:=j.first;omega) _))
   have hq:a6I.a8L G+7≤47000000000:=by
    have h₄:=j.second.trans_le h₂
    have h₅:=j.first.trans_le ha
    unfold a6I.a8L a6J.a6M.p
    omega
   refine(i.h5w q.bnd.subset Dp j.dZ7.ne_zero
    (j.first.trans_le ha |>.trans_lt Dp) (j.width.trans_le (by omega))
    (j.slope.trans hy).le hq j.afs).trans ?_
   unfold bb9
   omega
 refine(q.h5t p hy (hx.trans Dp) ha (h₂.trans Dp) l he).trans ?_
 unfold bb9
 omega
theorem h5n(p:baC P F d)(hx:bbh F≤4)(hy:bbi F=1)
  (ha:bbf F≤450000)(hb:1≤bbg F)(h₂:bbg F≤22)
  (h₃:bbh F=4→ bbg F≤5):r.N≤Dual.val 417619641:=by
 have ht:=q.h5z p hx hy ha hb h₂ h₃ le_rfl
 have hh:=q.aK5.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
 have hg:=(p.one_le q.bnd.parent.size (by omega)).trans q.bnd.size.le
 norm_num[f8Q.scale,bb9] at hh
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[hh,hg,q.bnd.front]
theorem h5E(p:baC P F d)(hx:bbh F≤4)(hy:bbi F=1)
  (ha:bbf F≤450000)(hb:1≤bbg F)(hl:bbg F≤8):
  r.N≤Dual.val 668300000:=by
 have ht:=q.h5z (z:=8) p hx hy ha hb (by omega) (fun _=>hl) Dp
 have hh:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
 norm_num[f8Q.scale,bb9] at hh
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[hh]
theorem h5v(p:baC P F d)(hx:bbh F≤4)(hy:bbi F=1)
  (ha:bbf F≤450000)(hb:1≤bbg F):
  r.N≤Dual.val 417619641 ∨
  (hXb.a6J P∧(r.N≤Dual.val 668300000∨hXb.h4n P)):=by
 have h₀:=p.xy
 by_cases hu:bbg F≤22∧(bbh F=4→ bbg F≤5)
 · exact Or.inl (q.h5n p hx hy ha hb hu.1 hu.2)
 right
 refine⟨⟨F,d,p,hy.ge,by omega⟩,?_⟩
 by_cases h₈:bbg F≤8
 · exact Or.inl (q.h5E p hx hy ha hb h₈)
 exact Or.inr ⟨F,d,p,hy.ge,by omega⟩
end hG8
end ahk.Certificate.a9e.Section
end
end

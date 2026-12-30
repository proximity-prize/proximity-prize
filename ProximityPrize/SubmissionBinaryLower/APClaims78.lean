import ProximityPrize.SubmissionBinaryLower.APCert78C
import ProximityPrize.SubmissionBinaryLower.FlatPivot70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
import ProximityPrize.SubmissionBinaryLower.FlatContact70
set_option Elab.async false
set_option linter.all false
section

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ucB ucP ucZ ubY ubQ ubQ.uxW
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

noncomputable def exceptionalSiteSet77 (D : ubN) : Finset L :=
  (Finset.univ.filter fun i : I =>
    D.k i = 2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0).map
      ⟨fun i => jK (BinaryIRSProfile.domain i), ((jK).injective).comp BinaryIRSProfile.domain.injective⟩

noncomputable def exceptionalSite77 (D : ubN) (x : L) : ℤ :=
  if x ∈ exceptionalSiteSet77 D then 1 else 0

theorem exceptionalSiteSum77 (D : ubN) (S : Finset L) (cover : exceptionalSiteSet77 D ⊆ S) :
    ∑ x ∈ S, exceptionalSite77 D x = (ucu.nativeExceptional D : ℤ) := by
  unfold exceptionalSite77
  rw [←Finset.sum_filter]
  have filter : S.filter (· ∈ exceptionalSiteSet77 D) = exceptionalSiteSet77 D := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨cover hx, hx⟩⟩
  rw [filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold exceptionalSiteSet77 ucu.nativeExceptional
  rw [Finset.card_map]

theorem exceptionalSiteOrders77 {D : ubN} (bn : D.gj 1 ≠ 0)
    (On : rationalOdd (udN D) ≠ 0)
    (q : K[X]) (qn : q ≠ 0) (q2 : q^2 = (D.gj 2 * D.gj 1).derivative)
    (x : L) (hit : x ∈ exceptionalSiteSet77 D) :
    ucY D x = 0 ∧ uk3 D x = 0 ∧
    1 ≤ Data.atX x (planeMap (D.gj 2)) ∧ 1 ≤ Data.atX x (planeMap q) ∧
    Data.atX x (planeMap (D.gj 2)) ≤ 2 * Data.atX x (rationalOdd (udN D)) + 1 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hit
  rcases (Finset.mem_filter.mp hi).2 with ⟨ki,fi⟩
  let x := jK (BinaryIRSProfile.domain i)
  change ucY D x = 0 ∧ uk3 D x = 0 ∧ _
  have ndom : ord x (ext (planeMap Ndom)) = 1 := ulo x ⟨i,rfl⟩
  have zer := (uAB6 i (by omega) (by omega)).mp fi
  have mpos (p : K[X]) (pn : p ≠ 0) (pz : p.eval (BinaryIRSProfile.domain i) = 0) :
      1 ≤ ord x (ext (planeMap p)) := by
    rw [ucj]
    have h := (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr pn)).mpr
      (by change (p.map jK).eval (jK (BinaryIRSProfile.domain i)) = 0; rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, pz, map_zero])
    exact_mod_cast h
  have a := mpos _ D.ucc zer.1
  have b := mpos _ bn zer.2
  have P := nz _ (mul_ne_zero D.ucc bn)
  have Mn' : planeMap Ndom ≠ 0 := Mn
  have fne : udN D ≠ 0 := div_ne_zero P Mn'
  have ordF : ord x (ext (udN D)) =
      ord x (ext (planeMap (D.gj 2))) + ord x (ext (planeMap (D.gj 1))) - 1 := by
    rw [udN, map_div₀, ord_div x (en70 P) (en70 Mn'), map_mul, map_mul,
      ord_mul x (en70 (nz _ D.ucc)) (en70 (nz _ bn)), ndom]
  have diff : rationalDerivative (ext (udN D)) = (ext (rationalOdd (udN D)))^2 := by
    rw [uh8, ←map_pow]
    rfl
  have high := ugV x (en70 fne) (diff.symm ▸ pow_ne_zero 2 (en70 On))
  rw [diff, ord_pow x (en70 On)] at high
  have diffQ : rationalDerivative (ext (planeMap (D.gj 2 * D.gj 1))) = (ext (planeMap q))^2 := by
    rw [uh8, ufU, ←q2, map_pow, map_pow]
  have qr := ugV x (en70 P) (diffQ.symm ▸ pow_ne_zero 2 (en70 (nz _ qn)))
  rw [diffQ, ord_pow x (en70 (nz _ qn)), map_mul, map_mul,
    ord_mul x (en70 (nz _ D.ucc)) (en70 (nz _ bn))] at qr
  have yc : ucY D x = 0 := by
    unfold ucY
    apply if_neg
    rintro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp h
    have ji : j = i := BinaryIRSProfile.domain.injective (((jK).injective) eq)
    subst j
    have z := (Finset.mem_filter.mp hj).2
    omega
  have tc : uk3 D x = 0 := by
    unfold uk3
    apply if_neg
    rintro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp h
    have ji : j = i := BinaryIRSProfile.domain.injective (((jK).injective) eq)
    subst j
    have z := (Finset.mem_filter.mp hj).2
    omega
  refine ⟨yc,tc,a,?_,?_⟩
  ·change 1 ≤ ord x (ext (planeMap q))
   clear * - a b qr
   omega
  ·change ord x (ext (planeMap (D.gj 2))) ≤ 2 * ord x (ext (rationalOdd (udN D))) + 1
   clear * - ordF high b
   omega

end ProximityPrize.SubmissionBinaryLower.uxZ

end
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
def APBudget77 (a φ k u ρ T l n1 v b z ex : ℤ) : Prop :=
  (∃ cr : ℤ, 2*cr≤k+2*ρ-2 ∧ 0≤37430680*φ + 74861364*(k+u) + 240480587*(k+T) + (-203696854)*ρ + (-149722732)*n1 + 999999996*l + (-989626613)*v + (-37430680)*k + 74861364*cr) ∨
  (∃ gd : ℤ, 4*gd≤b-2*φ ∧ 2*gd+2≤u-φ-2*T ∧ 0≤3464916*a + (-3464916)*z + 129550323*φ + 131427606*(k+u) + 165327704*(k+T) + (-92324711)*ρ + (-168189059)*n1 + 999999996*l + (-963890220)*v + (-64775160)*k + 129550323*gd + 4040*ex) ∨
  (∃ gd cr : ℤ, 4*gd≤b-2*φ ∧ 2*gd+2≤u-φ-2*T ∧ 2*cr≤k+2*ρ-2 ∧ 0≤11738635*a + (-11738635)*z + 135219882*φ + 52755239*(k+u) + 262556771*(k+T) + (-270439768)*ρ + (-212329671)*n1 + 999999996*l + (-902936986)*v + (-135219882)*k + 135219882*gd + 9458*ex + 135219884*cr)

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem uBAL {D:ubN} (bn:D.gj 1≠0)
   (On:rationalOdd (udN D)≠0)
   (od:rationalDerivative (rationalOdd (udN D))=0)
   (x:L):0<=ord x (ext (rationalOdd (udN D))) /\
    ord x (ext (planeMap (D.gj 2)))<=2*ord x (ext (rationalOdd (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1<=ord x (ext (udN D)):=by
  rw[udN,map_div₀,ord_div x (en70 cn) (en70 Mn),
   map_mul,map_mul,ord_mul x (en70 (nz _ D.ucc)) (en70 (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:rationalDerivative (ext (udN D))=(ext (rationalOdd (udN D)))^2:=by
  rw[uh8,<-map_pow];rfl
 have up:=ugV x (en70 bn') (e.symm ▸ pow_ne_zero 2 (en70 On))
 rw[e,ord_pow x (en70 On)] at up
 have ev:=even70 x On od
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
namespace Data
variable (d:Data)
theorem apLink75 {g D c:E} (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k) :
    rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R) /\
    rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P:=by
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply sqeq
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[ck,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,ugO D,ugO d.Q,ugO (g*d.R^2),ugO g,uhJ,qd,gd,fl]
  ring
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 rw[ugO] at fr
 rw[ugO,ugO d.a d.R]
 linear_combination d.a*fr-(d.a*d.P*rationalDerivative d.R)*CharTwo.two_eq_zero (R:=E)
def Strong75 (a k v r q i l:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 (2*f<=k+4/\f<=1+q) /\
 (i=1->v< -4-> -2<=v+f)/\(l=1->0<f-> -3<=v+f)
end Data
theorem disjoint75 (D:ubN) (x:L):ucY D x=0\/uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain ⟨i,hi,ei⟩:=Finset.mem_map.mp l
  obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp z
  have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ei.trans ej.symm))
  have il:D.k i<2:=(Finset.mem_filter.mp hi).2
  have jj:D.k j=3:=(Finset.mem_filter.mp hj).2
  rw[eq] at il
  omega
 exact .inl (if_neg l)

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

theorem apRightDerivativeCap77 (d:Data) {c:E}
    (hc:c^2=d.k) (dn:rationalDerivative (c*d.R)≠0) :
    2*spatialDegree (rationalDerivative (c*d.R))≤spatialDegree d.k+2*spatialDegree d.R-2 := by
  have cn:c≠0 := fun z=>d.kn (by rw [←hc,z,zero_pow (by decide : (2:ℕ)≠0)])
  have h:=ujh (c*d.R) dn
  rw [uc8 cn d.rn] at h
  have eq:=congrArg spatialDegree hc
  rw [udA cn] at eq
  clear * - h eq
  omega

theorem apLeftQuotient77 (d:Data) {e:E} (he:e^2=d.Q*d.o) :
    (e/d.o)^2=d.Q/d.o ∧ rationalDerivative e=d.o*rationalDerivative (e/d.o) := by
  constructor
  ·rw [div_pow,he,pow_two]
   field_simp [d.onz]
  ·rw [uv7 _ _ d.onz,d.od,mul_zero,add_zero]
   field_simp [d.onz]

theorem apSourceDerivative77 (d:Data) {b:E}
    (lam : d.lam=planeMap (C (Ndom.coeff 1)))
    (h:d.Q^2=d.lam*b+(planeMap Ndom)*d.o^2) :
    rationalDerivative b=d.o^2 := by
  have e:=congrArg rationalDerivative h
  rw [uhJ,ufR,ugO d.lam,lam,ufU,derivative_C,map_zero,zero_mul,zero_add,
    ugO,ufU,ue4.1,uhJ,mul_zero,add_zero,←mul_add] at e
  have neg := (mul_eq_zero.mp e.symm).resolve_left (lam ▸ d.ln)
  exact (eq_neg_of_add_eq_zero_left neg).trans (CharTwo.neg_eq _)

theorem apSourceDegree77 (d:Data) {b:E}
    (lam : d.lam=planeMap (C (Ndom.coeff 1)))
    (h:d.Q^2=d.lam*b+(planeMap Ndom)*d.o^2) :
    2*spatialDegree d.o+1≤spatialDegree b := by
  have bd:=d.apSourceDerivative77 lam h
  have dn:rationalDerivative b≠0:= by rw[bd];exact pow_ne_zero _ d.onz
  have h:=ujh b dn
  rw [bd,udA d.onz] at h
  omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
end
section
set_option linter.all false
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
def APCutBoth77 : Prop :=
  ∀ {zbool_eat zctr zes zfo zg0 zhA zhAc zhV zhap zhcr zhe zhgd zhk zho zhpr zhrd zp__1 zp__10 zp__2 zp__3 zp__7 zp__8 zpd zrat zsiteM:ℤ}
    (h0:(((2*zhA)+zp__7)≥0))
    (h8:(((2*zhk)+(2*zp__1))≥0))
    (h9:(((2*zhpr)+((-1)*zp__10)+(3*zp__1)+((-4)*zp__3))≥0))
    (h10:((zp__3≤0)∨(((2*zhk)+(3*zp__1))≥4)))
    (h11:(((2*zhA)+zp__7+(4*zhV)+((-1)*zp__2)+(8*zp__1)+((-8)*zp__3))≥0))
    (h12:(((2*zhA)+(2*zp__1)+((-2)*zp__8))≥0))
    (h13:(((2*zhV)+(4*zp__1)+((-4)*zp__3)+zp__8)≥0))
    (h17:(((2*zhA)+zp__7+(2*zp__10)+zp__8)≥0))
    (h18:((zp__8≤0)∨((((-2)*zhA)+((-1)*zp__7)+((-2)*zp__10)+((-1)*zp__8))≥0)))
    (h19:((zp__10≥0)∨(zp__2≤0)∨((((-2)*zhA)+((-1)*zp__7))≥0)∨(((2*zhA)+zp__7)≥2)∨(zhV≤(-3))∨(zhV≥(-1))))
    (h22:(zhe≥0))
    (h26:(zp__7≤1))
    (h37:(((((-2)*zho)+((-2)*zhk)+(2*zhV)+((-2)*zp__10))≥0)∨((((-2)*zhe)+(2*zhk)+((-4)*zhpr)+(2*zp__10)+(2*zhV))≥0)))
    (h39:((((2*zhe)+((-2)*zhk)+(4*zhpr)+((-2)*zp__10)+((-2)*zhV))≥0)∨(((2*zhe)+((-2)*zho)+((-4)*zhk)+(4*zhpr)+((-4)*zp__10))≥0)))
    (h40:((((2*zhe)+((-4)*zhk)+(2*zhV))≥0)∨((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+((-2)*zhk)+(2*zhV)+((-4)*zp__10))≥0)))
    (h41:(((((-2)*zhe)+(4*zhk)+((-2)*zhV))≥0)∨((((-4)*zhA)+((-2)*zp__7)+(2*zhk)+((-4)*zp__10))≥0)))
    (h52:(zrat≤1))
    (h54:((zrat=zsiteM)∨(((2*zp__10)+((-2)*zhpr)+(2*zhk))≤0)))
    (h56:(zes≥0))
    (h57:(zes≤(zsiteM+((-1)*zp__1)+((-1)*zp__3))))
    (h61:(zfo≥0))
    (h63:(zfo≤(1+(4*zho))))
    (h64:((¬((zsiteM=1)∧(zp__1=0)))∨(zfo≥((2*zhA)+zp__7+(2*zp__3)))))
    (h70:(zg0≥0))
    (h77:(((zpd=((2*zhe)+zctr))∧(zpd≤((2*zhe)+zctr))∧(zpd≤((2*zhA)+zp__7+zsiteM+(2*zp__10))))∨((zpd=((2*zhA)+zp__7+zsiteM+(2*zp__10)))∧(zpd≤((2*zhe)+zctr))∧(zpd≤((2*zhA)+zp__7+zsiteM+(2*zp__10))))∨((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(2*zp__10)))∧(((2*zhe)+zctr)≤zpd)∧(((2*zhe)+zctr)≤((2*zhA)+zp__7+zsiteM+(2*zp__10))))))
    (h78:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))∧(((4*zhA)+(2*zp__7)+(4*zhrd))≤(zfo+zsiteM+(2*zpd)))∧(((2*zhA)+zp__7+(4*zhrd))≤(zg0+(4*zhe))))∨((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))∧(((4*zhA)+(2*zp__7)+(4*zhrd))≤(zfo+zsiteM+(2*zpd)))∧(((2*zhA)+zp__7+(4*zhrd))≤(zg0+(4*zhe))))∨(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))∧((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))≤(4*zhrd))∧((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))≤(zg0+(4*zhe))))))
    (h79:((((2*zpd)=((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhk)+(2*zsiteM))))∨(((2*zpd)=((2*zhk)+(2*zsiteM)))∧((2*zpd)≤((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhk)+(2*zsiteM))))∨((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))∧(((2*zhe)+(2*zhrd))≤(2*zpd))∧(((2*zhe)+(2*zhrd))≤((2*zhk)+(2*zsiteM))))))
    (h103:(zhAc≥0))
    (h107:(((zbool_eat≤0)∧((2*zhAc)≥((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))∧((¬(((zp__7+zctr)%2)=1))∨((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))∨((¬(zbool_eat≤0))∧(((zp__7+zctr)%2)=0))))
    (h112:(((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))≥((2*zhA)+zp__7+zp__10+((-1)*((zp__7+zp__10)%2))))∧((¬(((zp__7+zp__10)%2)=1))∨((2*(((2*zhap)+(2*zp__10)+((-2)*zhpr))/2))=((-1)+(2*zhA)+zp__7+zp__10)))))
    (h115:(((2*zhcr)≥(zhk+zp__10+((-1)*((zhk+zp__10)%2))))∧((¬(((zhk+zp__10)%2)=1))∨((2*zhcr)=((-1)+zhk+zp__10)))))
    (h117:(((2*zhgd)≥((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))∧((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))∨((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
    (h118:(((2*zhgd)≥((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk)+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2))))∧((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zp__10)%2)=1))∨((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+zp__10+(2*zhk))))))
    (h119:((((2*zhcr)=((2*zhap)+(4*zp__10)+((-2)*zhpr)))∧((2*zhcr)≤((2*zho)+(2*zhgd)+(2*zp__10)))∧((2*zhcr)≤((2*zhap)+(4*zp__10)+((-2)*zhpr))))∨(((2*zhcr)=((2*zho)+(2*zhgd)+(2*zp__10)))∧((2*zhcr)≤((2*zho)+(2*zhgd)+(2*zp__10)))∧((2*zhcr)≤((2*zhap)+(4*zp__10)+((-2)*zhpr))))∨((((2*zho)+(2*zhgd)+((-2)*zp__10))=((2*zhap)+((-2)*zhpr)))∧(((2*zho)+(2*zhgd)+(2*zp__10))≤(2*zhcr))∧(((2*zho)+(2*zhgd)+((-2)*zp__10))≤((2*zhap)+((-2)*zhpr))))))
    (marks:(zp__2=0∧zp__1=0∧zp__3=0)∨(zp__2=0∧zp__1=1∧zp__3=0)∨
      (zp__2=1∧zp__1=1∧zp__3=0)∨(zp__2=0∧zp__1=0∧zp__3=1)),
  0≤((23477270*zhA)+(270439764*zho)+(105510478*zhV)+(525113542*zhpr)+((-532996539)*zp__10)+((-212329671)*zp__2)+(999999996*zp__1)+((-902936986)*zp__3)+((-270439764)*zhk)+(270439764*zhgd)+(9458*zes)+(270439768*zhcr))
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
set_option linter.all false
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
set_option maxHeartbeats 6500000
theorem apCutBoth77 : APCutBoth77 := by
  unfold APCutBoth77
  intro zbool_eat zctr zes zfo zg0 zhA zhAc zhV zhap zhcr zhe zhgd zhk zho zhpr zhrd zp__1 zp__10 zp__2 zp__3 zp__7 zp__8 zpd zrat zsiteM h0 h8 h9 h10 h11 h12 h13 h17 h18 h19 h22 h26 h37 h39 h40 h41 h52 h54 h56 h57 h61 h63 h64 h70 h77 h78 h79 h103 h107 h112 h115 h117 h118 h119 mk
  rcases mk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have row := SquareAPCompactx2both0.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zp__10:=zp__10) (zhk:=zhk) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zrat:=zrat) (zsiteM:=zsiteM) (zes:=zes) (zfo:=zfo) (zg0:=zg0) (zpd:=zpd) (zctr:=zctr) (zhrd:=zhrd) (zhAc:=zhAc) (zbool_eat:=zbool_eat) (zhap:=zhap) (zhcr:=zhcr) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h8; omega)
      (by clear * - h11; omega)
      (by clear * - h12; omega)
      (by clear * - h13; omega)
      (by clear * - h17; omega)
      (by clear * - h18; omega)
      (by clear * - h22; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h39; omega)
      (by clear * - h40; omega)
      (by clear * - h41; omega)
      (by clear * - h52; omega)
      (by clear * - h54; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h61; omega)
      (by clear * - h63; omega)
      (by clear * - h70; omega)
      (by clear * - h77; omega)
      (by clear * - h78; omega)
      (by clear * - h79; omega)
      (by clear * - h103; omega)
      (by clear * - h107; omega)
      (by clear * - h112; omega)
      (by clear * - h115; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
      (by clear * - h119; omega)
    linarith only [row]
  · have row := SquareAPCompactx2both1.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zp__10:=zp__10) (zhk:=zhk) (zhV:=zhV) (zho:=zho) (zhe:=zhe) (zes:=zes) (zfo:=zfo) (zhap:=zhap) (zhcr:=zhcr) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h8; omega)
      (by clear * - h11; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h40; omega)
      (by clear * - h56; omega)
      (by clear * - h61; omega)
      (by clear * - h63; omega)
      (by clear * - h112; omega)
      (by clear * - h115; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
      (by clear * - h119; omega)
    linarith only [row]
  · have row := SquareAPCompactx2both2.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zp__10:=zp__10) (zhk:=zhk) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zrat:=zrat) (zsiteM:=zsiteM) (zes:=zes) (zfo:=zfo) (zg0:=zg0) (zpd:=zpd) (zctr:=zctr) (zhrd:=zhrd) (zhap:=zhap) (zhcr:=zhcr) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h8; omega)
      (by clear * - h11; omega)
      (by clear * - h12; omega)
      (by clear * - h13; omega)
      (by clear * - h17; omega)
      (by clear * - h18; omega)
      (by clear * - h19; omega)
      (by clear * - h22; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h39; omega)
      (by clear * - h40; omega)
      (by clear * - h41; omega)
      (by clear * - h52; omega)
      (by clear * - h54; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h61; omega)
      (by clear * - h63; omega)
      (by clear * - h70; omega)
      (by clear * - h78; omega)
      (by clear * - h79; omega)
      (by clear * - h112; omega)
      (by clear * - h115; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
      (by clear * - h119; omega)
    linarith only [row]
  · have row := SquareAPCompactx2both3.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zp__10:=zp__10) (zhk:=zhk) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zrat:=zrat) (zsiteM:=zsiteM) (zes:=zes) (zfo:=zfo) (zg0:=zg0) (zpd:=zpd) (zctr:=zctr) (zhrd:=zhrd) (zhAc:=zhAc) (zbool_eat:=zbool_eat) (zhap:=zhap) (zhcr:=zhcr) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h10; omega)
      (by clear * - h11; omega)
      (by clear * - h12; omega)
      (by clear * - h17; omega)
      (by clear * - h22; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h40; omega)
      (by clear * - h52; omega)
      (by clear * - h54; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h61; omega)
      (by clear * - h63; omega)
      (by clear * - h64; omega)
      (by clear * - h112; omega)
      (by clear * - h115; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
      (by clear * - h119; omega)
    linarith only [row]
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "G" => FractionRing L[X]
local notation "ext" => (extend (algebraMap K L))

def tri77 (a b c : ℤ) : Prop :=
  (a=b ∧ a≤a ∧ a≤b ∧ a≤c) ∨
  (a=c ∧ a≤a ∧ a≤b ∧ a≤c) ∨
  (b=c ∧ b≤a ∧ b≤b ∧ b≤c)

theorem tri_of_min77 (a b c : ℤ)
    (h : min a b ≤ c ∧ min a c ≤ b ∧ min b c ≤ a) : tri77 a b c := by
  unfold tri77
  omega

theorem tri_ord77 (x : L) {a b c : G} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0)
    (e : a+b=c) : tri77 (ord x a) (ord x b) (ord x c) :=
  tri_of_min77 _ _ _ (u44 x an bn cn e)

theorem tri_ne77 {a b c : ℤ} (h : tri77 a b c) (lt : b < a) : c = b := by
  unfold tri77 at h
  omega

theorem derivOrd77 (x : L) {y : E} (yn : y ≠ 0) (dn : rationalDerivative y ≠ 0) :
    (2 * (Data.atX x (rationalDerivative y) / 2) ≥ Data.atX x y - Data.atX x y % 2) ∧
    (Data.atX x y % 2 = 1 → 2 * (Data.atX x (rationalDerivative y) / 2) = Data.atX x y - 1) := by
  unfold Data.atX
  have dz : rationalDerivative (rationalDerivative y) = 0 := by
    change rationalDerivative ((rationalOdd y)^2) = 0
    exact uhJ _
  have ev := even70 x dn dz
  have dn' : rationalDerivative (ext y) ≠ 0 := by rw [uh8]; exact en70 dn
  have lo := ugV x (en70 yn) dn'
  rw [uh8] at lo
  constructor
  ·clear * - ev lo
   omega
  intro h
  have eq := (uq2 x (en70 yn) h).2
  rw [uh8] at eq
  clear * - eq ev
  omega

theorem plucker77 {D : ubN} (p q r : K[X])
    (pd : p^2 = (D.gj 2 * D.gj 0).derivative)
    (qd : q^2 = (D.gj 2 * D.gj 1).derivative)
    (rd : r^2 = (D.gj 1 * D.gj 0).derivative) :
    D.gj 2*r^2 + D.gj 1*p^2 = D.gj 0*q^2 := by
  rw [pd,qd,rd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination
    (D.gj 2 * D.gj 1 * (D.gj 0).derivative) * CharTwo.two_eq_zero (R:=K[X])

theorem rflat77 {p q r : K[X]} {d : Data}
    (qEq : d.Q = planeMap q) (qn : q ≠ 0) (qd : rationalDerivative d.Q = 0)
    (kd : rationalDerivative d.k = 0) (kEq : d.k = udG p q r) :
    rationalDerivative (planeMap r) = 0 := by
  have eq : (planeMap Ndom)^2*d.k = (planeMap p)^2+planeMap q*planeMap r := by
    rw [kEq,udG,mul_comm,div_mul_cancel₀ _ (pow_ne_zero 2 Mn)]
  have h := congrArg rationalDerivative eq
  rw [ugO,uhJ,kd,zero_mul,mul_zero,zero_add,ufR,uhJ,ugO,←qEq,qd,zero_mul,zero_add,zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by rw [qEq]; exact nz _ qn)


theorem rawOrdPair77 {D : ubN} (d : Data) (x : L) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (rf : rationalDerivative (planeMap r) = 0) :
    ∃ pd rd : ℤ, rd%2=0 ∧
      tri77 (Data.atX x d.a+2*rd) (Data.atX x (planeMap (D.gj 1))+2*pd)
        (Data.atX x (planeMap (D.gj 0))+2*Data.atX x d.Q) ∧
      tri77 (2*pd) (Data.atX x d.Q+rd) (Data.atX x d.k+2*Data.atX x (planeMap Ndom)) := by
  let A := Data.atX x d.a
  let B := Data.atX x (planeMap (D.gj 1))
  let C := Data.atX x (planeMap (D.gj 0))
  let Q := Data.atX x d.Q
  let Kd := Data.atX x d.k
  let M := Data.atX x (planeMap Ndom)
  change ∃ pd rd : ℤ, rd%2=0 ∧ tri77 (A+2*rd) (B+2*pd) (C+2*Q) ∧
    tri77 (2*pd) (Q+rd) (Kd+2*M)
  have pl : (ext d.a)*(ext (planeMap r))^2 +
      ext (planeMap (D.gj 1))*(ext (planeMap p))^2 =
      ext (planeMap (D.gj 0))*(ext d.Q)^2 := by
    simpa only [ad,qd,map_add,map_mul,map_pow] using congrArg (fun s : K[X] => ext (planeMap s))
      (plucker77 p q r p2 q2 r2)
  have krel : (ext (planeMap p))^2+(ext d.Q)*(ext (planeMap r)) =
      (ext d.k)*(ext (planeMap Ndom))^2 := by
    have h : (planeMap p)^2+d.Q*planeMap r=d.k*(planeMap Ndom)^2 := by
      rw [qd,kd,udG,div_mul_cancel₀ _ (pow_ne_zero 2 Mn)]
    simpa only [map_add,map_mul,map_pow] using congrArg ext h
  have bN := en70 (nz _ bn)
  have cN : ext (planeMap (D.gj 0)) ≠ 0 := by
    apply en70
    apply nz
    intro z
    have p0 : p=0 := by rw[z,mul_zero,derivative_zero,sq_eq_zero_iff] at p2; exact p2
    have r0 : r=0 := by rw[z,mul_zero,derivative_zero,sq_eq_zero_iff] at r2; exact r2
    apply d.kn
    rw [kd,udG,p0,r0,map_zero,zero_pow (by decide),mul_zero,zero_add,zero_div]
  have kn2 := mul_ne_zero (en70 d.kn) (pow_ne_zero 2 (en70 Mn))
  have oK : ord x (ext d.k * (ext (planeMap Ndom))^2) = Kd+2*M := by
    rw [ord_mul x (en70 d.kn) (pow_ne_zero 2 (en70 Mn)), ord_pow x (en70 Mn)]
    rfl
  have oC : ord x (ext (planeMap (D.gj 0)) * (ext d.Q)^2) = C+2*Q := by
    rw [ord_mul x cN (pow_ne_zero 2 (en70 d.qn)),ord_pow x (en70 d.qn)]
    rfl
  have qN := en70 d.qn
  have an := en70 d.an
  by_cases Pz:p=0
  ·have rN : r≠0 := by
     intro z
     apply kn2
     rw [←krel,Pz,z,map_zero,map_zero,zero_pow (by decide),mul_zero,zero_add]
   have rN' := en70 (nz _ rN)
   let R := Data.atX x (planeMap r)
   have eve : R%2=0 := even70 x (nz _ rN) rf
   simp only [Pz,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,zero_add] at pl krel
   have e₁:=congrArg (ord x) pl
   have e₂:=congrArg (ord x) krel
   rw [oC,ord_mul x an (pow_ne_zero 2 rN'),ord_pow x rN'] at e₁
   rw [oK,ord_mul x qN rN'] at e₂
   change A+2*R=C+2*Q at e₁
   change Q+R=Kd+2*M at e₂
   refine ⟨max 0 (max (A+2*R-B) (Q+R)), R, eve, ?_,?_⟩ <;>
     unfold tri77 <;> clear * - e₁ e₂ <;> omega
  have pN := en70 (nz _ Pz)
  let P := Data.atX x (planeMap p)
  by_cases Rz:r=0
  ·rw [Rz,map_zero,map_zero,zero_pow (by decide),mul_zero,zero_add] at pl
   rw [Rz,map_zero,map_zero,mul_zero,add_zero] at krel
   have e₁:=congrArg (ord x) pl
   have e₂:=congrArg (ord x) krel
   rw [oC,ord_mul x bN (pow_ne_zero 2 pN),ord_pow x pN] at e₁
   rw [oK,ord_pow x pN] at e₂
   change B+2*P=C+2*Q at e₁
   change 2*P=Kd+2*M at e₂
   refine ⟨P, 2*max 0 (max (B+2*P-A) (2*P-Q)), by omega, ?_,?_⟩ <;>
     unfold tri77 <;> clear * - e₁ e₂ <;> omega
  have rN := en70 (nz _ Rz)
  let R := Data.atX x (planeMap r)
  have pT := tri_ord77 x (mul_ne_zero an (pow_ne_zero 2 rN))
    (mul_ne_zero bN (pow_ne_zero 2 pN)) (mul_ne_zero cN (pow_ne_zero 2 qN)) pl
  rw [oC,ord_mul x an (pow_ne_zero 2 rN),ord_mul x bN (pow_ne_zero 2 pN),
    ord_pow x rN,ord_pow x pN] at pT
  have kT := tri_ord77 x (pow_ne_zero 2 pN) (mul_ne_zero qN rN) kn2 krel
  rw [oK,ord_pow x pN,ord_mul x qN rN] at kT
  exact ⟨P,R,even70 x (nz _ Rz) rf,pT,kT⟩

theorem sourceRatOrder77 {D : ubN} (d : Data) (x : L) (q : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (bn : D.gj 1 ≠ 0)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) :
    ∃ rat M fo : ℤ, M=Data.atX x (planeMap Ndom) ∧ rat ≤ 1 ∧
      (0 < Data.atX x d.R - Data.atX x d.P + Data.atX x d.k → rat = M) ∧
      (M + 2*Data.atX x d.o < 2*Data.atX x d.Q → fo = M+2*Data.atX x d.o) ∧
      Data.atX x (planeMap (D.gj 1)) = fo+M-Data.atX x d.a := by
  let ratio := d.R / d.T
  let ratioSum := ratio^4 + planeMap Ndom
  let M := Data.atX x (planeMap Ndom)
  let b := udN D
  let fo := Data.atX x b
  let lam := planeMap (C (Ndom.coeff 1))
  have ln : lam ≠ 0 := nz _ (C_ne_zero.mpr ue4.2.1)
  have yn : ratio ≠ 0 := div_ne_zero d.rn d.tn
  have bn' : b ≠ 0 := by
    unfold b udN
    exact div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
  have der : rationalDerivative ratioSum = lam := by
    unfold ratioSum
    rw [ufR, show ratio^4=(ratio^2)^2 by ring, uhJ, ufU, ue4.1, zero_add]
  have un : ratioSum ≠ 0 := by
    intro z
    rw [z,umm] at der
    exact ln der.symm
  have lb := ugV x (en70 un) (by rw [uh8,der]; exact en70 ln)
  rw [uh8,der,show ord x (ext lam)=0 from uiZ x _] at lb
  have M01 : 0 ≤ M ∧ M ≤ 1 := by
    by_cases hin:∃ i, x=(algebraMap K L) (BinaryIRSProfile.domain i)
    ·have e:=ulo x hin
     unfold M Data.atX
     rw [e]
     norm_num
    ·have e:=usX x hin
     unfold M Data.atX
     rw [e]
     norm_num
  have ratioOrder : Data.atX x ratio = Data.atX x d.R - Data.atX x d.P + Data.atX x d.k := by
    rw [d.atP]
    unfold ratio Data.atX
    rw [map_div₀,ord_div x (en70 d.rn) (en70 d.tn)]
    ring
  have S : (ext lam) * (ext b) + (ext (planeMap Ndom))*(ext d.o)^2 = (ext d.Q)^2 := by
    simpa only [b,lam,qd,od,map_add,map_mul,map_pow] using congrArg ext (uAit q q2).symm
  have F : (ext d.a)*(ext (planeMap (D.gj 1))) = (ext (planeMap Ndom))*(ext b) := by
    have h : planeMap (D.gj 2)*planeMap (D.gj 1) = (planeMap Ndom)*b := by
      change _ = (planeMap Ndom)*udN D
      rw [udN,mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
    simpa only [ad,map_mul] using congrArg ext h
  have foEq := congrArg (ord x) F
  rw [ord_mul x (en70 d.an) (en70 (nz _ bn)),ord_mul x (en70 Mn) (en70 bn')] at foEq
  refine ⟨Data.atX x ratioSum,M,fo,rfl,?_,?_,?_,?_⟩
  ·unfold Data.atX
   clear * - lb
   omega
  ·intro pos
   have uEq : (ext ratio)^4 + ext (planeMap Ndom)=ext ratioSum := by simp only [ratioSum,map_add,map_pow]
   have tri:=tri_ord77 x (pow_ne_zero 4 (en70 yn)) (en70 Mn) (en70 un) uEq
   rw [ord_pow x (en70 yn)] at tri
   change tri77 (4*Data.atX x ratio) M (Data.atX x ratioSum) at tri
   rw [ratioOrder] at tri
   unfold tri77 at tri
   clear * - tri M01 pos
   omega
  ·intro pos
   have tri:=tri_ord77 x (mul_ne_zero (en70 ln) (en70 bn'))
     (mul_ne_zero (en70 Mn) (pow_ne_zero 2 (en70 d.onz))) (pow_ne_zero 2 (en70 d.qn)) S
   rw [ord_mul x (en70 ln) (en70 bn'),ord_mul x (en70 Mn) (pow_ne_zero 2 (en70 d.onz)),
     ord_pow x (en70 d.onz),ord_pow x (en70 d.qn),show ord x (ext lam)=0 from uiZ x _,zero_add] at tri
   change tri77 fo (M+2*Data.atX x d.o) (2*Data.atX x d.Q) at tri
   unfold tri77 at tri
   clear * - tri M01 pos
   omega
  ·change Data.atX x d.a+Data.atX x (planeMap (D.gj 1))=M+fo at foEq
   clear * - foEq
   omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
set_option linter.all false
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
def APCutRightZero77 : Prop :=
  ∀ {zbool_eat zctr zes zfo zg0 zhA zhAc zhR zhV zhe zhgd zhk zho zhpr zhrd zp__1 zp__2 zp__3 zp__7 zp__8 zpd zsiteM:ℤ}
    (h0:(((2*zhA)+zp__7)≥0))
    (h8:(((2*zhk)+(2*zp__1))≥0))
    (h9:(((2*zhpr)+((-2)*zhR)+zhk+(3*zp__1)+((-4)*zp__3))≥0))
    (h11:(((2*zhA)+zp__7+(4*zhV)+((-1)*zp__2)+(8*zp__1)+((-8)*zp__3))≥0))
    (h13:(((2*zhV)+(4*zp__1)+((-4)*zp__3)+zp__8)≥0))
    (h14:(((2*zhk)+((-2)*zp__8))≥(-4)))
    (h22:(zhe≥0))
    (h23:(zho≥0))
    (h24:((((-2)*zhA)+((-1)*zp__7)+(4*zho))≥(-2)))
    (h25:(zp__7≥0))
    (h26:(zp__7≤1))
    (h37:(((((-2)*zho)+(2*zhV)+((-4)*zhR))≥0)∨((((-2)*zhe)+((-4)*zhpr)+(4*zhR)+(2*zhV))≥0)))
    (h39:((((2*zhe)+(4*zhpr)+((-4)*zhR)+((-2)*zhV))≥0)∨(((2*zhe)+((-2)*zho)+(4*zhpr)+((-8)*zhR))≥0)))
    (h40:((((2*zhe)+((-4)*zhk)+(2*zhV))≥0)∨((((-4)*zhA)+((-2)*zp__7)+(2*zhe)+(2*zhk)+(2*zhV)+((-8)*zhR))≥0)))
    (h41:(((((-2)*zhe)+(4*zhk)+((-2)*zhV))≥0)∨((((-4)*zhA)+((-2)*zp__7)+(6*zhk)+((-8)*zhR))≥0)))
    (h56:(zes≥0))
    (h57:(zes≤(zsiteM+((-1)*zp__1)+((-1)*zp__3))))
    (h60:(zsiteM≤1))
    (h62:(zfo≥((2*zhA)+zp__7+((-1)*zsiteM))))
    (h63:(zfo≤(1+(4*zho))))
    (h64:((¬((zsiteM=1)∧(zp__1=0)))∨(zfo≥((2*zhA)+zp__7+(2*zp__3)))))
    (h65:((zfo=(4*zhe))∨((zsiteM+(4*zho))≤(4*zhe))))
    (h66:(((4*zhe)≤(zsiteM+(4*zho)))∨(zfo=(zsiteM+(4*zho)))))
    (h70:(zg0≥0))
    (h72:(zhrd≥0))
    (h77:(((zpd=((2*zhe)+zctr))∧(zpd≤((2*zhe)+zctr))∧(zpd≤((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))∨((zpd=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))∧(zpd≤((2*zhe)+zctr))∧(zpd≤((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))∨((((2*zhe)+zctr)=((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk)))∧(((2*zhe)+zctr)≤zpd)∧(((2*zhe)+zctr)≤((2*zhA)+zp__7+zsiteM+(4*zhR)+((-2)*zhk))))))
    (h78:(((((4*zhA)+(2*zp__7)+(4*zhrd))=(zfo+zsiteM+(2*zpd)))∧(((4*zhA)+(2*zp__7)+(4*zhrd))≤(zfo+zsiteM+(2*zpd)))∧(((2*zhA)+zp__7+(4*zhrd))≤(zg0+(4*zhe))))∨((((2*zhA)+zp__7+(4*zhrd))=(zg0+(4*zhe)))∧(((4*zhA)+(2*zp__7)+(4*zhrd))≤(zfo+zsiteM+(2*zpd)))∧(((2*zhA)+zp__7+(4*zhrd))≤(zg0+(4*zhe))))∨(((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))=(zg0+(4*zhe)))∧((zfo+zsiteM+((-4)*zhA)+((-2)*zp__7)+(2*zpd))≤(4*zhrd))∧((zfo+zsiteM+((-2)*zhA)+((-1)*zp__7)+(2*zpd))≤(zg0+(4*zhe))))))
    (h79:((((2*zpd)=((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhk)+(2*zsiteM))))∨(((2*zpd)=((2*zhk)+(2*zsiteM)))∧((2*zpd)≤((2*zhe)+(2*zhrd)))∧((2*zpd)≤((2*zhk)+(2*zsiteM))))∨((((2*zhe)+(2*zhrd))=((2*zhk)+(2*zsiteM)))∧(((2*zhe)+(2*zhrd))≤(2*zpd))∧(((2*zhe)+(2*zhrd))≤((2*zhk)+(2*zsiteM))))))
    (h102:(((4*zhrd)+zctr)≥0))
    (h103:(zhAc≥0))
    (h107:(((zbool_eat≤0)∧((2*zhAc)≥((2*zhA)+zp__7+zctr+((-1)*((zp__7+zctr)%2))))∧((¬(((zp__7+zctr)%2)=1))∨((2*zhAc)=((-1)+(2*zhA)+zp__7+zctr))))∨((¬(zbool_eat≤0))∧(((zp__7+zctr)%2)=0))))
    (h111:(((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))≥((2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk+((-1)*((zp__7+zhk)%2))))∧((¬(((zp__7+zhk)%2)=1))∨((2*(((2*zho)+(2*zhgd)+(2*zhpr)+((-4)*zhR)+(2*zhk))/2))=((-1)+(2*zhA)+zp__7+(2*zhpr)+((-2)*zhR)+zhk)))))
    (h112:(((2*(((2*zho)+(2*zhgd))/2))≥((2*zhA)+zp__7+(2*zhR)+((-1)*zhk)+((-1)*((zp__7+zhk)%2))))∧((¬(((zp__7+zhk)%2)=1))∨((2*(((2*zho)+(2*zhgd))/2))=((-1)+(2*zhA)+zp__7+(2*zhR)+((-1)*zhk))))))
    (h117:(((2*zhgd)≥((((2*zhe)+((-2)*zho))/2)+((-1)*((((2*zhe)+((-2)*zho))/2)%2))))∧((¬(((((2*zhe)+((-2)*zho))/2)%2)=1))∨((2*zhgd)=((-1)+(((2*zhe)+((-2)*zho))/2))))))
    (h118:(((2*zhgd)≥((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk+((-1)*(((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2))))∧((¬((((((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+zhk)%2)=1))∨((2*zhgd)=((-1)+(((2*zhV)+((-2)*zhk)+((-2)*zho))/2)+((-2)*zhpr)+(2*zhR)+zhk)))))
    (marks:(zp__2=0∧zp__1=0∧zp__3=0)∨(zp__2=0∧zp__1=1∧zp__3=0)∨
      (zp__2=1∧zp__1=1∧zp__3=0)∨(zp__2=0∧zp__1=0∧zp__3=1)),
  0≤((6929832*zhA)+(259100646*zho)+(262855212*zhV)+(330655408*zhpr)+((-515304830)*zhR)+(128102095*zhk)+((-168189059)*zp__2)+(999999996*zp__1)+((-963890220)*zp__3)+(259100646*zhgd)+(4040*zes))
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 6500000
theorem apBothLogic77 (cut:APCutBoth77) (a ho P V R k Q ap cr G M fo B C0 W ex F i l j rat pd rd Ac flag Cc:ℤ)
  (marks:(i=0∧l=0∧j=0)∨(i=0∧l=1∧j=0)∨(i=1∧l=1∧j=0)∨(i=0∧l=0∧j=1))
  (hA:0≤a)
  (hk:-2*l≤k)
  (kpar:k%2=0)
  (payP:4*j-3*l≤P)
  (pR:(P+R)%2=0)
  (payK:j≤0∨4-3*l≤k)
  (payV:i+8*j≤2*V+8*l+a)
  (vpar:V%2=0)
  (fj:2*F≤a-a%2+2*l)
  (payF:4*j-4*l≤V+F)
  (poleL:0≤a+2*R+F)
  (poleR:F≤0∨0≤ -a-2*R-F)
  (reg:i=1→a=1→V= -4→0≤R)
  (i01:i=0∨i=1)
  (q0:0≤Q)
  (u1:min (ho+2*R) (Q+2*(P-k))≤V-k)
  (opar:ho%2=0)
  (qpar:Q%2=0)
  (u3:min (V-k) (ho+2*R)≤Q+2*(P-k))
  (v1:min k (2*a+4*R)≤Q+(V-k))
  (v2:min (Q+(V-k)) (2*a+4*R)≤k)
  (rat1:rat≤1)
  (ratM:rat=M∨2*(R-P+k)≤0)
  (ex0:0≤ex)
  (ex1:ex≤M-l-j)
  (fo0:0≤fo)
  (fo1:fo≤2*ho+1)
  (b1:M=1→l=0→1+2*j≤B)
  (fo_eq:B=fo+M-a)
  (c0:0≤C0)
  (tPl:tri77 pd (Q+W) (a+M+2*R))
  (tF:tri77 (a+2*rd) (B+2*pd) (C0+2*Q))
  (rdpar:rd%2=0)
  (tK:tri77 (2*pd) (Q+rd) (k+2*M))
  (Ac0:0≤Ac)
  (As':(flag≤0 ∧ 2*(Ac/2)≥a+W-(a+W)%2 ∧ ((a+W)%2≠1∨2*(Ac/2)=a+W-1))∨(¬(flag≤0) ∧ (a+W)%2=0))
  (Acpar:Ac%2=0)
  (dAR:2*((ap+R-P)/2)≥a+R-(a+R)%2 ∧ ((a+R)%2=1→2*((ap+R-P)/2)=a+R-1))
  (Gpar:G%2=0)
  (apar:ap%2=0)
  (cOrd:2*(cr/2)≥Cc+R-(Cc+R)%2 ∧ ((Cc+R)%2=1→2*(cr/2)=Cc+R-1))
  (cPar:cr%2=0)
  (sc:2*Cc=k)
  (dU:2*(G/2)≥(Q-ho)/2-((Q-ho)/2)%2 ∧ (((Q-ho)/2)%2=1→2*(G/2)=(Q-ho)/2-1))
  (dJ:2*(G/2)≥((V-k-ho)/2-P+k)-((V-k-ho)/2-P+k)%2 ∧ (((V-k-ho)/2-P+k)%2=1→2*(G/2)=((V-k-ho)/2-P+k)-1))
  (cTri:tri77 cr (ho+G+2*R) (ap+3*R-P))
  : 0≤23477270*(a-a%2)+270439764*ho+105510478*V+525113542*P-540879536*R-424659342*i+1999999992*l-1805873972*j-270439764*k+270439764*(G)+18916*ex+270439768*cr := by
  unfold tri77 at tPl tF tK cTri
  have row : 0≤((23477270*(a/2))+(270439764*(ho/2))+(105510478*(V/2))+(525113542*((P+R)/2))+((-532996539)*R)+((-212329671)*i)+(999999996*l)+((-902936986)*j)+((-270439764)*(k/2))+(270439764*(G/2))+(9458*ex)+(270439768*(cr/2))) := by
    unfold APCutBoth77 at cut
    refine @cut flag W ex fo C0 (a/2) (Ac/2) (V/2) (ap/2) (cr/2) (Q/2) (G/2) (k/2) (ho/2) ((P+R)/2) (rd/2) l R i j (a%2) F pd rat M
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ marks
    · clear * - hA; omega
    · clear * - hk kpar; omega
    · clear * - payP pR kpar; omega
    · clear * - payK kpar; omega
    · clear * - payV vpar; omega
    · clear * - fj; omega
    · clear * - payF vpar; omega
    · clear * - poleL; omega
    · clear * - poleR; omega
    · clear * - reg i01 vpar; omega
    · clear * - q0; omega
    · clear * -; omega
    · clear * - u1 opar qpar kpar vpar pR; omega
    · clear * - u3 opar qpar kpar vpar pR; omega
    · clear * - v1 qpar kpar vpar; omega
    · clear * - v2 qpar kpar vpar; omega
    · clear * - rat1; omega
    · clear * - ratM pR kpar; omega
    · clear * - ex0; omega
    · clear * - ex1; omega
    · clear * - fo0; omega
    · clear * - fo1 opar; omega
    · clear * - b1 fo_eq; omega
    · clear * - c0; omega
    · clear * - tPl qpar; omega
    · clear * - tF fo_eq rdpar qpar; omega
    · clear * - tK rdpar qpar kpar; omega
    · clear * - Ac0; omega
    · clear * - As' Acpar; omega
    · clear * - dAR pR kpar opar Gpar apar; omega
    · clear * - cOrd cPar sc kpar; omega
    · clear * - dU Gpar opar qpar; omega
    · clear * - dJ Gpar opar vpar kpar pR; omega
    · clear * - cTri cPar opar Gpar apar pR; omega
  clear * - row qpar opar vpar kpar pR Gpar cPar
  omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
set_option linter.all false
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
set_option maxHeartbeats 6500000
theorem apCutRightZero77 : APCutRightZero77 := by
  unfold APCutRightZero77
  intro zbool_eat zctr zes zfo zg0 zhA zhAc zhR zhV zhe zhgd zhk zho zhpr zhrd zp__1 zp__2 zp__3 zp__7 zp__8 zpd zsiteM h0 h8 h9 h11 h13 h14 h22 h23 h24 h25 h26 h37 h39 h40 h41 h56 h57 h60 h62 h63 h64 h65 h66 h70 h72 h77 h78 h79 h102 h103 h107 h111 h112 h117 h118 mk
  rcases mk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have row := SquareAPCompactx2c00.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zhR:=zhR) (zhk:=zhk) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zes:=zes) (zsiteM:=zsiteM) (zfo:=zfo) (zg0:=zg0) (zhrd:=zhrd) (zpd:=zpd) (zctr:=zctr) (zhAd:=0) (zhAc:=zhAc) (zbool_eat:=zbool_eat) (zbool_ebt:=0) (zhBc:=0) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h8; omega)
      (by clear * - h11; omega)
      (by clear * - h22; omega)
      (by clear * - h23; omega)
      (by clear * - h25; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h39; omega)
      (by clear * - h40; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h60; omega)
      (by clear * - h62; omega)
      (by clear * - h63; omega)
      (by clear * - h64; omega)
      (by clear * - h65; omega)
      (by clear * - h66; omega)
      (by clear * - h70; omega)
      (by clear * - h72; omega)
      (by clear * - h77; omega)
      (by clear * - h78; omega)
      (by clear * - h79; omega)
      (by clear * - h103; omega)
      (by clear * - h107; omega)
      (by clear * - h111; omega)
      (by clear * - h112; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
    linarith only [row]
  · have row := SquareAPCompactx2c01.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zhR:=zhR) (zhk:=zhk) (zhV:=zhV) (zho:=zho) (zhe:=zhe) (zes:=zes) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h11; omega)
      (by clear * - h24; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h40; omega)
      (by clear * - h56; omega)
      (by clear * - h111; omega)
      (by clear * - h118; omega)
    linarith only [row]
  · have row := SquareAPCompactx2c02.cut (zhA:=zhA) (zp__7:=zp__7) (zhpr:=zhpr) (zhR:=zhR) (zhk:=zhk) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zes:=zes) (zsiteM:=zsiteM) (zfo:=zfo) (zg0:=zg0) (zhrd:=zhrd) (zpd:=zpd) (zctr:=zctr) (zhAc:=zhAc) (zbool_eat:=zbool_eat) (zbool_ebt:=0) (zhBc:=0) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h8; omega)
      (by clear * - h11; omega)
      (by clear * - h13; omega)
      (by clear * - h14; omega)
      (by clear * - h22; omega)
      (by clear * - h23; omega)
      (by clear * - h25; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h39; omega)
      (by clear * - h40; omega)
      (by clear * - h41; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h60; omega)
      (by clear * - h62; omega)
      (by clear * - h63; omega)
      (by clear * - h65; omega)
      (by clear * - h66; omega)
      (by clear * - h70; omega)
      (by clear * - h72; omega)
      (by clear * - h77; omega)
      (by clear * - h78; omega)
      (by clear * - h79; omega)
      (by clear * - h102; omega)
      (by clear * - h103; omega)
      (by clear * - h107; omega)
      (by clear * - h112; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
    linarith only [row]
  · have row := SquareAPCompactx2c03.cut (zhA:=zhA) (zp__7:=zp__7) (zhk:=zhk) (zhpr:=zhpr) (zhR:=zhR) (zhV:=zhV) (zp__8:=zp__8) (zhe:=zhe) (zho:=zho) (zes:=zes) (zsiteM:=zsiteM) (zfo:=zfo) (zg0:=zg0) (zhrd:=zhrd) (zpd:=zpd) (zctr:=zctr) (zhAd:=0) (zhAc:=zhAc) (zbool_eat:=zbool_eat) (zbool_ebt:=0) (zhBc:=0) (zhgd:=zhgd)
      (by clear * - h0; omega)
      (by clear * - h9; omega)
      (by clear * - h11; omega)
      (by clear * - h26; omega)
      (by clear * - h37; omega)
      (by clear * - h40; omega)
      (by clear * - h56; omega)
      (by clear * - h57; omega)
      (by clear * - h60; omega)
      (by clear * - h63; omega)
      (by clear * - h64; omega)
      (by clear * - h65; omega)
      (by clear * - h70; omega)
      (by clear * - h77; omega)
      (by clear * - h78; omega)
      (by clear * - h79; omega)
      (by clear * - h103; omega)
      (by clear * - h107; omega)
      (by clear * - h111; omega)
      (by clear * - h117; omega)
      (by clear * - h118; omega)
    linarith only [row]
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 6500000
theorem apRightZeroLogic77 (cut:APCutRightZero77) (a ho P V R k Q ap G M fo B C0 W ex F i l j pd rd Ac flag:ℤ)
  (marks:(i=0∧l=0∧j=0)∨(i=0∧l=1∧j=0)∨(i=1∧l=1∧j=0)∨(i=0∧l=0∧j=1))
  (hA:0≤a)
  (hk:-2*l≤k)
  (kpar:k%2=0)
  (payP:4*j-3*l≤P)
  (pR:(P+R)%2=0)
  (hkR:R=2*((R+k/2)/2)-k/2)
  (payV:i+8*j≤2*V+8*l+a)
  (vpar:V%2=0)
  (payF:4*j-4*l≤V+F)
  (pole:2*F≤k+4)
  (q0:0≤Q)
  (o0:0≤ho)
  (hAo:a≤2*ho+2)
  (opar:ho%2=0)
  (u1:min (ho+2*R) (Q+2*(P-k))≤V-k)
  (qpar:Q%2=0)
  (u3:min (V-k) (ho+2*R)≤Q+2*(P-k))
  (v1:min k (2*a+4*R)≤Q+(V-k))
  (v2:min (Q+(V-k)) (2*a+4*R)≤k)
  (ex0:0≤ex)
  (ex1:ex≤M-l-j)
  (m1:M≤1)
  (fo_eq:B=fo+M-a)
  (B0:0≤B)
  (fo1:fo≤2*ho+1)
  (b1:M=1→l=0→1+2*j≤B)
  (triSource:tri77 fo (M+2*ho) (2*Q))
  (c0:0≤C0)
  (rd0:0≤rd)
  (tPl:tri77 pd (Q+W) (a+M+2*R))
  (tF:tri77 (a+2*rd) (B+2*pd) (C0+2*Q))
  (rdpar:rd%2=0)
  (tK:tri77 (2*pd) (Q+rd) (k+2*M))
  (rdW:0≤2*rd+W)
  (Ac0:0≤Ac)
  (As':(flag≤0 ∧ 2*(Ac/2)≥a+W-(a+W)%2 ∧ ((a+W)%2≠1∨2*(Ac/2)=a+W-1))∨(¬(flag≤0) ∧ (a+W)%2=0))
  (Acpar:Ac%2=0)
  (da:2*(ap/2)≥a+P-(a+P)%2 ∧ ((a+P)%2=1→2*(ap/2)=a+P-1))
  (arEq:ho+G=ap+R-P)
  (Gpar:G%2=0)
  (dAR:2*((ap+R-P)/2)≥a+R-(a+R)%2 ∧ ((a+R)%2=1→2*((ap+R-P)/2)=a+R-1))
  (apar:ap%2=0)
  (dU:2*(G/2)≥(Q-ho)/2-((Q-ho)/2)%2 ∧ (((Q-ho)/2)%2=1→2*(G/2)=(Q-ho)/2-1))
  (dJ:2*(G/2)≥((V-k-ho)/2-P+k)-((V-k-ho)/2-P+k)%2 ∧ (((V-k-ho)/2-P+k)%2=1→2*(G/2)=((V-k-ho)/2-P+k)-1))
  : 0≤6929832*(a-a%2)+259100646*ho+262855212*V+330655408*P-184649422*R-129550320*k-336378118*i+1999999992*l-1927780440*j+259100646*(G)+8080*ex := by
  unfold tri77 at tPl tF tK triSource
  have row : 0≤((6929832*(a/2))+(259100646*(ho/2))+(262855212*(V/2))+(330655408*((P+R)/2))+((-515304830)*((R+k/2)/2))+(128102095*(k/2))+((-168189059)*i)+(999999996*l)+((-963890220)*j)+(259100646*(G/2))+(4040*ex)) := by
    unfold APCutRightZero77 at cut
    refine @cut flag W ex fo C0 (a/2) (Ac/2) ((R+k/2)/2) (V/2) (Q/2) (G/2) (k/2) (ho/2) ((P+R)/2) (rd/2) l i j (a%2) F pd M
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ marks
    · clear * - hA; omega
    · clear * - hk kpar; omega
    · clear * - payP pR kpar hkR; omega
    · clear * - payV vpar; omega
    · clear * - payF vpar; omega
    · clear * - pole kpar; omega
    · clear * - q0; omega
    · clear * - o0; omega
    · clear * - hAo opar; omega
    · clear * -; omega
    · clear * -; omega
    · clear * - u1 opar qpar kpar vpar pR hkR; omega
    · clear * - u3 opar qpar kpar vpar pR hkR; omega
    · clear * - v1 qpar kpar vpar hkR; omega
    · clear * - v2 qpar kpar vpar hkR; omega
    · clear * - ex0; omega
    · clear * - ex1; omega
    · clear * - m1; omega
    · clear * - fo_eq B0; omega
    · clear * - fo1 opar; omega
    · clear * - b1 fo_eq; omega
    · clear * - triSource opar qpar; omega
    · clear * - triSource opar qpar; omega
    · clear * - c0; omega
    · clear * - rd0; omega
    · clear * - tPl qpar hkR; omega
    · clear * - tF fo_eq rdpar qpar; omega
    · clear * - tK rdpar qpar kpar; omega
    · clear * - rdW rdpar; omega
    · clear * - Ac0; omega
    · clear * - As' Acpar; omega
    · clear * - da arEq pR kpar opar Gpar hkR; omega
    · clear * - dAR arEq pR kpar opar Gpar apar hkR; omega
    · clear * - dU Gpar opar qpar; omega
    · clear * - dJ Gpar opar vpar kpar pR hkR; omega
  clear * - row qpar opar vpar kpar pR Gpar hkR
  omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ucB ucP ucZ ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "M" => planeMap Ndom
attribute [local irreducible] Ndom

private theorem ratNz (p:K[X]) (hp:p≠0):planeMap p≠0 :=
  fun e=>hp ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

set_option maxHeartbeats 5000000 in
theorem squareRatioInfinity (W:E) (j:ℕ) (B:ℤ) (dW:rationalDerivative W≠0)
  (nw:W^(2^(j+2))+M≠0) (bw:spatialDegree (W^(2^(j+2))+M)≤B):
  8*(2:ℤ)^j*spatialDegree (rationalDerivative W)≤2*max 0 B ∧
  ∀ m:ℕ, 0<m→m<2^(j+2)→Ndom.coeff m≠0→(m:ℤ)≤B:=by
 obtain ⟨l,g,lp,ls,lg,eq⟩:=usP (j+2) (by omega)
 let η:=W+planeMap g
 have rp:(2:ℤ)^(j+2)=4*(2:ℤ)^j:=by ring
 have same:W^(2^(j+2))+M=η^(2^(j+2))+planeMap l:=by
  rw[eq,map_add,map_pow]
  unfold η
  rw[add_pow_char_pow]
  ac_rfl
 have ln:l≠0:=fun z=>by rw[z,natDegree_zero] at lp;omega
 have ln':planeMap l≠0:=ratNz _ ln
 have budgetL:(l.natDegree:ℤ)≤B:=by
  by_cases h:η=0
  ·rw[same,h,zero_pow (by positivity),zero_add,spatialDegree_algebraMap] at bw
   exact bw
  have hn:η^(2^(j+2))≠0:=pow_ne_zero _ h
  have deg:=udA h (n:=2^(j+2))
  have ldeg:spatialDegree (planeMap l)=(l.natDegree:ℤ):=spatialDegree_algebraMap _
  have dif:spatialDegree (η^(2^(j+2)))≠spatialDegree (planeMap l):=by
   rw[deg,ldeg]
   push_cast
   intro bad
   have lp':(0:ℤ)<l.natDegree:=by exact_mod_cast lp
   have ls':(l.natDegree:ℤ)<(2:ℤ)^(j+2):=by exact_mod_cast ls
   by_cases hx:spatialDegree η≤0
   ·have hmul:=mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℤ)^(j+2) by positivity) hx
    omega
   ·have hmul: (2:ℤ)^(j+2)*1≤(2:ℤ)^(j+2)*spatialDegree η:=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  rcases lt_or_gt_of_ne dif with ne|ne
  ·rw[same,(usV hn ln' ne).2,ldeg] at bw
   exact bw
  ·rw[same,add_comm,(usV ln' hn ne).2] at bw
   omega
 have hη (hh:η≠0):4*(2:ℤ)^j*spatialDegree η≤max B ((2:ℤ)^(j+2)-1):=by
  have hs:η^(2^(j+2))≠0:=pow_ne_zero _ hh
  have eq':η^(2^(j+2))=(W^(2^(j+2))+M)+planeMap l:=by
   rw[same,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h:=ukm (eq' ▸ hs)
  rw[←eq',udA hh,spatialDegree_algebraMap] at h
  push_cast at h
  rw[rp] at h
  have hlow:(l.natDegree:ℤ)≤(2:ℤ)^(j+2)-1:=by
   have hcast:(l.natDegree:ℤ)<(2:ℤ)^(j+2):=by exact_mod_cast ls
   omega
  exact h.trans (max_le_max bw hlow)
 have eqD:rationalDerivative W=rationalDerivative η+rationalDerivative (planeMap g):=by
  unfold η
  rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have gp (ng:rationalDerivative (planeMap g)≠0):
     spatialDegree (rationalDerivative (planeMap g))≤0:=by
   rw[ufU,spatialDegree_algebraMap]
   exact_mod_cast lg
 have posK:0<(2:ℤ)^j:=by positivity
 have smallDerivative (dη:rationalDerivative η≠0):
    4*(2:ℤ)^j*spatialDegree (rationalDerivative η)≤max 0 B:=by
  have ηn:η≠0:=fun z=>dη (by rw[z,umm])
  have h:=hη ηn
  have b:=mul_le_mul_of_nonneg_left (ujh η dη) (show 0≤4*(2:ℤ)^j by positivity)
  rcases le_total B ((2:ℤ)^(j+2)-1) with c | c
  ·rw[max_eq_right c,rp] at h
   rw[mul_sub,mul_one] at b
   have hz:=le_max_left (0:ℤ) B
   omega
  ·rw[max_eq_left c] at h
   rw[mul_sub,mul_one] at b
   have hz:=le_max_right (0:ℤ) B
   omega
 constructor
 ·have degree:4*(2:ℤ)^j*spatialDegree (rationalDerivative W)≤max 0 B:=by
   by_cases e:rationalDerivative η=0
   ·rw[eqD,e,zero_add]
    rw[eqD,e,zero_add] at dW
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (gp dW)).trans (le_max_left _ _)
   by_cases g0:rationalDerivative (planeMap g)=0
   ·rw[eqD,g0,add_zero]
    exact smallDerivative e
   have hsum:=ukm (eqD ▸ dW)
   rw[←eqD] at hsum
   rcases le_total (spatialDegree (rationalDerivative η)) (spatialDegree (rationalDerivative (planeMap g))) with c|c
   · rw[max_eq_right c] at hsum
     exact (mul_le_mul_of_nonneg_left (hsum.trans (gp g0)) (by positivity)).trans (by simp)
   · rw[max_eq_left c] at hsum
     exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (smallDerivative e)
  have twice:=mul_le_mul_of_nonneg_left degree (by decide:(0:ℤ)≤2)
  convert twice using 1 <;> ring
 ·intro m hm hm' cn
  have p0:(g^(2^(j+2))).coeff m=0:=by
   rw[←Polynomial.map_iterateFrobenius_expand 2,Polynomial.coeff_map,
    Polynomial.coeff_expand (by positivity)]
   rw[if_neg (fun h=>not_le_of_gt hm' (Nat.le_of_dvd hm h)),map_zero]
  rw[eq,coeff_add,p0,add_zero] at cn
  have lm:=le_natDegree_of_ne_zero cn
  exact (by exact_mod_cast lm : (m:ℤ)≤l.natDegree) |>.trans budgetL

theorem oddCompanion77 {Q o u R T f lam : E}
    (qn:Q≠0) (on:o≠0) (un:u≠0) (tn:T≠0) (fn:f≠0) (ln:lam≠0)
    (ld:spatialDegree lam=0)
    (qd:rationalDerivative Q=0) (od:rationalDerivative o=0) (ud:rationalDerivative u=0)
    (wflat:rationalDerivative (R/T)=0)
    (form:u=o*R^2+Q*T^2) (source:Q^2=lam*f+(planeMap Ndom)*o^2):
    ∃ leftRoot rightRoot:E,leftRoot≠0∧rightRoot≠0∧leftRoot^2=Q/o∧rightRoot^2=u/(o*T^2)∧
      leftRoot+rightRoot=R/T∧rationalDerivative leftRoot=rationalDerivative rightRoot∧
      (rationalDerivative leftRoot≠0 →
       4*spatialDegree (rationalDerivative leftRoot)≤max 0 (spatialDegree f-2*spatialDegree o)∧
       2*spatialDegree (rationalDerivative leftRoot)+2≤spatialDegree u-spatialDegree o-2*spatialDegree T) := by
  have den:o*T^2≠0:=mul_ne_zero on (pow_ne_zero _ tn)
  have hd:rationalDerivative (o*T^2)=0:=by rw[ugO,od,uhJ,zero_mul,mul_zero,add_zero]
  obtain ⟨leftRoot,he⟩:=(uh9 (Q/o)).mp (by rw[uv7 _ _ on,qd,od,zero_mul,mul_zero,add_zero,zero_div])
  obtain ⟨rightRoot,ze⟩:=(uh9 (u/(o*T^2))).mp (by rw[uv7 _ _ den,ud,hd,zero_mul,mul_zero,add_zero,zero_div])
  have U0:leftRoot≠0:=fun z=>div_ne_zero qn on (by rw[he,z,zero_pow (by decide)])
  have Z0:rightRoot≠0:=fun z=>div_ne_zero un den (by rw[ze,z,zero_pow (by decide)])
  have add:leftRoot+rightRoot=R/T:=by
    have sq:(leftRoot+rightRoot)^2=(R/T)^2:=by
      rw[add_pow_char _ _ 2,←he,←ze,div_pow,form]
      field_simp
      ring_nf
      rw[show (2:E)=0 from CharTwo.two_eq_zero,mul_zero,zero_add]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
  have dd:rationalDerivative leftRoot=rationalDerivative rightRoot:=by
    have g:=congrArg rationalDerivative add
    rw[ufR,wflat] at g
    rcases add_eq_zero_iff_eq_neg.mp g with eq
    exact eq.trans (CharTwo.neg_eq _)
  refine ⟨leftRoot,rightRoot,U0,Z0,he.symm,ze.symm,add,dd,?_⟩
  intro dU
  have info:leftRoot^4+planeMap Ndom=lam*f/o^2:=by
    rw[show (4:ℕ)=2*2 by decide,pow_mul,←he,div_pow,source]
    field_simp
    ring_nf
    rw[show (2:E)=0 from CharTwo.two_eq_zero,mul_zero,add_zero]
  have pr:lam*f/o^2≠0:=div_ne_zero (mul_ne_zero ln fn) (pow_ne_zero _ on)
  have deg:spatialDegree (lam*f/o^2)=spatialDegree f-2*spatialDegree o:=by
    rw[ufz (mul_ne_zero ln fn) (pow_ne_zero _ on),uc8 ln fn,ld,zero_add,udA on]
    ring
  have hi:spatialDegree (leftRoot^4+planeMap Ndom)≤spatialDegree f-2*spatialDegree o:=by rw[info,deg]
  have hi' := (squareRatioInfinity leftRoot 0 _ dU (by simpa using info.symm ▸ pr) (by simpa using hi)).1
  norm_num at hi'
  have low:=ujh rightRoot (dd ▸ dU)
  have dz:=congrArg spatialDegree ze
  rw[ufz un den,uc8 on (pow_ne_zero _ tn),udA tn,udA Z0] at dz
  rw[←dd] at low
  exact ⟨by omega,by omega⟩
open ubQ.uxW in
theorem oddCompanionOrder77 {leftRoot rightRoot:E}
    (ln:leftRoot≠0) (rn:rightRoot≠0)
    (dd:rationalDerivative leftRoot=rationalDerivative rightRoot)
    (x:AlgebraicClosure K) :
    let ext := extend (algebraMap K (AlgebraicClosure K))
    let l := ord x (ext leftRoot)
    let r := ord x (ext rightRoot)
    (rationalDerivative leftRoot=0 → l%2=0 ∧ r%2=0) ∧
    (rationalDerivative leftRoot≠0 →
     max (l-l%2) (r-r%2)≤ord x (ext (rationalDerivative leftRoot))) := by
  dsimp
  constructor
  ·intro hz
   exact ⟨even70 x ln hz,even70 x rn (dd ▸ hz)⟩
  intro hne
  apply max_le
  ·rw[←uh8]
   apply ugV x (en70 ln)
   rw[uh8]
   exact en70 hne
  rw[dd,←uh8]
  apply ugV x (en70 rn)
  rw[uh8,←dd]
  exact en70 hne
open scoped BigOperators in
open ubQ.uxW in
theorem oddCompanionMass77 {leftRoot rightRoot:E} (ln:leftRoot≠0) (rn:rightRoot≠0)
    (dd:rationalDerivative leftRoot=rationalDerivative rightRoot)
    (ne:rationalDerivative leftRoot≠0)
    (S:Finset (AlgebraicClosure K))
    (cover:support (extend (algebraMap K (AlgebraicClosure K)) (rationalDerivative leftRoot))⊆S):
    let ext := extend (algebraMap K (AlgebraicClosure K))
    (∑ x∈S,max (ord x (ext leftRoot)-ord x (ext leftRoot)%2)
      (ord x (ext rightRoot)-ord x (ext rightRoot)%2))≤spatialDegree (rationalDerivative leftRoot) := by
  dsimp
  have orderBound := Finset.sum_le_sum (s:=S) (fun x _ => (oddCompanionOrder77 ln rn dd x).2 ne)
  rw[ujZ _ ne S cover] at orderBound
  exact orderBound

open ubQ.uxW in
theorem oddCompanionCoordinates77 {Q o u T leftRoot rightRoot:E}
    (qn:Q≠0) (on:o≠0) (un:u≠0) (tn:T≠0)
    (ln:leftRoot≠0) (rn:rightRoot≠0)
    (ql:leftRoot^2=Q/o) (ur:rightRoot^2=u/(o*T^2))
    (x:AlgebraicClosure K):
    let ext := extend (algebraMap K (AlgebraicClosure K))
    2*ord x (ext leftRoot)=ord x (ext Q)-ord x (ext o) ∧
      2*ord x (ext rightRoot)=ord x (ext u)-ord x (ext o)-2*ord x (ext T) := by
  dsimp
  have qx := congrArg (fun w => ord x (extend (algebraMap K (AlgebraicClosure K)) w)) ql
  have ux := congrArg (fun w => ord x (extend (algebraMap K (AlgebraicClosure K)) w)) ur
  rw[map_pow,ord_pow x (en70 ln),map_div₀,ord_div x (en70 qn) (en70 on)] at qx
  rw[map_pow,ord_pow x (en70 rn),map_div₀,map_mul,map_pow,
    ord_div x (en70 un) (mul_ne_zero (en70 on) (pow_ne_zero _ (en70 tn))),
    ord_mul x (en70 on) (pow_ne_zero _ (en70 tn)),ord_pow x (en70 tn)] at ux
  norm_num only [Nat.cast_ofNat] at qx ux
  exact ⟨qx,by omega⟩
open ubQ.uxW in
theorem oddNativeNoPole77 {D:ubY.ubN} (bn:D.gj 1≠0)
    (On:rationalOdd (udN D)≠0)
    (od:rationalDerivative (rationalOdd (udN D))=0)
    (x:AlgebraicClosure K):
    0≤ord x (extend (algebraMap K (AlgebraicClosure K)) (udN D)):=by
  let ext := extend (algebraMap K (AlgebraicClosure K))
  have aa:planeMap (D.gj 2)≠0:=ratNz _ D.ucc
  have bb:planeMap (D.gj 1)≠0:=ratNz _ bn
  have mm:planeMap Ndom≠0:=Mn
  have fn:udN D≠0:=div_ne_zero (ratNz _ (mul_ne_zero D.ucc bn)) mm
  have e:rationalDerivative (ext (udN D))=(ext (rationalOdd (udN D)))^2:=by rw[uh8,←map_pow];rfl
  have norm:ord x (ext (udN D))=
      ord x (ext (planeMap (D.gj 2)))+ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)):=by
    rw[udN,map_div₀,ord_div x (en70 (ratNz _ (mul_ne_zero D.ucc bn))) (en70 mm),
      map_mul,map_mul,ord_mul x (en70 aa) (en70 bb)]
  have ma:ord x (ext (planeMap Ndom))≤1:=by
    by_cases hit:∃i:BinaryIRSProfile.Index,x=algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i)
    ·exact (ulo x hit).le
    exact (usX x hit).le.trans (by decide)
  have alo:0≤ord x (ext (planeMap (D.gj 2))):=by rw[ucj];positivity
  have blo:0≤ord x (ext (planeMap (D.gj 1))):=by rw[ucj];positivity
  have lo: -1≤ord x (ext (udN D)):=by omega
  by_contra! h
  change ord x (ext (udN D))<0 at h
  have order:ord x (ext (udN D)) = -1:=le_antisymm (Int.le_sub_one_of_lt h) lo
  have odd:ord x (ext (udN D))%2=1:=by rw[order];decide
  have hd:=(uq2 x (v:=ext (udN D)) (en70 fn) odd).2
  rw[e,ord_pow x (en70 On),order] at hd
  change 2*ord x (ext (rationalOdd (udN D))) = -2 at hd
  have ho:0≤ord x (ext (rationalOdd (udN D))):=(uBAL bn On od x).1
  clear * - hd ho lo h
  omega
section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

theorem oddCompanionSourceOrder77 (x:F) {Q o f m lam:FractionRing F[X]}
    (qn:Q≠0) (on:o≠0) (fn:f≠0) (mn:m≠0) (ln:lam≠0)
    (ml:0≤ord x m) (mh:ord x m≤1) (lo:ord x lam=0)
    (source:Q^2=lam*f+m*o^2) (derivative:rationalDerivative f=o^2):
    2*min (ord x Q) (ord x o)≤ord x f ∧
      ord x f≤2*min (ord x Q) (ord x o)+1:=by
  have charges:=u44 x (mul_ne_zero ln fn) (mul_ne_zero mn (pow_ne_zero _ on))
    (pow_ne_zero 2 qn) source.symm
  rw[ord_mul x ln fn,ord_mul x mn (pow_ne_zero _ on),
    ord_pow x on,ord_pow x qn,lo,zero_add] at charges
  have db:=ugV x fn (derivative.symm ▸ pow_ne_zero 2 on)
  rw[derivative,ord_pow x on] at db
  rcases le_total (ord x o) (ord x Q) with h|h
  ·rw[min_eq_right h]
   omega
  by_cases eqq:ord x Q=ord x o
  ·rw[min_eq_left h]
   omega
  rw[min_eq_left h]
  omega
end
theorem flatQuotient77 {R T:E} (Tn:T≠0)
    (flat:rationalDerivative (R*T)=0):rationalDerivative (R/T)=0:=by
  rw[show R/T=(R*T)/(T^2) by field_simp,
    uv7 _ _ (pow_ne_zero _ Tn),flat,uhJ,zero_mul,mul_zero,add_zero,zero_div]

open scoped BigOperators in
open ubQ.uxW in
theorem ratioDerivativeMass77 {W:E} {j:ℕ} {B:ℤ}
    (Wn:W≠0) (dW:rationalDerivative W≠0)
    (hn:0≤B)
    (nw:W^(2^(j+2))+planeMap Ndom≠0)
    (bw:spatialDegree (W^(2^(j+2))+planeMap Ndom)≤B)
    (S:Finset (AlgebraicClosure K))
    (cover:support (extend (algebraMap K (AlgebraicClosure K)) (rationalDerivative W))⊆S):
    let ext := extend (algebraMap K (AlgebraicClosure K))
    4*(2:ℤ)^j * (∑ x∈S, (ord x (ext W)-ord x (ext W)%2))≤B:=by
  dsimp
  have su:=Finset.sum_le_sum (s:=S) (fun x _ => show
      ord x ((extend (algebraMap K (AlgebraicClosure K))) W)-
        ord x ((extend (algebraMap K (AlgebraicClosure K))) W)%2≤
        ord x ((extend (algebraMap K (AlgebraicClosure K))) (rationalDerivative W)) from by
    rw[←uh8]
    apply ugV x (en70 Wn)
    rw[uh8]
    exact en70 dW)
  rw[ujZ _ dW S cover] at su
  have h:=(squareRatioInfinity W j B dW nw bw).1
  rw[max_eq_right hn] at h
  have degree:4*(2:ℤ)^j*spatialDegree (rationalDerivative W)≤B:=by linarith only [h]
  exact (mul_le_mul_of_nonneg_left su (by positivity)).trans degree
end ProximityPrize.SubmissionBinaryLower.uxZ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP ujA ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

theorem domainOrders77 (D:ubN) (x:L) (cap:∀ i:I,D.k i≤3) (bn:D.gj 1≠0) :
    let m := Data.atX x (planeMap Ndom)
    let j := uk3 D x
    let l := ucY D x
    let e := uxZ.exceptionalSite77 D x
    0≤m ∧ m≤1 ∧ 0≤e ∧ e≤m-l-j ∧
      (m=1 → l=0 → 1+2*j≤Data.atX x (planeMap (D.gj 1))) := by
  let m := Data.atX x (planeMap Ndom)
  let j := uk3 D x
  let l := ucY D x
  let e := uxZ.exceptionalSite77 D x
  change 0≤m ∧ m≤1 ∧ 0≤e ∧ e≤m-l-j ∧
    (m=1 → l=0 → 1+2*j≤Data.atX x (planeMap (D.gj 1)))
  classical
  by_cases h:∃ i:I,x=jK (BinaryIRSProfile.domain i)
  ·obtain ⟨i,ix⟩:=h
   have mm:m=1:=ulo x ⟨i,ix⟩
   have liff : x∈uxJ D ↔ D.k i<2 := by
     constructor
     ·rintro h
      obtain ⟨k,hk,hx⟩:=Finset.mem_map.mp h
      have : k=i:=BinaryIRSProfile.domain.injective ((jK).injective (hx.trans ix))
      subst k
      exact (Finset.mem_filter.mp hk).2
     ·intro h
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
   have jiff : x∈uqV D ↔ D.k i=3 := by
     constructor
     ·rintro h
      obtain ⟨k,hk,hx⟩:=Finset.mem_map.mp h
      have : k=i:=BinaryIRSProfile.domain.injective ((jK).injective (hx.trans ix))
      subst k
      exact (Finset.mem_filter.mp hk).2
     ·intro h
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
   have ll:l=if D.k i<2 then 1 else 0:=by
      by_cases h:D.k i<2 <;> simp only [l,ucY,liff,h,if_true,if_false]
   have jj:j=if D.k i=3 then 1 else 0:=by
      by_cases h:D.k i=3 <;> simp only [j,uk3,jiff,h,if_true,if_false]
   have ee:e=0 ∨ e=1:=by unfold e uxZ.exceptionalSite77;split<;>omega
   refine ⟨by omega,by omega,by omega,?_,?_⟩
   ·by_cases en : x∈uxZ.exceptionalSiteSet77 D
    ·have e1:e=1:=if_pos en
     obtain ⟨k,hk,hx⟩:=Finset.mem_map.mp en
     have : k=i:=BinaryIRSProfile.domain.injective ((jK).injective (hx.trans ix))
     subst k
     have ki: D.k i=2:=(Finset.mem_filter.mp hk).2.1
     omega
    ·have e0:e=0:=if_neg en
     omega
   ·intro _ l0
    have hi:2≤D.k i:=by omega
    have hd := (le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
    change 2*D.k i-3≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) at hd
    have hdi:((2*D.k i-3:ℕ):ℤ)≤Data.atX x (planeMap (D.gj 1)):=by
     unfold Data.atX
     rw [ix,ucj,←eq_rootMultiplicity_map (jK).injective]
     exact_mod_cast hd
    push_cast [Nat.cast_sub (by omega : 3≤2*D.k i)] at hdi
    omega
  ·have mm:m=0:=usX x h
   have ll:l=0:=by
    unfold l ucY
    apply if_neg
    rintro a
    obtain ⟨i,_,hx⟩:=Finset.mem_map.mp a
    exact h ⟨i,hx.symm⟩
   have jj:j=0:=by
    unfold j uk3
    apply if_neg
    rintro a
    obtain ⟨i,_,hx⟩:=Finset.mem_map.mp a
    exact h ⟨i,hx.symm⟩
   have ee:e=0:=by
    unfold e uxZ.exceptionalSite77
    apply if_neg
    rintro a
    obtain ⟨i,_,hx⟩:=Finset.mem_map.mp a
    exact h ⟨i,hx.symm⟩
   simp [mm,ll,jj,ee]

theorem sourcePolynomialOrders77 {D:ubN} (d:Data) (x:L) (q:K[X])
    (qd:d.Q=planeMap q) (od:d.o=rationalOdd (udN D))
    (lam:d.lam=planeMap (C (Ndom.coeff 1))) (bn:D.gj 1≠0)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (ho:0≤Data.atX x d.o) (hq:0≤Data.atX x d.Q) :
    let fo:=Data.atX x (udN D)
    let m:=Data.atX x (planeMap Ndom)
    let Q:=Data.atX x d.Q
    let O:=Data.atX x d.o
    0≤fo ∧ fo≤2*O+1 ∧ tri77 fo (m+2*O) (2*Q) := by
  let fo:=Data.atX x (udN D)
  let m:=Data.atX x (planeMap Ndom)
  let Q:=Data.atX x d.Q
  let O:=Data.atX x d.o
  change 0≤fo ∧ fo≤2*O+1 ∧ tri77 fo (m+2*O) (2*Q)
  have bs : d.Q^2=d.lam*udN D+(planeMap Ndom)*d.o^2 := by
    simpa only [qd,od,lam] using (uAit q q2)
  have bn' : udN D≠0 := by
    unfold udN
    exact div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
  have hLam: ord x (ext d.lam)=0:=d.lo x
  have e : ext d.lam*ext (udN D)+ext (planeMap Ndom)*(ext d.o)^2=(ext d.Q)^2 := by
    rw [←map_mul,←map_pow,←map_mul,←map_add,←bs,map_pow]
  have ht:=tri_ord77 x (mul_ne_zero (en70 d.ln) (en70 bn'))
    (mul_ne_zero (en70 Mn) (pow_ne_zero 2 (en70 d.onz))) (pow_ne_zero 2 (en70 d.qn)) e
  rw [ord_mul x (en70 d.ln) (en70 bn'),ord_mul x (en70 Mn) (pow_ne_zero 2 (en70 d.onz)),
      ord_pow x (en70 d.onz),ord_pow x (en70 d.qn),hLam,zero_add] at ht
  change tri77 fo (m+2*O) (2*Q) at ht
  have hm:0≤m:=by
    unfold m Data.atX
    rw [ucj]
    positivity
  have hd:=d.apSourceDerivative77 lam bs
  have dr:=derivOrd77 x bn' (hd.symm ▸ pow_ne_zero 2 d.onz)
  rw [hd] at dr
  simp only[Data.atX,map_pow,ord_pow x (en70 d.onz)] at dr
  have low:2*((2*O)/2)≥fo-fo%2:=dr.1
  refine ⟨?_,by clear * - low;omega,ht⟩
  unfold tri77 at ht
  clear * - ht hm ho hq
  omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
local notation "ext" => (extend (algebraMap K L))

theorem planeValueDerivative77 {D:ubN} (s:ubh D) :
    rationalDerivative (planeValue s)=planeDerivative s := by
  unfold planeValue planeDerivative
  have pn:planeMap (s.p.comp (X^2))≠0 := nz _ (fun z=>s.hp ((uhb _).mp z))
  have pd:rationalDerivative (planeMap (s.p.comp (X^2)))=0 := by rw [←uAPp,map_pow,uhJ]
  rw [uv7 _ _ pn,pd,mul_zero,add_zero,ufU]
  field_simp [pn]

theorem planeCoefficientDerivative77 {D:ubN} (s:ubh D) (i:Fin 3) :
    rationalDerivative (planeMap (D.gj i)*planeValue s)=planeMap ((D.Pj i).comp (X^2)) := by
  have dn:planeMap (s.p.comp (X^2))≠0 := nz _ (fun z=>s.hp ((uhb _).mp z))
  have e:=congrArg planeMap (uk2 s i)
  rw [derivative_mul,map_add,map_mul,map_mul,map_mul] at e
  rw [ugO,ufU,planeValueDerivative77]
  unfold planeValue planeDerivative
  field_simp [dn]
  linear_combination e

theorem planePairDerivative77 {D:ubN} (s:ubh D) (i j:Fin 3) :
    planeMap (D.gj i)*(rationalDerivative (planeMap (D.gj j)*planeValue s))+
      planeMap (D.gj j)*(rationalDerivative (planeMap (D.gj i)*planeValue s))=
      planeValue s * rationalDerivative (planeMap (D.gj i)*planeMap (D.gj j)) := by
  rw [ugO,ugO,ugO]
  linear_combination planeMap (D.gj i)*planeMap (D.gj j)*rationalDerivative (planeValue s)*
    (CharTwo.two_eq_zero (R:=E))

theorem planeRawRPole77 {D:ubN} (s:ubh D) (x:L) {r:K[X]}
    (rn:r≠0) (wn:planeValue s≠0) (r2:r^2=(D.gj 1*D.gj 0).derivative) :
    0≤2*Data.atX x (planeMap r)+Data.atX x (planeValue s) := by
  have formula:=planePairDerivative77 s 1 0
  have diff : rationalDerivative (planeMap (D.gj 1) * planeMap (D.gj 0)) = (planeMap r)^2 := by
    rw [←map_mul,ufU,←r2,map_pow]
  rw [diff,planeCoefficientDerivative77,planeCoefficientDerivative77,←map_mul,←map_mul,←map_add] at formula
  let F : K[X] := D.gj 1*(D.Pj 0).comp (X^2)+D.gj 0*(D.Pj 1).comp (X^2)
  change planeMap F=planeValue s*(planeMap r)^2 at formula
  have nonneg : 0≤ord x (ext (planeMap F)):=by rw [ucj]; positivity
  have o : ord x (ext (planeMap F))=ord x (ext (planeValue s*(planeMap r)^2)) :=
    congrArg (fun e => ord x (ext e)) formula
  rw [map_mul,map_pow,ord_mul x (en70 wn) (pow_ne_zero 2 (en70 (nz _ rn))),ord_pow x (en70 (nz _ rn))] at o
  change 0≤2*ord x (ext (planeMap r))+ord x (ext (planeValue s))
  change ord x (ext (planeMap F))=ord x (ext (planeValue s))+2*ord x (ext (planeMap r)) at o
  clear * - nonneg o
  omega

theorem planeCoefficientOrders77 {D:ubN} (s:ubh D) (x:L) (q:K[X]) (bn:D.gj 1≠0)
    (qn:q≠0) (wn:planeValue s≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative) :
    let a:=Data.atX x (planeMap (D.gj 2))
    let b:=Data.atX x (planeMap (D.gj 1))
    let ctr:=Data.atX x (planeValue s)
    let Q:=Data.atX x (planeMap q)
    ∃ ac bc : ℤ,0≤ac ∧ ac%2=0 ∧
      ((2*(ac/2)≥a+ctr-(a+ctr)%2 ∧ ((a+ctr)%2=1 → 2*(ac/2)=a+ctr-1)) ∧
        (tri77 (a+bc) (b+ac) (2*Q+ctr) ∨ 2*Q+ctr=b+ac) ∨
      ((a+ctr)%2=0 ∧ 2*Q+ctr=a+bc)) := by
  let a := Data.atX x (planeMap (D.gj 2))
  let b := Data.atX x (planeMap (D.gj 1))
  let ctr := Data.atX x (planeValue s)
  let Q := Data.atX x (planeMap q)
  let A := planeMap (D.gj 2)
  let B := planeMap (D.gj 1)
  let W := planeValue s
  let Ac := rationalDerivative (A*W)
  let Bc := rationalDerivative (B*W)
  change ∃ ac bc : ℤ,0≤ac ∧ ac%2=0 ∧
    ((2*(ac/2)≥a+ctr-(a+ctr)%2 ∧ ((a+ctr)%2=1 → 2*(ac/2)=a+ctr-1)) ∧
      (tri77 (a+bc) (b+ac) (2*Q+ctr) ∨ 2*Q+ctr=b+ac) ∨
    ((a+ctr)%2=0 ∧ 2*Q+ctr=a+bc))
  have cn : planeValue s*(planeMap q)^2≠0 := mul_ne_zero wn (pow_ne_zero 2 (nz _ qn))
  have line : A*Bc+B*Ac=W*(planeMap q)^2 := by
    unfold A B W Ac Bc
    rw [planePairDerivative77,←map_mul,ufU,←q2,map_pow]
  by_cases hA:Ac=0
  ·have hB:Bc≠0:=fun z=>cn (by rw [←line,hA,z,mul_zero,mul_zero,zero_add])
   have e:=congrArg (Data.atX x) line
   rw [hA,mul_zero,add_zero] at e
   unfold Data.atX at e
   rw [map_mul,map_mul,map_pow,ord_mul x (en70 (nz _ D.ucc)) (en70 hB),
     ord_mul x (en70 wn) (pow_ne_zero 2 (en70 (nz _ qn))),ord_pow x (en70 (nz _ qn))] at e
   have p:=even70 x (mul_ne_zero (nz _ D.ucc) wn) hA
   rw [map_mul,ord_mul x (en70 (nz _ D.ucc)) (en70 wn)] at p
   refine ⟨0,Data.atX x Bc,by omega,by omega,.inr ⟨p,?_⟩⟩
   change 2*ord x (ext (planeMap q))+ord x (ext W)=ord x (ext A)+ord x (ext Bc)
   change ord x (ext A)+ord x (ext Bc)=ord x (ext W)+2*ord x (ext (planeMap q)) at e
   clear * - e
   omega
  have hda:=derivOrd77 x (mul_ne_zero (nz _ D.ucc) wn) hA
  have hn:0≤Data.atX x Ac:=by
    unfold Ac A W Data.atX
    rw [planeCoefficientDerivative77,ucj]
    positivity
  have k0 := hda
  simp only [Data.atX,map_mul,ord_mul x (en70 (nz _ D.ucc)) (en70 wn)] at k0
  have par : Data.atX x Ac % 2 = 0 := by
    apply even70 x hA
    change rationalDerivative ((rationalOdd (A*W))^2)=0
    exact uhJ _
  by_cases hB:Bc=0
  ·have e:=congrArg (Data.atX x) line
   rw [hB,mul_zero,zero_add] at e
   unfold Data.atX at e
   rw [map_mul,map_mul,map_pow,ord_mul x (en70 (nz _ bn)) (en70 hA),
     ord_mul x (en70 wn) (pow_ne_zero 2 (en70 (nz _ qn))),ord_pow x (en70 (nz _ qn))] at e
   refine ⟨Data.atX x Ac,0,hn,par,.inl ⟨k0,.inr ?_⟩⟩
   change 2*ord x (ext (planeMap q))+ord x (ext W)=ord x (ext B)+ord x (ext Ac)
   change ord x (ext B)+ord x (ext Ac)=ord x (ext W)+2*ord x (ext (planeMap q)) at e
   clear * - e
   omega
  have e := tri_ord77 x (mul_ne_zero (en70 (nz _ D.ucc)) (en70 hB))
    (mul_ne_zero (en70 (nz _ bn)) (en70 hA)) (en70 cn)
    (by rw[←map_mul,←map_mul,←map_add,line])
  simp only [map_mul,map_pow,ord_mul x (en70 (nz _ D.ucc)) (en70 hB),
    ord_mul x (en70 (nz _ bn)) (en70 hA),
    ord_mul x (en70 wn) (pow_ne_zero 2 (en70 (nz _ qn))),ord_pow x (en70 (nz _ qn))] at e
  change tri77 (a+Data.atX x Bc) (b+Data.atX x Ac) (ctr+2*Q) at e
  rw [add_comm ctr] at e

  exact ⟨Data.atX x Ac,Data.atX x Bc,hn,par,.inl ⟨k0,.inl e⟩⟩

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "G" => FractionRing L[X]
local notation "ext" => (extend (algebraMap K L))

theorem rawOrdTriple77 {D : ubN} (d : Data) (x : L) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (s : ubh D) (wn : planeValue s≠0) {γ:E} (gn:γ≠0) (gOrd:Data.atX x γ=0)
    (bridge:d.Q*planeValue s+planeMap p=planeMap Ndom*d.a*(γ*d.R)^2)
    (rf : rationalDerivative (planeMap r) = 0) :
    ∃ pd rd : ℤ, 0≤rd ∧ rd%2=0 ∧
      0≤2*rd+Data.atX x (planeValue s) ∧
      (2*rd≥Data.atX x (planeMap (D.gj 1))+Data.atX x (planeMap (D.gj 0))-
         (Data.atX x (planeMap (D.gj 1))+Data.atX x (planeMap (D.gj 0)))%2) ∧
      ((Data.atX x (planeMap (D.gj 1))+Data.atX x (planeMap (D.gj 0)))%2=1 →
        2*rd=Data.atX x (planeMap (D.gj 1))+Data.atX x (planeMap (D.gj 0))-1) ∧
      tri77 pd (Data.atX x d.Q+Data.atX x (planeValue s))
        (Data.atX x d.a+Data.atX x (planeMap Ndom)+2*Data.atX x d.R) ∧
      tri77 (Data.atX x d.a+2*rd) (Data.atX x (planeMap (D.gj 1))+2*pd)
        (Data.atX x (planeMap (D.gj 0))+2*Data.atX x d.Q) ∧
      tri77 (2*pd) (Data.atX x d.Q+rd) (Data.atX x d.k+2*Data.atX x (planeMap Ndom)) := by
  let A := Data.atX x d.a
  let B := Data.atX x (planeMap (D.gj 1))
  let C := Data.atX x (planeMap (D.gj 0))
  let Q := Data.atX x d.Q
  let Kd := Data.atX x d.k
  let M := Data.atX x (planeMap Ndom)
  let W := Data.atX x (planeValue s)
  let R0 := Data.atX x d.R
  change ∃ pd rd : ℤ, 0≤rd ∧ rd%2=0 ∧ 0≤2*rd+W ∧
    2*rd≥B+C-(B+C)%2 ∧ ((B+C)%2=1 → 2*rd=B+C-1) ∧
    tri77 pd (Q+W) (A+M+2*R0) ∧ tri77 (A+2*rd) (B+2*pd) (C+2*Q) ∧
    tri77 (2*pd) (Q+rd) (Kd+2*M)
  have pl : (ext d.a)*(ext (planeMap r))^2 +
      ext (planeMap (D.gj 1))*(ext (planeMap p))^2 =
      ext (planeMap (D.gj 0))*(ext d.Q)^2 := by
    simpa only [ad,qd,map_add,map_mul,map_pow] using congrArg (fun s : K[X] => ext (planeMap s))
      (plucker77 p q r p2 q2 r2)
  have krel : (ext (planeMap p))^2+(ext d.Q)*(ext (planeMap r)) =
      (ext d.k)*(ext (planeMap Ndom))^2 := by
    have h : (planeMap p)^2+d.Q*planeMap r=d.k*(planeMap Ndom)^2 := by
      rw [qd,kd,udG,div_mul_cancel₀ _ (pow_ne_zero 2 Mn)]
    simpa only [map_add,map_mul,map_pow] using congrArg ext h
  have bN := en70 (nz _ bn)
  have cN : ext (planeMap (D.gj 0)) ≠ 0 := by
    apply en70
    apply nz
    intro z
    have p0 : p=0 := by rw[z,mul_zero,derivative_zero,sq_eq_zero_iff] at p2; exact p2
    have r0 : r=0 := by rw[z,mul_zero,derivative_zero,sq_eq_zero_iff] at r2; exact r2
    apply d.kn
    rw [kd,udG,p0,r0,map_zero,zero_pow (by decide),mul_zero,zero_add,zero_div]
  have kn2 := mul_ne_zero (en70 d.kn) (pow_ne_zero 2 (en70 Mn))
  have oK : ord x (ext d.k * (ext (planeMap Ndom))^2) = Kd+2*M := by
    rw [ord_mul x (en70 d.kn) (pow_ne_zero 2 (en70 Mn)), ord_pow x (en70 Mn)]
    rfl
  have oC : ord x (ext (planeMap (D.gj 0)) * (ext d.Q)^2) = C+2*Q := by
    rw [ord_mul x cN (pow_ne_zero 2 (en70 d.qn)),ord_pow x (en70 d.qn)]
    rfl
  have qN := en70 d.qn
  have an := en70 d.an
  have rhsN := mul_ne_zero (mul_ne_zero (en70 Mn) (en70 d.an)) (pow_ne_zero 2 (mul_ne_zero (en70 gn) (en70 d.rn)))
  have lhsN := mul_ne_zero qN (en70 wn)
  have el : (ext d.Q)*(ext (planeValue s))+ext (planeMap p)=
    (ext (planeMap Ndom))*(ext d.a)*((ext γ)*(ext d.R))^2 := by
    rw [←map_mul,←map_mul,←map_mul,←map_pow,←map_mul,←map_add,bridge]
  have eQR : ord x (ext d.Q*ext (planeValue s))=Q+W := by
    rw [ord_mul x qN (en70 wn)]
    rfl
  have eR : ord x (ext (planeMap Ndom)*ext d.a*(ext γ*ext d.R)^2)=A+M+2*R0 := by
    rw [ord_mul x (mul_ne_zero (en70 Mn) (en70 d.an))
      (pow_ne_zero 2 (mul_ne_zero (en70 gn) (en70 d.rn))),
      ord_mul x (en70 Mn) (en70 d.an),ord_pow x (mul_ne_zero (en70 gn) (en70 d.rn)),
      ord_mul x (en70 gn) (en70 d.rn)]
    change ord x (ext (planeMap Ndom))+ord x (ext d.a)+2*(Data.atX x γ+ord x (ext d.R))=A+M+2*R0
    rw [gOrd,zero_add]
    change M+A+2*R0=A+M+2*R0
    omega
  have rv (rn:r≠0) : 0≤Data.atX x (planeMap r) ∧ 0≤2*Data.atX x (planeMap r)+W ∧
      2*Data.atX x (planeMap r)≥B+C-(B+C)%2 ∧
      ((B+C)%2=1→2*Data.atX x (planeMap r)=B+C-1) := by
    have h := planeRawRPole77 s x rn wn r2
    have rr:0≤Data.atX x (planeMap r):=by unfold Data.atX;rw[ucj];positivity
    have cne : planeMap (D.gj 0)≠0 := fun h=>cN (by rw[h,map_zero])
    have der : rationalDerivative (planeMap (D.gj 1)*planeMap (D.gj 0))=(planeMap r)^2 := by
      rw[←map_mul,ufU,←r2,map_pow]
    have ht:=derivOrd77 x (mul_ne_zero (nz _ bn) cne) (der.symm ▸ pow_ne_zero 2 (nz _ rn))
    rw[der] at ht
    simp only[Data.atX,map_pow,ord_pow x (en70 (nz _ rn)),map_mul,
      ord_mul x (en70 (nz _ bn)) cN] at ht
    refine ⟨rr,h,?_,?_⟩
    ·have ha:=ht.1
     change 2*((2*Data.atX x (planeMap r))/2)≥B+C-(B+C)%2 at ha
     clear * - ha
     omega
    ·intro odd
     have ha:=ht.2 odd
     change 2*((2*Data.atX x (planeMap r))/2)=B+C-1 at ha
     clear * - ha
     omega
  by_cases Pz:p=0
  ·have rN : r≠0 := by
     intro z
     apply kn2
     rw [←krel,Pz,z,map_zero,map_zero,zero_pow (by decide),mul_zero,zero_add]
   have rN' := en70 (nz _ rN)
   let R := Data.atX x (planeMap r)
   have eve : R%2=0 := even70 x (nz _ rN) rf
   simp only [Pz,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,zero_add] at pl krel
   have e₁:=congrArg (ord x) pl
   have e₂:=congrArg (ord x) krel
   rw [oC,ord_mul x an (pow_ne_zero 2 rN'),ord_pow x rN'] at e₁
   rw [oK,ord_mul x qN rN'] at e₂
   change A+2*R=C+2*Q at e₁
   change Q+R=Kd+2*M at e₂
   have eL := congrArg (ord x) el
   rw [Pz,map_zero,map_zero,add_zero,eQR,eR] at eL
   obtain ⟨rr,rw,rh,rj⟩:=rv rN
   refine ⟨max (Q+W) (max 0 (max (A+2*R-B) (Q+R))), R, rr,eve,rw,rh,rj, ?_,?_,?_⟩ <;>
     unfold tri77 <;> clear * - e₁ e₂ eL <;> omega
  have pN := en70 (nz _ Pz)
  let P := Data.atX x (planeMap p)
  have elT := tri_ord77 x lhsN pN rhsN el
  rw [eQR,eR] at elT
  change tri77 (Q+W) P (A+M+2*R0) at elT
  have elt : tri77 P (Q+W) (A+M+2*R0) := by
    unfold tri77 at *
    clear * - elT
    omega
  by_cases Rz:r=0
  ·rw [Rz,map_zero,map_zero,zero_pow (by decide),mul_zero,zero_add] at pl
   rw [Rz,map_zero,map_zero,mul_zero,add_zero] at krel
   have e₁:=congrArg (ord x) pl
   have e₂:=congrArg (ord x) krel
   rw [oC,ord_mul x bN (pow_ne_zero 2 pN),ord_pow x pN] at e₁
   rw [oK,ord_pow x pN] at e₂
   change B+2*P=C+2*Q at e₁
   change 2*P=Kd+2*M at e₂
   have dr : rationalDerivative (planeMap (D.gj 1)*planeMap (D.gj 0))=0 := by
     rw [←map_mul,ufU,←r2,Rz,zero_pow (by decide : (2:ℕ)≠0),map_zero]
   have cne : planeMap (D.gj 0)≠0 := fun h=>cN (by rw[h,map_zero])
   have ev:=even70 x (mul_ne_zero (nz _ bn) cne) dr
   rw [map_mul,ord_mul x (en70 (nz _ bn)) cN] at ev
   change (B+C)%2=0 at ev
   let rr:=2*max 0 (max (-W) (max (B+C) (max (B+2*P-A) (2*P-Q))))
   refine ⟨P,rr,?_,?_,?_,?_,?_,elt,?_,?_⟩ <;>
     unfold rr <;> (try unfold tri77) <;> clear * - e₁ e₂ ev <;> omega
  have rN := en70 (nz _ Rz)
  let R := Data.atX x (planeMap r)
  have pT := tri_ord77 x (mul_ne_zero an (pow_ne_zero 2 rN))
    (mul_ne_zero bN (pow_ne_zero 2 pN)) (mul_ne_zero cN (pow_ne_zero 2 qN)) pl
  rw [oC,ord_mul x an (pow_ne_zero 2 rN),ord_mul x bN (pow_ne_zero 2 pN),
    ord_pow x rN,ord_pow x pN] at pT
  have kT := tri_ord77 x (pow_ne_zero 2 pN) (mul_ne_zero qN rN) kn2 krel
  rw [oK,ord_pow x pN,ord_mul x qN rN] at kT
  obtain ⟨rr,rw,rh,rj⟩:=rv Rz
  exact ⟨P,R,rr,even70 x (nz _ Rz) rf,rw,rh,rj,elt,pT,kT⟩

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => (extend (algebraMap K L))

private theorem sqInj77 {a b:E} (h:a^2=b^2):a=b :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun z=>z.trans (CharTwo.neg_eq _))

theorem apCompanionCap77 (d:Data) {b e:E} (bn:b≠0) (he:e^2=d.Q*d.o)
    (lam:d.lam=planeMap (C (Ndom.coeff 1)))
    (source:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (qd:rationalDerivative d.Q=0) (fl:rationalDerivative (d.R*d.T)=0)
    (ed:rationalDerivative e≠0) :
    let u:=rationalDerivative (e/d.o)
    u≠0 ∧ 4*spatialDegree u≤spatialDegree b-2*spatialDegree d.o ∧
      2*spatialDegree u+2≤spatialDegree d.u-spatialDegree d.o-2*spatialDegree d.T := by
  have ud:rationalDerivative d.u=0:=by rw[d.rel,ufR,ugO,ugO,d.od,qd,uhJ,uhJ];ring
  have rt:rationalDerivative (d.R/d.T)=0:=by rw [uv7 _ _ d.tn,←ugO,fl,zero_div]
  obtain ⟨U,Uright,un,zn,us,zs,rel,ds,caps⟩:=uxZ.oddCompanion77
    d.qn d.onz d.un d.tn bn d.ln d.ld qd d.od ud rt d.rel source
  have er:e/d.o=U := sqInj77 ((apLeftQuotient77 d he).1.trans us.symm)
  have ne : rationalDerivative (e/d.o)≠0 := fun z=>ed (by rw[(apLeftQuotient77 d he).2,z,mul_zero])
  have cap := caps (by rwa [←er])
  rw [←er] at cap
  have room:=apSourceDegree77 d lam source
  rw [max_eq_right (by omega : 0≤spatialDegree b-2*spatialDegree d.o)] at cap
  exact ⟨ne,cap.1,cap.2⟩

theorem apCompanionOrders77 (d:Data) (x:L) {e:E} (he:e^2=d.Q*d.o)
    (qd:rationalDerivative d.Q=0) (fl:rationalDerivative (d.R*d.T)=0)
    (ed:rationalDerivative e≠0) (vf:rationalDerivative d.V=0) (kf:rationalDerivative d.k=0) :
    let g:=atX x (rationalDerivative (e/d.o))
    let o:=atX x d.o
    let Q:=atX x d.Q
    let U:=(Q-o)/2
    let J:=(atX x d.V-atX x d.k-o)/2-atX x d.P+atX x d.k
    g%2=0 ∧ (2*(g/2)≥U-U%2 ∧ (U%2=1→2*(g/2)=U-1)) ∧
      (2*(g/2)≥J-J%2 ∧ (J%2=1→2*(g/2)=J-1)) := by
  let U := e/d.o
  let J := d.R/d.T+U
  let G := atX x (rationalDerivative U)
  have du:rationalDerivative U≠0:=fun h=>ed (by rw[(apLeftQuotient77 d he).2,h,mul_zero])
  have U0:U≠0:=fun h=>du (by rw[h,umm])
  have rt:rationalDerivative (d.R/d.T)=0:=by rw [uv7 _ _ d.tn,←ugO,fl,zero_div]
  have dj:rationalDerivative J=rationalDerivative U:=by unfold J;rw[ufR,rt,zero_add]
  have J0:J≠0:=fun h=>du (by rw[←dj,h,umm])
  have u2:U^2=d.Q/d.o:=(apLeftQuotient77 d he).1
  have den:d.o*d.T^2≠0:=mul_ne_zero d.onz (pow_ne_zero _ d.tn)
  have j2:J^2=d.u/(d.o*d.T^2):=by
    unfold J
    rw [add_pow_char _ _ 2,u2,d.rel,div_pow]
    field_simp [d.onz,d.tn]
  have eUd : ext (d.Q/d.o)=ext d.Q / ext d.o := map_div₀ ext _ _
  have eJd : ext (d.u/(d.o*d.T^2))=ext d.u / (ext d.o*(ext d.T)^2) := by
    rw [map_div₀,map_mul,map_pow]
  have uh := congrArg (fun z => ord x (ext z)) u2
  have jh := congrArg (fun z => ord x (ext z)) j2
  change ord x (ext (U^2))=ord x (ext (d.Q/d.o)) at uh
  change ord x (ext (J^2))=ord x (ext (d.u/(d.o*d.T^2))) at jh
  rw [eUd,map_pow,ord_pow x (en70 U0),ord_div x (en70 d.qn) (en70 d.onz)] at uh
  rw [eJd,map_pow,ord_pow x (en70 J0),
      ord_div x (en70 d.un) (mul_ne_zero (en70 d.onz) (pow_ne_zero 2 (en70 d.tn))),
      ord_mul x (en70 d.onz) (pow_ne_zero 2 (en70 d.tn)),ord_pow x (en70 d.tn)] at jh
  change 2*atX x U=atX x d.Q-atX x d.o at uh
  change 2*atX x J=atX x d.u-(atX x d.o+2*atX x d.T) at jh
  have kv : atX x d.V=atX x d.k+atX x d.u := by
    unfold Data.V atX
    rw [map_mul,ord_mul x (en70 d.kn) (en70 d.un)]
  have pV := d.atP x
  have eqU:atX x U=(atX x d.Q-atX x d.o)/2:=by clear * - uh;omega
  have eqJ:atX x J=(atX x d.V-atX x d.k-atX x d.o)/2-atX x d.P+atX x d.k:=by
    clear * - jh kv pV
    omega
  have e1:=derivOrd77 x U0 du
  have e2:=derivOrd77 x J0 (by rwa [dj])
  rw [dj,eqJ] at e2
  rw [eqU] at e1
  have flat : rationalDerivative (rationalDerivative U)=0 := by
    change rationalDerivative ((rationalOdd U)^2)=0
    exact uhJ _
  exact ⟨even70 x du flat,e1,e2⟩

theorem apModeOrder77 (d:Data) (x:L) {c e g:E}
    (hc:c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam)
    (gd:rationalDerivative g=0) (qd:rationalDerivative d.Q=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ed:rationalDerivative e≠0) :
    let o:=atX x d.o
    let G:=atX x (rationalDerivative (e/d.o))
    let ap:=atX x (rationalDerivative (d.a*d.P))
    let cr:=atX x (rationalDerivative (c*d.R))
    let R:=atX x d.R
    let P:=atX x d.P
    (2*((ap+R-P)/2)≥atX x d.a+R-(atX x d.a+R)%2 ∧
      ((atX x d.a+R)%2=1→2*((ap+R-P)/2)=atX x d.a+R-1)) ∧
    (rationalDerivative (c*d.R)=0 → o+G=ap+R-P) ∧
    (rationalDerivative (c*d.R)≠0 → tri77 cr (o+G+2*R) (ap+3*R-P)) := by
  have gn:g≠0:=fun z=>d.ln (by rw[←gl,z,zero_pow (by decide : (2:ℕ)≠0)])
  have ur:rationalDerivative (e/d.o)≠0:=fun z=>ed (by rw[(apLeftQuotient77 d he).2,z,mul_zero])
  obtain ⟨line,bridge⟩:=d.apLink75 gl qd gd kd fl he hc
  have nr:rationalDerivative (d.a*d.R)≠0:=fun h=>mul_ne_zero np d.rn (by rw[bridge,h,zero_mul])
  have eg := congrArg (atX x) gl
  unfold atX at eg
  rw[map_pow,ord_pow x (en70 gn),d.lo] at eg
  have g0:ord x (ext g)=0:=by clear * - eg;omega
  have b := congrArg (atX x) bridge
  unfold atX at b
  rw[map_mul,map_mul,ord_mul x (en70 np) (en70 d.rn),ord_mul x (en70 nr) (en70 d.pn)] at b
  have ea:atX x (rationalDerivative (d.a*d.R))=
      atX x (rationalDerivative (d.a*d.P))+atX x d.R-atX x d.P:=by
    change atX x (rationalDerivative (d.a*d.P))+atX x d.R =
      atX x (rationalDerivative (d.a*d.R))+atX x d.P at b
    clear * - b
    omega
  have hx:=derivOrd77 x (mul_ne_zero d.an d.rn) nr
  have ar0:atX x (d.a*d.R)=atX x d.a+atX x d.R:=by unfold atX;rw[map_mul,ord_mul x (en70 d.an) (en70 d.rn)]
  rw [ar0,ea] at hx
  let LTerm:=rationalDerivative e*d.R^2
  let RTerm:=g*d.R^2*rationalDerivative (d.a*d.R)
  have ltn:LTerm≠0:=mul_ne_zero ed (pow_ne_zero _ d.rn)
  have rtn:RTerm≠0:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero _ d.rn)) nr
  have le : ord x (ext LTerm)=atX x d.o+atX x (rationalDerivative (e/d.o))+2*atX x d.R:=by
    unfold LTerm atX
    rw [(apLeftQuotient77 d he).2,map_mul,map_mul,map_pow,
      ord_mul x (mul_ne_zero (en70 d.onz) (en70 ur)) (pow_ne_zero 2 (en70 d.rn)),
      ord_mul x (en70 d.onz) (en70 ur),ord_pow x (en70 d.rn)]
    norm_num
  have re : ord x (ext RTerm)=atX x (rationalDerivative (d.a*d.P))+3*atX x d.R-atX x d.P:=by
    unfold RTerm
    rw [map_mul,map_mul,map_pow,ord_mul x (mul_ne_zero (en70 gn) (pow_ne_zero 2 (en70 d.rn))) (en70 nr),
      ord_mul x (en70 gn) (pow_ne_zero 2 (en70 d.rn)),ord_pow x (en70 d.rn),g0,zero_add]
    change 2*atX x d.R+atX x (rationalDerivative (d.a*d.R))=_
    rw [ea]
    ring
  refine ⟨hx,?_,?_⟩
  ·intro z
   have tr:LTerm=RTerm:=(eq_neg_of_add_eq_zero_left (z ▸ line.symm)).trans (CharTwo.neg_eq _)
   have h:=congrArg (fun y=>ord x (ext y)) tr
   rw [le,re] at h
   clear * - h
   omega
  ·intro nz
   have tr:ext LTerm+ext RTerm=ext (rationalDerivative (c*d.R)):=by rw [←map_add,←line]
   have e:=tri_ord77 x (en70 ltn) (en70 rtn) (en70 nz) tr
   rw [le,re] at e
   change tri77 _ _ (atX x (rationalDerivative (c*d.R))) at e
   unfold tri77 at e ⊢
   clear * - e
   omega

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option linter.unusedVariables false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "ext" => (extend (algebraMap K L))

theorem apBothNative77 (cut:APCutBoth77) {D : ubN} (d : Data) (x : L) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (qf : rationalDerivative d.Q = 0) (kf : rationalDerivative d.k = 0)
    (fl : rationalDerivative (d.R*d.T)=0)
    {i l j : ℤ} (site : d.Site x i l)
    (di:i=uem D x) (dl:l=ucY D x) (dj:j=uk3 D x) (disj:l=0∨j=0)
    (cap:∀ i:BinaryIRSProfile.Index,D.k i≤3)
    (lam:d.lam=planeMap (C (Ndom.coeff 1)))
    (s : ubh D) (wn : planeValue s ≠ 0)
    {γ:E} (gn : γ≠0) (gOrd:Data.atX x γ=0)
    (bridge:d.Q*planeValue s+planeMap p=planeMap Ndom*d.a*(γ*d.R)^2)
    (strong:Data.Strong75 (Data.atX x d.a) (Data.atX x d.k) (Data.atX x d.V)
      (Data.atX x d.R) (Data.atX x d.Q) i l)
    (vf:rationalDerivative d.V=0)
    (credit : j=0 ∨ j=1 ∧ 4-3*l≤Data.atX x d.k ∧ 4-3*l≤Data.atX x d.P ∧
      4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R)))
    {c e g : E}
    (hc : c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ed:rationalDerivative e≠0)
    (cNon:rationalDerivative (c*d.R)≠0) :
    0≤23477270*(Data.atX x d.a-Data.atX x d.a%2)+270439764*Data.atX x d.o+105510478*Data.atX x d.V+525113542*Data.atX x d.P-540879536*Data.atX x d.R-424659342*i+1999999992*l-1805873972*j-270439764*Data.atX x d.k+270439764*(Data.atX x (rationalDerivative (e/d.o)))+18916*uxZ.exceptionalSite77 D x+270439768*Data.atX x (rationalDerivative (c*d.R)) := by
  let a := Data.atX x d.a
  let ho := Data.atX x d.o
  let P := Data.atX x d.P
  let V := Data.atX x d.V
  let R := Data.atX x d.R
  let k := Data.atX x d.k
  let Q := Data.atX x d.Q
  let ap := Data.atX x (rationalDerivative (d.a*d.P))
  let cr := Data.atX x (rationalDerivative (c*d.R))

  let G := Data.atX x (rationalDerivative (e/d.o))
  let M := Data.atX x (planeMap Ndom)
  let fo := Data.atX x (udN D)
  let B := Data.atX x (planeMap (D.gj 1))
  let C0 := Data.atX x (planeMap (D.gj 0))
  let W := Data.atX x (planeValue s)
  let ex := uxZ.exceptionalSite77 D x
  let F := max 0 (-(a+2*R))
  have cn : c ≠ 0 := fun z => d.kn (by rw [←hc,z,zero_pow (by decide)])
  have sc : 2*ord x (ext c)=k := by
    have h:=congrArg (fun v=>ord x (ext v)) hc
    rw [map_pow,ord_pow x (en70 cn)] at h
    exact_mod_cast h
  have qpar:Q%2=0:=even70 x d.qn qf
  have opar:ho%2=0:=even70 x d.onz d.od
  have kpar:k%2=0:=site.ek
  have vpar:V%2=0:=site.ev
  have pR:(P+R)%2=0:=by
    have fr:rationalDerivative (d.R*d.P)=0:=by
      rw [Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kf,fl]
      ring
    have par:=even70 x (mul_ne_zero d.rn d.pn) fr
    rw [map_mul,ord_mul x (en70 d.rn) (en70 d.pn),add_comm] at par
    exact par
  have apar:ap%2=0:=by
    apply even70 x np
    change rationalDerivative ((rationalOdd (d.a*d.P))^2)=0
    exact uhJ _
  obtain ⟨Gpar,dU,dJ⟩:=d.apCompanionOrders77 x he qf fl ed vf kf
  change G%2=0 at Gpar
  change 2*(G/2)≥(Q-ho)/2-((Q-ho)/2)%2 ∧
    (((Q-ho)/2)%2=1→2*(G/2)=(Q-ho)/2-1) at dU
  change 2*(G/2)≥((V-k-ho)/2-P+k)-((V-k-ho)/2-P+k)%2 ∧
    (((V-k-ho)/2-P+k)%2=1→2*(G/2)=((V-k-ho)/2-P+k)-1) at dJ
  obtain ⟨dAR,cr0,cr1⟩:=d.apModeOrder77 x hc he gl gd qf kf fl np ed
  change 2*((ap+R-P)/2)≥a+R-(a+R)%2 ∧
    ((a+R)%2=1→2*((ap+R-P)/2)=a+R-1) at dAR
  have da:=derivOrd77 x (mul_ne_zero d.an d.pn) np
  simp only [Data.atX,map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at da
  change 2*(ap/2)≥a+P-(a+P)%2 ∧ ((a+P)%2=1→2*(ap/2)=a+P-1) at da
  obtain ⟨m0,m1,ex0,ex1,b1⟩:=domainOrders77 D x cap bn
  change 0≤M at m0
  change M≤1 at m1
  change 0≤ex at ex0
  change ex≤M-ucY D x-uk3 D x at ex1
  rw [←dl,←dj] at ex1
  change M=1→ucY D x=0→1+2*uk3 D x≤B at b1
  rw [←dl,←dj] at b1
  obtain ⟨fo0,fo1,triSource⟩:=sourcePolynomialOrders77 d x q qd od lam bn q2 site.ho site.hq
  change 0≤fo at fo0
  change fo≤2*ho+1 at fo1
  change tri77 fo (M+2*ho) (2*Q) at triSource
  have fo_eq : B=fo+M-a := by
    have bn' : udN D≠0 := by
      unfold udN
      exact div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
    have line : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D := by
      rw [udN,mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
    have line' : ext d.a*ext (planeMap (D.gj 1))=ext (planeMap Ndom)*ext (udN D) := by
      simpa only [ad,map_mul] using congrArg ext line
    have v := congrArg (ord x) line'
    rw [ord_mul x (en70 d.an) (en70 (nz _ bn)),ord_mul x (en70 Mn) (en70 bn')] at v
    change a+B=M+fo at v
    clear * - v
    omega
  have B0:0≤B:=by unfold B Data.atX;rw[ucj];positivity
  obtain ⟨rat,m,_,mEq,rat1,ratT,_,_⟩:=sourceRatOrder77 d x q ad qd od bn q2
  have ratM:rat=M∨2*(R-P+k)≤0:=by
    rw [mEq] at ratT
    have rt : 0 < R-P+k → rat = M := ratT
    clear * - rt
    omega
  have qn : q ≠ 0 := fun z => d.qn (by rw [qd,z,map_zero])
  obtain ⟨pd,rd,rd0,rdpar,rdW,_,_,tPl,tF,tK⟩:=rawOrdTriple77 d x p q r ad qd kd bn p2 q2 r2 s wn gn gOrd bridge (rflat77 qd qn qf kf kd)
  change 0≤2*rd+W at rdW
  change tri77 pd (Q+W) (a+M+2*R) at tPl
  change tri77 (a+2*rd) (B+2*pd) (C0+2*Q) at tF
  change tri77 (2*pd) (Q+rd) (k+2*M) at tK
  obtain ⟨Ac,Bc,Ac0,Acpar,As⟩:=planeCoefficientOrders77 s x q bn qn wn q2
  have atmp:Data.atX x (planeMap (D.gj 2))=a:=congrArg (Data.atX x) ad.symm
  rw [atmp] at As
  have ⟨flag,As'⟩:∃ flag:ℤ,
    (flag≤0 ∧ 2*(Ac/2)≥a+W-(a+W)%2 ∧ ((a+W)%2≠1∨2*(Ac/2)=a+W-1))∨
      (¬(flag≤0) ∧ (a+W)%2=0) := by
    rcases As with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨0,.inl ⟨by decide,h.1,by omega⟩⟩
    · exact ⟨1,.inr ⟨by decide,h⟩⟩
  have c0:0≤C0:=by unfold C0 Data.atX;rw[ucj];positivity
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
  change min (ho+2*R) (Q+2*(P-k))≤V-k at u1
  change min (V-k) (Q+2*(P-k))≤ho+2*R at u2
  change min (V-k) (ho+2*R)≤Q+2*(P-k) at u3
  change min k (2*a+4*R)≤Q+(V-k) at v1
  change min (Q+(V-k)) (2*a+4*R)≤k at v2
  have lo:=site.lo
  have li:=site.sub
  have i01:=site.one
  have hA:0≤a:=site.ha
  have hAo:a≤2*ho+2:=site.keep71
  have reg:i=1→a=1→V= -4→0≤R:=site.reg
  have hv:i≤2*V+8*l+a:=site.hv
  have fj:2*F≤a-a%2+2*l:=site.fj
  have qa:a-a%2≤2*Q:=site.qord
  have ht:-3*l≤P:=site.ht
  have payP:4*j-3*l≤P:=by
    clear * - ht credit
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega
  have payV:i+8*j≤2*V+8*l+a:=by
    clear * - fj credit li lo hv
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega

  have hk : -2*l≤k:=site.hk
  have q0 : 0≤Q:=site.hq
  have o0 : 0≤ho:=site.ho
  have v0 : -4*l≤V+F:=site.v0
  have payK: j≤0∨4-3*l≤k:=by clear * - credit; omega
  have payF:4*j-4*l≤V+F:=by clear * - credit v0 lo; omega
  have pole:2*F≤k+4:=strong.1.1
  have poleL:0≤a+2*R+F:=by
    have h:=le_max_right 0 (-(a+2*R))
    change -(a+2*R)≤F at h
    clear * - h
    omega
  have poleR:F≤0∨0≤ -a-2*R-F:=by
    simp only [F,max_def]
    split <;> omega
  have marks:(i=0∧l=0∧j=0)∨(i=0∧l=1∧j=0)∨(i=1∧l=1∧j=0)∨(i=0∧l=0∧j=1):=by
    clear * - lo li i01 disj credit
    have j01 : j=0∨j=1:=credit.imp_right And.left
    clear credit
    omega
  have cPar:cr%2=0:=by
    apply even70 x cNon
    change rationalDerivative ((rationalOdd (c*d.R))^2)=0
    exact uhJ _
  have cOrd:=derivOrd77 x (mul_ne_zero cn d.rn) cNon
  simp only [Data.atX,map_mul,ord_mul x (en70 cn) (en70 d.rn)] at cOrd
  change 2*(cr/2)≥ord x (ext c)+R-(ord x (ext c)+R)%2 ∧
    ((ord x (ext c)+R)%2=1→2*(cr/2)=ord x (ext c)+R-1) at cOrd
  have cTri:=cr1 cNon
  change tri77 cr (ho+G+2*R) (ap+3*R-P) at cTri
  have hkR:R=R:=rfl
  exact apBothLogic77 cut a ho P V R k Q ap cr G M fo B C0 W ex F i l j rat pd rd Ac flag (ord x (ext c))
    marks hA hk kpar payP pR payK payV vpar fj payF poleL poleR reg i01 q0 u1 opar qpar u3 v1 v2 rat1 ratM ex0 ex1 fo0 fo1 b1 fo_eq c0 tPl tF rdpar tK Ac0 As' Acpar dAR Gpar apar cOrd cPar sc dU dJ cTri

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data

open Polynomial ubl ucB ucP ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

theorem sumAPBill77 (d : Data) (D : ubN) (ad : d.a = planeMap (D.gj 2))
    (cap : ∀ i, D.k i ≤ 3) {U C : E} (un : U ≠ 0) (cn : C ≠ 0)
    {wa wz wo wv wp wr wi wl wj wk wu wx wc : ℤ}
    (wl0 : 0 ≤ wl)
    (row : ∀ x : L,
      0 ≤ wa*atX x d.a + wz*(atX x d.a%2) + wo*atX x d.o + wv*atX x d.V +
        wp*atX x d.P + wr*atX x d.R + wi*uem D x + wl*ucY D x + wj*uk3 D x +
        wk*atX x d.k + wu*atX x U + wx*uxZ.exceptionalSite77 D x + wc*atX x C) :
    0 ≤ wa*spatialDegree d.a + wz*((uby.denominator (D.gj 2)).natDegree : ℤ) +
      wo*spatialDegree d.o + wv*spatialDegree d.V + wp*spatialDegree d.P + wr*spatialDegree d.R +
      wi*(D.n1 : ℤ) + wl*((D.n0 : ℤ)+D.n1) + wj*(D.n3 : ℤ) + wk*spatialDegree d.k +
      wu*spatialDegree U + wx*(ucu.nativeExceptional D : ℤ) + wc*spatialDegree C := by
  let core := ui8 D ∪ (uqV D ∪ (((D.gj 2).map jK).roots.toFinset ∪ uxZ.exceptionalSiteSet77 D))
  let funcs : Finset E := {d.a,d.o,d.V,d.P,d.R,d.k,U,C}
  let S := core ∪ funcs.biUnion (fun f=>support (ext f))
  have half : core ⊆ S := Finset.subset_union_left
  have si := urE D S (Finset.subset_union_left.trans half)
  have sj := u8w D cap S ((Finset.subset_union_left.trans Finset.subset_union_right).trans half)
  have sl := umP D S
  rw [Nat.cast_add] at sl
  have cover : ((D.gj 2).map jK).roots.toFinset ⊆ S :=
    ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans half
  have exCover : uxZ.exceptionalSiteSet77 D ⊆ S :=
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)).trans half
  have so : (∑ x ∈ S, ord x (ext d.a) % 2) = ((uby.denominator (D.gj 2)).natDegree : ℤ) := by
    rw [ad,unq jK (D.gj 2) D.ucc S cover,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [ucj]
    omega
  have deg (f : E) (fn : f ≠ 0) (hf : f ∈ funcs) :
      (∑ x ∈ S, ord x (ext f)) = spatialDegree f := by
    apply ujZ _ fn S
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,hx⟩)
  have sa := deg d.a d.an (by simp[funcs])
  have sb := deg d.o d.onz (by simp[funcs])
  have sv := deg d.V d.vn (by simp[funcs])
  have sp := deg d.P d.pn (by simp[funcs])
  have sr := deg d.R d.rn (by simp[funcs])
  have sk := deg d.k d.kn (by simp[funcs])
  have su := deg U un (by simp[funcs])
  have sc := deg C cn (by simp[funcs])
  have sx := uxZ.exceptionalSiteSum77 D S exCover
  have summed := Finset.sum_le_sum (s:=S) (fun x _=>row x)
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,←Finset.mul_sum,atX,
    sa,sb,sv,sp,sr,sk,su,sc,si,sj,so,sx] at summed
  have lm := mul_le_mul_of_nonneg_left sl wl0
  linarith only [summed, lm]

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option linter.unusedVariables false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "ext" => (extend (algebraMap K L))

theorem apRightZeroNative77 (cut:APCutRightZero77) {D : ubN} (d : Data) (x : L) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (qf : rationalDerivative d.Q = 0) (kf : rationalDerivative d.k = 0)
    (fl : rationalDerivative (d.R*d.T)=0)
    {i l j : ℤ} (site : d.Site x i l)
    (di:i=uem D x) (dl:l=ucY D x) (dj:j=uk3 D x) (disj:l=0∨j=0)
    (cap:∀ i:BinaryIRSProfile.Index,D.k i≤3)
    (lam:d.lam=planeMap (C (Ndom.coeff 1)))
    (s : ubh D) (wn : planeValue s ≠ 0)
    {γ:E} (gn : γ≠0) (gOrd:Data.atX x γ=0)
    (bridge:d.Q*planeValue s+planeMap p=planeMap Ndom*d.a*(γ*d.R)^2)
    (strong:Data.Strong75 (Data.atX x d.a) (Data.atX x d.k) (Data.atX x d.V)
      (Data.atX x d.R) (Data.atX x d.Q) i l)
    (vf:rationalDerivative d.V=0)
    (credit : j=0 ∨ j=1 ∧ 4-3*l≤Data.atX x d.k ∧ 4-3*l≤Data.atX x d.P ∧
      4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R)))
    {c e g : E}
    (hc : c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ed:rationalDerivative e≠0)
    (cZero:rationalDerivative (c*d.R)=0) :
    0≤6929832*(Data.atX x d.a-Data.atX x d.a%2)+259100646*Data.atX x d.o+262855212*Data.atX x d.V+330655408*Data.atX x d.P-184649422*Data.atX x d.R-129550320*Data.atX x d.k-336378118*i+1999999992*l-1927780440*j+259100646*(Data.atX x (rationalDerivative (e/d.o)))+8080*uxZ.exceptionalSite77 D x := by
  let a := Data.atX x d.a
  let ho := Data.atX x d.o
  let P := Data.atX x d.P
  let V := Data.atX x d.V
  let R := Data.atX x d.R
  let k := Data.atX x d.k
  let Q := Data.atX x d.Q
  let ap := Data.atX x (rationalDerivative (d.a*d.P))
  let cr := Data.atX x (rationalDerivative (c*d.R))

  let G := Data.atX x (rationalDerivative (e/d.o))
  let M := Data.atX x (planeMap Ndom)
  let fo := Data.atX x (udN D)
  let B := Data.atX x (planeMap (D.gj 1))
  let C0 := Data.atX x (planeMap (D.gj 0))
  let W := Data.atX x (planeValue s)
  let ex := uxZ.exceptionalSite77 D x
  let F := max 0 (-(a+2*R))
  have cn : c ≠ 0 := fun z => d.kn (by rw [←hc,z,zero_pow (by decide)])
  have sc : 2*ord x (ext c)=k := by
    have h:=congrArg (fun v=>ord x (ext v)) hc
    rw [map_pow,ord_pow x (en70 cn)] at h
    exact_mod_cast h
  have qpar:Q%2=0:=even70 x d.qn qf
  have opar:ho%2=0:=even70 x d.onz d.od
  have kpar:k%2=0:=site.ek
  have vpar:V%2=0:=site.ev
  have pR:(P+R)%2=0:=by
    have fr:rationalDerivative (d.R*d.P)=0:=by
      rw [Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kf,fl]
      ring
    have par:=even70 x (mul_ne_zero d.rn d.pn) fr
    rw [map_mul,ord_mul x (en70 d.rn) (en70 d.pn),add_comm] at par
    exact par
  have apar:ap%2=0:=by
    apply even70 x np
    change rationalDerivative ((rationalOdd (d.a*d.P))^2)=0
    exact uhJ _
  obtain ⟨Gpar,dU,dJ⟩:=d.apCompanionOrders77 x he qf fl ed vf kf
  change G%2=0 at Gpar
  change 2*(G/2)≥(Q-ho)/2-((Q-ho)/2)%2 ∧
    (((Q-ho)/2)%2=1→2*(G/2)=(Q-ho)/2-1) at dU
  change 2*(G/2)≥((V-k-ho)/2-P+k)-((V-k-ho)/2-P+k)%2 ∧
    (((V-k-ho)/2-P+k)%2=1→2*(G/2)=((V-k-ho)/2-P+k)-1) at dJ
  obtain ⟨dAR,cr0,cr1⟩:=d.apModeOrder77 x hc he gl gd qf kf fl np ed
  change 2*((ap+R-P)/2)≥a+R-(a+R)%2 ∧
    ((a+R)%2=1→2*((ap+R-P)/2)=a+R-1) at dAR
  have da:=derivOrd77 x (mul_ne_zero d.an d.pn) np
  simp only [Data.atX,map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at da
  change 2*(ap/2)≥a+P-(a+P)%2 ∧ ((a+P)%2=1→2*(ap/2)=a+P-1) at da
  obtain ⟨m0,m1,ex0,ex1,b1⟩:=domainOrders77 D x cap bn
  change 0≤M at m0
  change M≤1 at m1
  change 0≤ex at ex0
  change ex≤M-ucY D x-uk3 D x at ex1
  rw [←dl,←dj] at ex1
  change M=1→ucY D x=0→1+2*uk3 D x≤B at b1
  rw [←dl,←dj] at b1
  obtain ⟨fo0,fo1,triSource⟩:=sourcePolynomialOrders77 d x q qd od lam bn q2 site.ho site.hq
  change 0≤fo at fo0
  change fo≤2*ho+1 at fo1
  change tri77 fo (M+2*ho) (2*Q) at triSource
  have fo_eq : B=fo+M-a := by
    have bn' : udN D≠0 := by
      unfold udN
      exact div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
    have line : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D := by
      rw [udN,mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn,map_mul]
    have line' : ext d.a*ext (planeMap (D.gj 1))=ext (planeMap Ndom)*ext (udN D) := by
      simpa only [ad,map_mul] using congrArg ext line
    have v := congrArg (ord x) line'
    rw [ord_mul x (en70 d.an) (en70 (nz _ bn)),ord_mul x (en70 Mn) (en70 bn')] at v
    change a+B=M+fo at v
    clear * - v
    omega
  have B0:0≤B:=by unfold B Data.atX;rw[ucj];positivity
  obtain ⟨rat,m,_,mEq,rat1,ratT,_,_⟩:=sourceRatOrder77 d x q ad qd od bn q2
  have ratM:rat=M∨2*(R-P+k)≤0:=by
    rw [mEq] at ratT
    have rt : 0 < R-P+k → rat = M := ratT
    clear * - rt
    omega
  have qn : q ≠ 0 := fun z => d.qn (by rw [qd,z,map_zero])
  obtain ⟨pd,rd,rd0,rdpar,rdW,_,_,tPl,tF,tK⟩:=rawOrdTriple77 d x p q r ad qd kd bn p2 q2 r2 s wn gn gOrd bridge (rflat77 qd qn qf kf kd)
  change 0≤2*rd+W at rdW
  change tri77 pd (Q+W) (a+M+2*R) at tPl
  change tri77 (a+2*rd) (B+2*pd) (C0+2*Q) at tF
  change tri77 (2*pd) (Q+rd) (k+2*M) at tK
  obtain ⟨Ac,Bc,Ac0,Acpar,As⟩:=planeCoefficientOrders77 s x q bn qn wn q2
  have atmp:Data.atX x (planeMap (D.gj 2))=a:=congrArg (Data.atX x) ad.symm
  rw [atmp] at As
  have ⟨flag,As'⟩:∃ flag:ℤ,
    (flag≤0 ∧ 2*(Ac/2)≥a+W-(a+W)%2 ∧ ((a+W)%2≠1∨2*(Ac/2)=a+W-1))∨
      (¬(flag≤0) ∧ (a+W)%2=0) := by
    rcases As with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨0,.inl ⟨by decide,h.1,by omega⟩⟩
    · exact ⟨1,.inr ⟨by decide,h⟩⟩
  have c0:0≤C0:=by unfold C0 Data.atX;rw[ucj];positivity
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
  change min (ho+2*R) (Q+2*(P-k))≤V-k at u1
  change min (V-k) (Q+2*(P-k))≤ho+2*R at u2
  change min (V-k) (ho+2*R)≤Q+2*(P-k) at u3
  change min k (2*a+4*R)≤Q+(V-k) at v1
  change min (Q+(V-k)) (2*a+4*R)≤k at v2
  have lo:=site.lo
  have li:=site.sub
  have i01:=site.one
  have hA:0≤a:=site.ha
  have hAo:a≤2*ho+2:=site.keep71
  have reg:i=1→a=1→V= -4→0≤R:=site.reg
  have hv:i≤2*V+8*l+a:=site.hv
  have fj:2*F≤a-a%2+2*l:=site.fj
  have qa:a-a%2≤2*Q:=site.qord
  have ht:-3*l≤P:=site.ht
  have payP:4*j-3*l≤P:=by
    clear * - ht credit
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega
  have payV:i+8*j≤2*V+8*l+a:=by
    clear * - fj credit li lo hv
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega

  have hk : -2*l≤k:=site.hk
  have q0 : 0≤Q:=site.hq
  have o0 : 0≤ho:=site.ho
  have v0 : -4*l≤V+F:=site.v0
  have payK: j≤0∨4-3*l≤k:=by clear * - credit; omega
  have payF:4*j-4*l≤V+F:=by clear * - credit v0 lo; omega
  have pole:2*F≤k+4:=strong.1.1
  have poleL:0≤a+2*R+F:=by
    have h:=le_max_right 0 (-(a+2*R))
    change -(a+2*R)≤F at h
    clear * - h
    omega
  have poleR:F≤0∨0≤ -a-2*R-F:=by
    simp only [F,max_def]
    split <;> omega
  have marks:(i=0∧l=0∧j=0)∨(i=0∧l=1∧j=0)∨(i=1∧l=1∧j=0)∨(i=0∧l=0∧j=1):=by
    clear * - lo li i01 disj credit
    have j01 : j=0∨j=1:=credit.imp_right And.left
    clear credit
    omega
  have arEq:=cr0 cZero
  change ho+G=ap+R-P at arEq
  have rpar:=even70 x (mul_ne_zero cn d.rn) cZero
  rw [map_mul,ord_mul x (en70 cn) (en70 d.rn)] at rpar
  change (ord x (ext c)+R)%2=0 at rpar
  have hkR:R=2*((R+k/2)/2)-k/2:=by clear * - rpar sc kpar; omega
  exact apRightZeroLogic77 cut a ho P V R k Q ap G M fo B C0 W ex F i l j pd rd Ac flag
    marks hA hk kpar payP pR hkR payV vpar payF pole q0 o0 hAo opar u1 qpar u3 v1 v2 ex0 ex1 m1 fo_eq B0 fo1 b1 triSource c0 rd0 tPl tF rdpar tK rdW Ac0 As' Acpar da arEq Gpar dAR apar dU dJ

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "L" => AlgebraicClosure K
local notation "G" => FractionRing L[X]
local notation "ext" => (extend (algebraMap K L))

def SquareAPCutZero77 : Prop :=
  ∀ {zp__0 zp__1 zp__2 zp__3 zp__4 zp__6 zp__10 zp__11 zp__7 zp__5 zp__13 zp__9 zp__14 zp__15 zrat zsiteM zfo zg1 zg0 zrd zpd zapd zcrd:ℤ}
 (h0:(zp__0≥0))
 (h1:((1+(-zp__1))≥0))
 (h2:(((-zp__2)+zp__1)≥0))
 (h3:(zp__3≥0))
 (h4:(((zp__4+(3*zp__1))+((-4)*zp__3))≥0))
 (h5:(((((zp__0+(2*zp__6))+(-zp__2))+(8*zp__1))+((-8)*zp__3))≥0))
 (h6:(((-zp__2)≥0)∨(((-zp__0)≥0)∨((((-2)+zp__0)≥0)∨((((-5)+(-zp__6))≥0)∨(((3+zp__6)≥0)∨(zp__10≥0)))))))
 (h7:(((2+(-zp__0))+(2*zp__11))≥0))
 (h8:((1+(-zp__7))≥0))
 (h9:((zp__5+((-2)*zp__13))≥0))
 (h10:(((-zp__5)+(2*zp__13))≥0))
 (h11:((zp__9+((-2)*zp__14))≥0))
 (h12:(((-zp__9)+(2*zp__14))≥0))
 (h13:((zp__11+((-2)*zp__15))≥0))
 (h14:(((-zp__11)+(2*zp__15))≥0))
 (h15:((((((-zp__11)+(-zp__5))+zp__6)+((-2)*zp__10))≥0)∨(((((-zp__9)+zp__5)+((-2)*zp__4))+zp__6)≥0)))
 (h16:(((((zp__11+zp__5)+(-zp__6))+(2*zp__10))≥0)∨((((((-zp__9)+zp__11)+(2*zp__5))+((-2)*zp__4))+(2*zp__10))≥0)))
 (h17:(((((zp__9+(-zp__5))+(2*zp__4))+(-zp__6))≥0)∨(((((zp__9+(-zp__11))+((-2)*zp__5))+(2*zp__4))+((-2)*zp__10))≥0)))
 (h18:((((zp__9+((-2)*zp__5))+zp__6)≥0)∨(((((((-2)*zp__0)+zp__9)+(-zp__5))+zp__6)+((-4)*zp__10))≥0)))
 (h19:(((((-zp__9)+(2*zp__5))+(-zp__6))≥0)∨(((((-2)*zp__0)+zp__5)+((-4)*zp__10))≥0)))
 (h20:((zp__0-zp__7)≤(2*zp__9)))
 (h21:(((zp__4+zp__10)%2)=0))
 (h22:(zrat≤1))
 (h23:((((zp__10-zp__4)+zp__5)>0)→(zrat=zsiteM)))
 (h24:(((2*zp__9)>(zsiteM+(2*zp__11)))→(zfo=(zsiteM+(2*zp__11)))))
 (h25:(zg1=((zfo+zsiteM)-zp__0)))
 (h26:(zg0≥0))
 (h27:((zrd%2)=0))
 (h28:((((zp__0+(2*zrd))=(zg1+(2*zpd)))∧((zp__0+(2*zrd))≤(zp__0+(2*zrd)))∧((zp__0+(2*zrd))≤(zg1+(2*zpd)))∧((zp__0+(2*zrd))≤(zg0+(2*zp__9))))∨(((zp__0+(2*zrd))=(zg0+(2*zp__9)))∧((zp__0+(2*zrd))≤(zp__0+(2*zrd)))∧((zp__0+(2*zrd))≤(zg1+(2*zpd)))∧((zp__0+(2*zrd))≤(zg0+(2*zp__9))))∨(((zg1+(2*zpd))=(zg0+(2*zp__9)))∧((zg1+(2*zpd))≤(zp__0+(2*zrd)))∧((zg1+(2*zpd))≤(zg1+(2*zpd)))∧((zg1+(2*zpd))≤(zg0+(2*zp__9))))))
 (h29:((((2*zpd)=(zp__9+zrd))∧((2*zpd)≤(2*zpd))∧((2*zpd)≤(zp__9+zrd))∧((2*zpd)≤(zp__5+(2*zsiteM))))∨(((2*zpd)=(zp__5+(2*zsiteM)))∧((2*zpd)≤(2*zpd))∧((2*zpd)≤(zp__9+zrd))∧((2*zpd)≤(zp__5+(2*zsiteM))))∨(((zp__9+zrd)=(zp__5+(2*zsiteM)))∧((zp__9+zrd)≤(2*zpd))∧((zp__9+zrd)≤(zp__9+zrd))∧((zp__9+zrd)≤(zp__5+(2*zsiteM))))))
 (h30:(((2*(zapd/2))≥((zp__0+zp__4)-((zp__0+zp__4)%2)))∧((((zp__0+zp__4)%2)=1)→((2*(zapd/2))=((zp__0+zp__4)-1)))))
 (h31:((((zp__9-zp__11)/2)%2)=0))
 (h32:(((2*(zcrd/2))≥(((zp__5/2)+zp__10)-(((zp__5/2)+zp__10)%2)))∧(((((zp__5/2)+zp__10)%2)=1)→((2*(zcrd/2))=(((zp__5/2)+zp__10)-1)))))
 (h33:(zcrd=((zapd+(3*zp__10))-zp__4)))
 (apEven:zapd%2=0)
 (marks: (zp__2=0∧zp__1=0∧zp__3=0) ∨ (zp__2=0∧zp__1=1∧zp__3=0) ∨
    (zp__2=1∧zp__1=1∧zp__3=0) ∨ (zp__2=0∧zp__1=0∧zp__3=1))
,
  0≤(((((((((0+(37430680*zp__11))+(74861364*zp__6))+(240480587*zp__4))+((-203696854)*zp__10))+((-149722732)*zp__2))+(999999996*zp__1))+((-989626613)*zp__3))+((-37430680)*zp__5))+(74861364*zcrd))

theorem apZeroNative77 (cut : SquareAPCutZero77) {D : ubN} (d : Data) (x : L) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (qf : rationalDerivative d.Q = 0) (kf : rationalDerivative d.k = 0)
    (fl : rationalDerivative (d.R*d.T)=0)
    {i l j : ℤ} (site : d.Site x i l)
    (disj:l=0∨j=0)
    (credit : j=0 ∨ j=1 ∧ 4-3*l≤Data.atX x d.k ∧ 4-3*l≤Data.atX x d.P ∧
      4≤Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R)))
    {c e g : E}
    (hc : c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ez:rationalDerivative e=0) :
    0 ≤ 37430680*Data.atX x d.o+74861364*Data.atX x d.V+240480587*Data.atX x d.P-
      203696854*Data.atX x d.R-149722732*i+999999996*l-989626613*j-
      37430680*Data.atX x d.k+74861364*Data.atX x (rationalDerivative (c*d.R)) := by
  let a := Data.atX x d.a
  let ho := Data.atX x d.o
  let P := Data.atX x d.P
  let V := Data.atX x d.V
  let R := Data.atX x d.R
  let k := Data.atX x d.k
  let Q := Data.atX x d.Q
  let ap := Data.atX x (rationalDerivative (d.a*d.P))
  let cr := Data.atX x (rationalDerivative (c*d.R))
  have cn : c ≠ 0 := fun z => d.kn (by rw [←hc,z,zero_pow (by decide)])
  have en : e ≠ 0 := fun z => mul_ne_zero d.qn d.onz (by rw [←he,z,zero_pow (by decide)])
  have gn : g ≠ 0 := fun z => d.ln (by rw [←gl,z,zero_pow (by decide)])
  have ⟨line,bridge⟩ := d.apLink75 gl qf gd kf fl he hc
  rw [ez,zero_mul,zero_add] at line
  have nr : rationalDerivative (d.a*d.R)≠0 := fun z => mul_ne_zero np d.rn (by rw [bridge,z,zero_mul])
  have nc : rationalDerivative (c*d.R)≠0 := by
    rw [line]
    exact mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) nr
  have og : ord x (ext g)=0 := by
    have h:=congrArg (fun v=>ord x (ext v)) gl
    rw [map_pow,ord_pow x (en70 gn),d.lo] at h
    omega
  have sc : 2*ord x (ext c)=k := by
    have h:=congrArg (fun v=>ord x (ext v)) hc
    rw [map_pow,ord_pow x (en70 cn)] at h
    exact_mod_cast h
  have se : 2*ord x (ext e)=Q+ho := by
    have h:=congrArg (fun v=>ord x (ext v)) he
    rw [map_pow,ord_pow x (en70 en),map_mul,ord_mul x (en70 d.qn) (en70 d.onz)] at h
    exact_mod_cast h
  have q2ord:Q%2=0:=even70 x d.qn qf
  have o2ord:ho%2=0:=even70 x d.onz d.od
  have e2ord:(ord x (ext e))%2=0:=even70 x en ez
  have pR:(P+R)%2=0:=by
    have fr:rationalDerivative (d.R*d.P)=0:=by
      rw [Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kf,fl]
      ring
    have par:=even70 x (mul_ne_zero d.rn d.pn) fr
    rw [map_mul,ord_mul x (en70 d.rn) (en70 d.pn),add_comm] at par
    exact par
  have oqeq:((Q-ho)/2)%2=0:=by clear * - q2ord o2ord e2ord se;omega
  have lhs := congrArg (fun v=>ord x (ext v)) line
  rw [map_mul,map_mul,map_pow,ord_mul x (mul_ne_zero (en70 gn) (pow_ne_zero 2 (en70 d.rn))) (en70 nr),
    ord_mul x (en70 gn) (pow_ne_zero 2 (en70 d.rn)),ord_pow x (en70 d.rn),og,zero_add] at lhs
  have rhs := congrArg (fun v=>ord x (ext v)) bridge
  rw [map_mul,map_mul,ord_mul x (en70 np) (en70 d.rn),ord_mul x (en70 nr) (en70 d.pn)] at rhs
  change cr=2*R+ord x (ext (rationalDerivative (d.a*d.R))) at lhs
  change ap+R=ord x (ext (rationalDerivative (d.a*d.R)))+P at rhs
  have crEq:cr=ap+3*R-P:=by clear * - lhs rhs;omega
  have da:=derivOrd77 x (mul_ne_zero d.an d.pn) np
  simp only [Data.atX,map_mul,ord_mul x (en70 d.an) (en70 d.pn)] at da
  have dc:=derivOrd77 x (mul_ne_zero cn d.rn) nc
  simp only [Data.atX,map_mul,ord_mul x (en70 cn) (en70 d.rn)] at dc
  have dc' : 2*(cr/2)≥k/2+R-(k/2+R)%2 ∧
    ((k/2+R)%2=1→2*(cr/2)=k/2+R-1) := by
    have hc' : ord x (ext c)=k/2 := by clear * - sc;omega
    rw [hc'] at dc
    exact dc
  obtain ⟨rat,m,fo,rM,r1,r2',r3,r4⟩:=sourceRatOrder77 d x q ad qd od bn q2
  have qn : q ≠ 0 := fun z => d.qn (by rw [qd,z,map_zero])
  obtain ⟨pd,rd,rd0,pl,det⟩:=rawOrdPair77 d x p q r ad qd kd bn p2 q2 r2 (rflat77 qd qn qf kf kd)
  have c0:0≤Data.atX x (planeMap (D.gj 0)):=by unfold Data.atX;rw[ucj];positivity
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.squareOrderBounds x
  change min (ho+2*R) (Q+2*(P-k))≤V-k at u1
  change min (V-k) (Q+2*(P-k))≤ho+2*R at u2
  change min (V-k) (ho+2*R)≤Q+2*(P-k) at u3
  change min k (2*a+4*R)≤Q+(V-k) at v1
  change min (Q+(V-k)) (2*a+4*R)≤k at v2
  have lo:=site.lo
  have li:=site.sub
  have i01:=site.one
  have hA:0≤a:=site.ha
  have hAo:a≤2*ho+2:=site.keep71
  have reg:i=1→a=1→V= -4→0≤R:=site.reg
  have hv:i≤2*V+8*l+a:=site.hv
  have fj:2*max 0 (-(a+2*R))≤a-a%2+2*l:=site.fj
  have qa:a-a%2≤2*Q:=site.qord
  have ht:-3*l≤P:=site.ht
  have payP:4*j-3*l≤P:=by
    clear * - ht credit
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega
  have payV:i+8*j≤2*V+8*l+a:=by
    clear * - fj credit li lo hv
    rcases credit with h|⟨h,hk,hp,hc⟩ <;> omega
  have row : 0≤(((((((((0+(37430680*ho))+(74861364*V))+(240480587*P))+((-203696854)*R))+((-149722732)*i))+(999999996*l))+((-989626613)*j))+((-37430680)*k))+(74861364*cr)) := by
    unfold SquareAPCutZero77 at cut
    refine @cut a l i j P V R ho (a%2) k (ord x (ext c)) Q (Q/2) (ho/2)
      rat m fo (Data.atX x (planeMap (D.gj 1))) (Data.atX x (planeMap (D.gj 0))) rd pd ap cr
      hA ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ qa pR r1 r2' r3 r4 c0 rd0 ?_ ?_ ?_ oqeq ?_ crEq ?_ ?_
    · clear * - lo; omega
    · clear * - li; omega
    · clear * - credit; omega
    · clear * - payP; omega
    · clear * - payV; omega
    · clear * - reg i01; omega
    · clear * - hAo; omega
    · clear * -; omega
    · clear * - sc; omega
    · clear * - sc; omega
    · clear * - q2ord; omega
    · clear * - q2ord; omega
    · clear * - o2ord; omega
    · clear * - o2ord; omega
    · clear * - u1; omega
    · clear * - u2; omega
    · clear * - u3; omega
    · clear * - v1; omega
    · clear * - v2; omega
    · exact pl
    · simpa only [rM,tri77] using det
    · exact da
    · exact dc'
    · apply even70 x np
      change rationalDerivative ((rationalOdd (d.a*d.P))^2)=0
      exact uhJ _
    · clear * - lo li i01 disj credit
      have j01 : j=0∨j=1:=credit.imp_right And.left
      clear credit
      omega
  change 0≤37430680*ho+74861364*V+240480587*P-203696854*R-149722732*i+999999996*l-989626613*j-37430680*k+74861364*cr
  linarith only[row]

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
set_option maxRecDepth 5500
set_option maxHeartbeats 6500000
set_option linter.all false

theorem apCutZeroProof77 : SquareAPCutZero77 := by
  unfold SquareAPCutZero77
  intro a l i j P V R O z k ck Q hQ hO rat m fo B C rd pd ap cr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 apEven mk
  let hpr : ℤ := (P+R)/2
  let he : ℤ := (Q-O)/4
  let hap : ℤ := ap/2
  let hrd : ℤ := rd/2
  have eK : k=2*ck := by clear * - h9 h10; omega
  have eO : O=2*hO := by clear * - h13 h14; omega
  have eQ : Q=2*hO+4*he := by clear * - h11 h12 h13 h14 h31 he; omega
  have eP : P=2*hpr-R := by clear * - h21 hpr; omega
  have eAP : ap=2*hap := by clear * - apEven hap; omega
  have eRD : rd=2*hrd := by clear * - h27 hrd; omega
  have eCR : cr=2*hap+4*R-2*hpr := by clear * - eP eAP h33; omega
  have eB : B=fo+m-a:=h25
  rcases mk with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  ·have row := SquareAPCompactu00.cut (zp__0:=a) (zhpr:=hpr) (zp__10:=R) (zp__6:=V) (zho:=hO) (zhk:=ck) (zhe:=he) (zhap:=hap)
     (by clear * - h0 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h4 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h5 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h7 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h15 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h18 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h30 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h32 eK eO eQ eP eAP eRD eCR eB; omega)
   linarith only [row,eK,eO,eP,eAP,eCR]
  ·have row := SquareAPCompactu01.cut (zp__0:=a) (zhpr:=hpr) (zp__10:=R) (zp__6:=V) (zho:=hO) (zhk:=ck) (zhe:=he) (zhap:=hap)
     (by clear * - h0 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h4 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h5 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h7 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h15 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h18 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h30 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h32 eK eO eQ eP eAP eRD eCR eB; omega)
   linarith only [row,eK,eO,eP,eAP,eCR]
  ·let hA : ℤ := (a+R)/2
   let hK : ℤ := (ck+R)/2
   have pa : a=2*hA-R∨a=2*hA-R+1 := by clear * - hA; omega
   have pk : ck=2*hK-R∨ck=2*hK-R+1 := by clear * - hK; omega
   rcases pa with ae|ae <;> rcases pk with ke|ke
   ·have row := SquareAPCompactparu02c0.cut (zhalf0:=hA) (zp__10:=R) (zhpr:=hpr) (zho:=hO) (zhalf1:=hK) (zp__6:=V) (zhe:=he) (zhap:=hap)
      (by clear * - h0 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h4 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h15 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h5 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h7 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h6 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h18 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h32 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h30 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
    linarith only [row,eK,eO,eP,eAP,eCR,ae,ke]
   ·have row := SquareAPCompactparu02c1.cut (zhalf0:=hA) (zp__10:=R) (zhpr:=hpr) (zho:=hO) (zhalf1:=hK) (zp__6:=V) (zhe:=he) (zhap:=hap)
      (by clear * - h0 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h4 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h15 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h5 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h7 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h6 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h18 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h32 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h30 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
    linarith only [row,eK,eO,eP,eAP,eCR,ae,ke]
   ·have row := SquareAPCompactparu02c2.cut (zhalf0:=hA) (zp__10:=R) (zp__7:=z) (zhpr:=hpr) (zrat:=rat) (zp__6:=V) (zho:=hO) (zhe:=he) (zhalf1:=hK) (zsiteM:=m) (zhrd:=hrd) (zpd:=pd) (zfo:=fo) (zg0:=C) (zhap:=hap)
      (by clear * - h0 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h8 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h4 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h22 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h5 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h7 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h19 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h20 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h18 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h23 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h29 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h24 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h26 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h28 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h32 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h30 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
    linarith only [row,eK,eO,eP,eAP,eCR,ae,ke]
   ·have row := SquareAPCompactparu02c3.cut (zhalf0:=hA) (zp__10:=R) (zp__7:=z) (zhpr:=hpr) (zhe:=he) (zhalf1:=hK) (zho:=hO) (zp__6:=V) (zhap:=hap)
      (by clear * - h0 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h8 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h4 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h17 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h15 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h16 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h5 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h7 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h20 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h18 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h32 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
      (by clear * - h30 eK eO eQ eP eAP eRD eCR eB ae ke; omega)
    linarith only [row,eK,eO,eP,eAP,eCR,ae,ke]
  ·have row := SquareAPCompactu03.cut (zp__0:=a) (zhpr:=hpr) (zp__10:=R) (zp__6:=V) (zho:=hO) (zhk:=ck) (zhe:=he) (zhap:=hap)
     (by clear * - h0 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h4 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h5 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h7 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h15 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h18 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h30 eK eO eQ eP eAP eRD eCR eB; omega)
     (by clear * - h32 eK eO eQ eP eAP eRD eCR eB; omega)
   linarith only [row,eK,eO,eP,eAP,eCR]

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]

theorem apNonzeroBudget77 {D : ubN} (d : Data) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (qf : rationalDerivative d.Q = 0) (kf : rationalDerivative d.k = 0)
    (fl : rationalDerivative (d.R*d.T)=0)
    (cap: ∀ x:I,D.k x≤3)
    (sites : ∀ x:L,d.Site x (uem D x) (ucY D x))
    (credit : ∀ x:L,uk3 D x=0 ∨ uk3 D x=1 ∧ 4-3*ucY D x≤atX x d.k ∧
      4-3*ucY D x≤atX x d.P ∧ 4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    {c e g : E} (hc : c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ed:rationalDerivative e≠0)
    (vf:rationalDerivative d.V=0)
    (extra:∀ x:L,Strong75 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R)
      (atX x d.Q) (uem D x) (ucY D x))
    (lam:d.lam=planeMap (C (Ndom.coeff 1)))
    (s:ubh D) (wn:planeValue s≠0) {γ:E} (gn:γ≠0) (gOrd:∀ x:L,atX x γ=0)
    (bridge:d.Q*planeValue s+planeMap p=planeMap Ndom*d.a*(γ*d.R)^2) :
  (∃ U:ℤ, 4*U≤spatialDegree (udN D)-2*spatialDegree d.o ∧
    2*U+2≤spatialDegree d.u-spatialDegree d.o-2*spatialDegree d.T ∧ 0≤6929832*(spatialDegree d.a-((uby.denominator (D.gj 2)).natDegree:ℤ))+259100646*spatialDegree d.o+262855212*spatialDegree d.V+330655408*spatialDegree d.P-184649422*spatialDegree d.R-129550320*spatialDegree d.k-336378118*(D.n1:ℤ)+1999999992*((D.n0:ℤ)+D.n1)-1927780440*(D.n3:ℤ)+259100646*U+8080*(ucu.nativeExceptional D:ℤ)) ∨
  (∃ U J:ℤ, 4*U≤spatialDegree (udN D)-2*spatialDegree d.o ∧
    2*U+2≤spatialDegree d.u-spatialDegree d.o-2*spatialDegree d.T ∧ 2*J≤spatialDegree d.k+2*spatialDegree d.R-2 ∧
    0≤23477270*(spatialDegree d.a-((uby.denominator (D.gj 2)).natDegree:ℤ))+270439764*spatialDegree d.o+105510478*spatialDegree d.V+525113542*spatialDegree d.P-540879536*spatialDegree d.R-424659342*(D.n1:ℤ)+1999999992*((D.n0:ℤ)+D.n1)-1805873972*(D.n3:ℤ)-270439764*spatialDegree d.k+270439764*U+18916*(ucu.nativeExceptional D:ℤ)+270439768*J) := by
  have bn' : udN D≠0 := by
    unfold udN
    exact div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
  have source : d.Q^2=d.lam*udN D+(planeMap Ndom)*d.o^2 := by
    simpa only [qd,od,lam] using (uAit q q2)
  obtain ⟨un,u1,u2⟩:=d.apCompanionCap77 bn' he lam source qf fl ed
  by_cases z:rationalDerivative (c*d.R)=0
  · left
    refine ⟨_,u1,u2,?_⟩
    have row := sumAPBill77 d D ad cap un d.an (wa:=6929832) (wz:=-6929832) (wo:=259100646) (wv:=262855212) (wp:=330655408) (wr:=-184649422) (wi:=-336378118) (wl:=1999999992) (wj:=-1927780440) (wk:=-129550320) (wu:=259100646) (wx:=8080) (wc:=0)
      (by decide) (fun x=>by
        have loc:=apRightZeroNative77 apCutRightZero77 d x p q r ad qd od kd bn p2 q2 r2 qf kf fl
          (sites x) rfl rfl rfl (disjoint75 D x) cap lam s wn gn (gOrd x) bridge (extra x) vf
          (credit x) hc he gl gd np ed z
        linarith only[loc])
    linarith only[row]
  · right
    refine ⟨_,_,u1,u2,d.apRightDerivativeCap77 hc z,?_⟩
    have row := sumAPBill77 d D ad cap un z (wa:=23477270) (wz:=-23477270) (wo:=270439764) (wv:=105510478) (wp:=525113542) (wr:=-540879536) (wi:=-424659342) (wl:=1999999992) (wj:=-1805873972) (wk:=-270439764) (wu:=270439764) (wx:=18916) (wc:=270439768)
      (by decide) (fun x=>by
        have loc:=apBothNative77 apCutBoth77 d x p q r ad qd od kd bn p2 q2 r2 qf kf fl
          (sites x) rfl rfl rfl (disjoint75 D x) cap lam s wn gn (gOrd x) bridge (extra x) vf
          (credit x) hc he gl gd np ed z
        linarith only[loc])
    linarith only[row]

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data

open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1900000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]

theorem apZeroBudget77 {D : ubN} (d : Data) (p q r : K[X])
    (ad : d.a = planeMap (D.gj 2)) (qd : d.Q = planeMap q)
    (od : d.o = rationalOdd (udN D)) (kd : d.k = udG p q r) (bn : D.gj 1 ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (qf : rationalDerivative d.Q = 0) (kf : rationalDerivative d.k = 0)
    (fl : rationalDerivative (d.R*d.T)=0)
    (cap: ∀ x:I,D.k x≤3)
    (sites : ∀ x:L,d.Site x (uem D x) (ucY D x))
    (credit : ∀ x:L,uk3 D x=0 ∨ uk3 D x=1 ∧ 4-3*ucY D x≤atX x d.k ∧
      4-3*ucY D x≤atX x d.P ∧ 4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    {c e g : E} (hc : c^2=d.k) (he:e^2=d.Q*d.o) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
    (np:rationalDerivative (d.a*d.P)≠0) (ez:rationalDerivative e=0) :
    ∃ cr:ℤ,2*cr≤spatialDegree d.k+2*spatialDegree d.R-2 ∧
      0≤37430680*spatialDegree d.o+74861364*spatialDegree d.V+240480587*spatialDegree d.P-
      203696854*spatialDegree d.R-149722732*(D.n1:ℤ)+999999996*((D.n0:ℤ)+D.n1)-
      989626613*(D.n3:ℤ)-37430680*spatialDegree d.k+74861364*cr := by
  have gn:g≠0:=fun z=>d.ln (by rw [←gl,z,zero_pow (by decide : (2:ℕ)≠0)])
  obtain ⟨link,bridge⟩:=d.apLink75 gl qf gd kf fl he hc
  have Rn : rationalDerivative (d.a*d.R)≠0 := fun h=>mul_ne_zero np d.rn (by rw [bridge,h,zero_mul])
  have cn:rationalDerivative (c*d.R)≠0:=by
    rw [link,ez,zero_mul,zero_add]
    exact mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) Rn
  refine ⟨spatialDegree (rationalDerivative (c*d.R)),apRightDerivativeCap77 d hc cn,?_⟩
  have cost := sumAPBill77 d D ad cap d.an cn
    (wa:=0) (wz:=0) (wo:=37430680) (wv:=74861364) (wp:=240480587) (wr:= -203696854)
    (wi:= -149722732) (wl:=999999996) (wj:= -989626613) (wk:= -37430680)
    (wu:=0) (wx:=0) (wc:=74861364) (by decide) (fun x=>by
      have loc:=apZeroNative77 apCutZeroProof77 d x p q r ad qd od kd bn p2 q2 r2 qf kf fl
        (sites x) (disjoint75 D x) (credit x) hc he gl gd np ez
      linarith only [loc])
  linarith only [cost]

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW.Data
end

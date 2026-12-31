import ProximityPrize.SubmissionLower.QuadPoleHead
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.Tactic.LinearCombination
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
def move(ι:k →+* K)(ξ y γ:K)(t:E):Form k →+* Polynomial E:=
 eval₂Hom (Polynomial.C.comp ((algebraMap K E).comp ι))
  ![Polynomial.C (algebraMap K E ξ),Polynomial.C (algebraMap K E y),
   Polynomial.X+Polynomial.C (algebraMap K E γ),Polynomial.C t]

end Aster71.Plane.QuadTaylor.FormalFlow
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
section
open MvPolynomial
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
section
variable{ι:k →+* K}{ξ y γ:K}{t:E}
section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
private def rot3:Fin 3→Fin 3:= ![1,2,0]
private def rot4:Fin 4→Fin 4:= ![1,2,0,3]

private theorem rot3inj:Function.Injective rot3:=by decide
private theorem rot4inj:Function.Injective rot4:=by decide

def frontBase(ι:k →+* K)(ξ y:K)(t:E):MvPolynomial (Fin 3) k →+* E:=
 eval₂Hom ((algebraMap K E).comp ι) ![algebraMap K E ξ,algebraMap K E y,t]

theorem frontBase_injective(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t):
  Function.Injective (frontBase ι ξ y t):=by
 let r:=(rename (R:=k) rot3).toRingHom
 let e:=(finSuccEquiv k 2).toRingEquiv.toRingHom
 let g:=eval₂Hom ι ![ξ,y]
 have he:frontBase ι ξ y t=(Polynomial.aeval t:Polynomial K →ₐ[K] E).toRingHom.comp
   ((Polynomial.mapRingHom g).comp (e.comp r)):=by
  ext i
  · simp[frontBase,e,r,g,finSuccEquiv_apply]
  · have h₁:(Fin.cases Polynomial.X (fun i=>Polynomial.C (X i)) (1:Fin 3):Polynomial (MvPolynomial (Fin 2) k))=Polynomial.C (X 0):=rfl
    have h₂:(Fin.cases Polynomial.X (fun i=>Polynomial.C (X i)) (2:Fin 3):Polynomial (MvPolynomial (Fin 2) k))=Polynomial.C (X 1):=rfl
    fin_cases i<;>simp[frontBase,e,r,g,rot3,finSuccEquiv_apply,h₁,h₂] 
 rw[he]
 exact(transcendental_iff_injective.mp ht).comp
  ((Polynomial.map_injective g hi).comp ((finSuccEquiv k 2).injective.comp
   (rename_injective rot3 rot3inj)))

def movedBase(P:Form k):=finSuccEquiv k 3 (rename rot4 P)

theorem movedBase_degree(P:Form k):(movedBase P).natDegree=degreeOf 2 P:=by
 rw[movedBase,natDegree_finSuccEquiv]
 exact degreeOf_rename_of_injective rot4inj 2

theorem move_apply(ι:k →+* K)(ξ y γ:K)(t:E)(P:Form k):
  move ι ξ y γ t P=Polynomial.taylor (algebraMap K E γ)
   ((movedBase P).map (frontBase ι ξ y t)):=by
 let r:=(rename (R:=k) rot4).toRingHom
 let e:=(finSuccEquiv k 3).toRingEquiv.toRingHom
 have he:move ι ξ y γ t=(Polynomial.taylorAlgHom (algebraMap K E γ)).toRingHom.comp
   ((Polynomial.mapRingHom (frontBase ι ξ y t)).comp (e.comp r)):=by
  ext i
  · simp[move,e,r,frontBase,finSuccEquiv_apply]
  · have h₁:(Fin.cases Polynomial.X (fun i=>Polynomial.C (X i)) (1:Fin 4):Polynomial (MvPolynomial (Fin 3) k))=Polynomial.C (X 0):=rfl
    have h₂:(Fin.cases Polynomial.X (fun i=>Polynomial.C (X i)) (2:Fin 4):Polynomial (MvPolynomial (Fin 3) k))=Polynomial.C (X 1):=rfl
    have h₃:(Fin.cases Polynomial.X (fun i=>Polynomial.C (X i)) (3:Fin 4):Polynomial (MvPolynomial (Fin 3) k))=Polynomial.C (X 2):=rfl
    fin_cases i<;>simp[move,e,r,frontBase,rot4,finSuccEquiv_apply,h₁,h₂,h₃]
 exact DFunLike.congr_fun he P

theorem move_injective(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t)
  (γ:K):Function.Injective (move ι ξ y γ t):=by
 intro F G h
 rw[move_apply,move_apply] at h
 apply rename_injective rot4 rot4inj
 apply(finSuccEquiv k 3).injective
 exact Polynomial.map_injective _ (frontBase_injective hi ht)
  ((Polynomial.taylorEquiv _).injective h)

theorem move_degree(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t)
  (γ:K)(P:Form k):(move ι ξ y γ t P).natDegree=degreeOf 2 P:=by
 rw[move_apply,Polynomial.natDegree_taylor,
  Polynomial.natDegree_map_eq_of_injective (frontBase_injective hi ht),movedBase_degree]

end
section
variable{Q B R:Form k}
local notation "ν" => algebraMap K E
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
theorem move_simple(ι:k →+* K)(ξ y γ:K)(t:E)(hR:degreeOf 3 R=0):
  move ι ξ y γ t R=(move ι ξ y γ (0:K) R).map ν:=by
 let f:=eval₂Hom (Polynomial.C.comp ((algebraMap K E).comp ι)) ![Pc (ν ξ),Pc (ν y),Px+Pc (ν γ),Pc (ν 0)]
 have he:(Polynomial.mapRingHom ν).comp (move ι ξ y γ (0:K))=f:=by
  ext i
  · simp[f,move]
  · fin_cases i<;>simp[f,move]
 suffices move ι ξ y γ t R=f R by
  rw[←he] at this
  exact this
 apply eval₂Hom_congr' rfl _ rfl
 intro i hi _
 fin_cases i
 · rfl
 · rfl
 · rfl
 · exact False.elim (mem_vars_iff_degreeOf_ne_zero.mp hi hR)

theorem move_linear(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t)
  (hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0):
  ∃(b:K) (a:E),a≠0∧move ι ξ y b t R=Pc a*Px:=by
 have hd:(move ι ξ y 0 (0:K) R).natDegree=1:=by
  rw[←Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective,
   ←move_simple ι ξ y 0 t hs,move_degree hi ht,hr]
 obtain⟨b,hb⟩:=Polynomial.exists_root_of_natDegree_eq_one hd
 let r:=move ι ξ y b t R
 have hnr:r.natDegree=1:=(move_degree hi ht b R).trans hr
 have hz:r.coeff 0=0:=by
  have h:r=Polynomial.taylor (ν b) (move ι ξ y 0 t R):=by
   dsimp[r]
   rw[move_apply,move_apply,map_zero,Polynomial.taylor_zero]
  rw[h,Polynomial.taylor_coeff_zero,move_simple _ _ _ _ _ hs,Polynomial.eval_map_apply]
  exact(congrArg ν hb).trans (map_zero _)
 have hh:r=Pc (r.coeff 1)*Px:=by
  have hdg:r.degree≤1:=le_trans Polynomial.degree_le_natDegree (by simp[hnr])
  simpa only[hz,map_zero,add_zero] using Polynomial.eq_X_add_C_of_degree_le_one hdg
 refine⟨b,r.coeff 1,?_,hh⟩
 intro hn
 rw[hn,map_zero,zero_mul] at hh
 simp[hh] at hnr

theorem move_power(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t)
  {m:ℕ}(hq:Q≠0)(hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0)
  (hb:degreeOf 2 B=0)(he:Q=R^m*B):
  ∃(b:K) (α:E),α≠0∧move ι ξ y b t Q=Pc α*Px^m ∧
   ∃a:E,a≠0∧move ι ξ y b t R=Pc a*Px:=by
 obtain⟨b,a,ha,hx⟩:=move_linear hi ht hr hs
 have hB:=Polynomial.eq_C_of_natDegree_eq_zero ((move_degree hi ht b B).trans hb)
 let c:=(move ι ξ y b t B).coeff 0
 have hh:move ι ξ y b t Q=Pc (a^m*c)*Px^m:=by
  rw[he,map_mul,map_pow,hx,mul_pow,map_mul,map_pow]
  change _*move ι ξ y b t B=Pc a ^m*Pc c*Px^m
  exact(congrArg (fun z=>Pc a^m*Px^m*z) hB).trans (mul_right_comm ..)
 refine⟨b,a^m*c,?_,hh,a,ha,hx⟩
 intro hz
 rw[hz,map_zero,zero_mul] at hh
 exact hq (move_injective hi ht b (hh.trans (map_zero _).symm))

end
end
section
variable{ι:k →+* K}{ξ y γ:K}{t:E}{P Q R:Form k}
local notation "ν" => algebraMap K E
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
theorem move_diff(ι:k →+* K)(ξ y γ:K)(t:E)(P:Form k):
  move ι ξ y γ t (pderiv 2 P)=(move ι ξ y γ t P).derivative:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[move,pderiv_C]
 | add p q hp hq=>simp only[map_add,hp,hq,Polynomial.derivative_add]
 | mul_X p i hp=>
  have hh:move ι ξ y γ t (pderiv 2 (X i))=(move ι ξ y γ t (X i)).derivative:=by
   fin_cases i<;>simp[move,pderiv_X,Pi.single_apply]
  rw[pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp,hh]

private theorem find_prime(ψ:Form k →+* E)(R:Form k)(hn:R≠0)(hz:ψ R=0):
  ∃T:Form k,Prime T∧T∣R∧ψ T=0:=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>contradiction
 | h₂ u hu=>exact False.elim ((hu.map ψ).ne_zero hz)
 | h₃ r p hr hp ih=>
  rw[map_mul] at hz
  rcases mul_eq_zero.mp hz with hz|hz
  · exact⟨p,hp,dvd_mul_right ..,hz⟩
  · obtain⟨t,ht,hd,he⟩:=ih hr hz
    exact⟨t,ht,hd.trans (dvd_mul_left ..),he⟩

private theorem reduce_at(ω:Form k →+* Polynomial E)(A:Form k)(a:E)
  (ha:ω A=Pc a)
  (hc:∀c:k, ∃b:E,ω (C c)=Pc b)
  (hx:∀i:Fin 4, ∃L:Form k, ∃b:E,ω L=Pc b∧R∣A*X i-L)
  (P:Form k):∃n:ℕ, ∃L:Form k, ∃b:E,ω L=Pc b∧R∣A^n*P-L:=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  obtain⟨b,hb⟩:=hc c
  exact⟨0,C c,b,hb,by simp⟩
 | add p q hp hq=>
  obtain⟨r,L,b,hb,hr⟩:=hp
  obtain⟨s,M,c,hc,hs⟩:=hq
  refine⟨r+s,A^s*L+A^r*M,a^s*b+a^r*c,by simp only[map_mul,map_pow,map_add,ha,hb,hc],?_⟩
  rw[show A^(r+s)*(p+q)-(A^s*L+A^r*M) =
   A^s*(A^r*p-L)+A^r*(A^s*q-M) by rw[pow_add];ring]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)
 | mul_X p i hp=>
  obtain⟨r,L,b,hb,hr⟩:=hp
  obtain⟨M,c,hc,hs⟩:=hx i
  refine⟨r+1,L*M,b*c,by rw[map_mul,hb,hc,map_mul],?_⟩
  rw[show A^(r+1)*(p*X i)-L*M=A*X i*(A^r*p-L)+L*(A*X i-M) by rw[pow_succ];ring]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hs _)

theorem move_coprime(hi:Function.Injective
  (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))(ht:Transcendental K t)
  (hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬ T∣P)(hd:R∣Q)
  {a:E}(ha:a≠0)(hR:move ι ξ y γ t R=Pc a*Px):
  (move ι ξ y γ t P).coeff 0≠0:=by
 let ω:=move ι ξ y γ t
 let ψ:=Polynomial.constantCoeff.comp ω
 let A:=pderiv 2 R
 have hA:ω A=Pc a:=by
  unfold ω A
  rw[move_diff,hR]
  simp
 have hn:R≠0:=by
  intro h
  rw[h,map_zero] at hR
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) Polynomial.X_ne_zero hR.symm
 have hz:ψ R=0:=by simp[ψ,ω,hR]
 obtain⟨T,htp,htd,htz⟩:=find_prime ψ R hn hz
 have hdeg:0<degreeOf 2 T:=by
  by_contra! h
  have hh:=Polynomial.eq_C_of_natDegree_eq_zero ((move_degree hi ht γ T).trans (Nat.eq_zero_of_le_zero h))
  change (move ι ξ y γ t T).coeff 0=0 at htz
  rw[htz,map_zero] at hh
  exact htp.ne_zero (move_injective hi ht γ (hh.trans (map_zero _).symm))
 have hh (i:Fin 4):∃L:Form k, ∃b:E,ω L=Pc b∧R∣A*X i-L:=by
  by_cases hu:i=2
  · subst i
    refine⟨A*X 2-R,a*ν γ,?_,by simp⟩
    rw[map_sub,map_mul,hA]
    change Pc a*move ι ξ y γ t (X 2)-move ι ξ y γ t R=_
    rw[hR]
    simp[move,mul_add]
  have hb:∃c:E,ω (X i)=Pc c:=by
   fin_cases i
   · exact⟨ν ξ,by simp[ω,move]⟩
   · exact⟨ν y,by simp[ω,move]⟩
   · contradiction
   · exact⟨t,by simp[ω,move]⟩
  obtain⟨c,hc⟩:=hb
  exact⟨A*X i,a*c,by rw[map_mul,hA,hc,map_mul],by simp⟩

 obtain⟨n,L,b,hL,hG⟩:=reduce_at ω A a hA
  (fun c=>⟨ν (ι c),by simp[ω,move]⟩) hh P
 intro hP
 change ψ P=0 at hP
 have hψ:=map_dvd ψ hG
 rw[hz,zero_dvd_iff,map_sub,map_mul,hP,mul_zero,zero_sub,neg_eq_zero] at hψ
 have hzero:L=0:=by
  have hb:b=0:=by simpa[ψ,hL] using hψ
  apply move_injective hi ht γ
  rw[map_zero]
  exact hL.trans (by rw[hb,map_zero])
 rw[hzero,sub_zero] at hG
 have hnA:¬T∣A:=by
  intro h
  have h':=map_dvd ψ h
  rw[htz,zero_dvd_iff] at h'
  exact ha (by simpa[ψ,hA] using h')
 exact hp T hdeg (htd.trans hd)
  ((htp.dvd_or_dvd (htd.trans hG)).resolve_left (fun h=>hnA (htp.dvd_of_dvd_pow h)))

end
section
open Rank
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
private theorem degree_partial(i j:Fin 4)(T:Form k):
  degreeOf i (pderiv j T)≤degreeOf i T:=by
 conv_lhs=>rw[T.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h:T.coeff d*(d j:k)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (monomial_le_degreeOf i hd)


theorem move_side_le(i:Fin 4)(T:Form k):
  degreeOf i (side T)≤degreeOf i T+degreeOf i (X 2:Form k):=by
 refine(degreeOf_add_le ..).trans (max_le ((degree_partial ..).trans (by omega))
  ((degreeOf_mul_le ..).trans ?_))
 rw[add_comm]
 exact Nat.add_le_add_right (degree_partial ..) _



private theorem side_shift{Q R B:Form k}{m:ℕ}
  (ω:Form k →+* Polynomial E)(hm:2≤ m)(he:Q=R^m*B)
  (hR:(ω R).coeff 0=0):(ω (Rank.side Q)).coeff 0=0:=by
 have hh:Polynomial.constantCoeff (ω R)=0:=hR
 change Polynomial.constantCoeff (ω (Rank.side Q))=0
 simp only[Rank.side,he,pderiv_mul,pderiv_pow,map_add,map_mul,map_pow,hh]
 simp[zero_pow (by omega:m≠0),zero_pow (by omega:m-1≠0)]

theorem move_shifted_parts(ι:k →+* K)(ξ y γ:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){H:MvPolynomial (Fin 4) (Polynomial k)}
  (hw:weightedTotalDegree Fin.val H≤7)(hE:part H 0 2≠0)
  (i j:ℕ):∃L:Polynomial K,move ι ξ y γ t (part H i j)=L.map (algebraMap K E) ∧
    L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0):=by
 have hs:=move_simple ι ξ y γ t (part_free H i j)
 refine⟨_,hs,?_,?_⟩
 · have h:=move_degree hi ht γ (part H i j)
   rw[hs,Polynomial.natDegree_map] at h
   rw[h]
   by_cases hh:part H i j=0
   · simp[hh]
   · have hh':=part_degree hw hh
     omega
 · rintro rfl rfl h
   apply hE
   apply move_injective hi ht γ
   rw[hs,h,Polynomial.map_zero,map_zero]

theorem move_total(ι:k →+* K)(ξ y:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
  {m:ℕ}(hm:2≤ m)(hq:Q≠0)(hdeg:degreeOf 2 P≤30)
  (hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0)
  (hb:degreeOf 2 B=0)(he:Q=R^m*B)
  (hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬ T∣P)
  (hw:weightedTotalDegree Fin.val H≤7)(hE:part H 0 2≠0):
  ∃(γ:K) (α:E) (U:Polynomial E),let ω:=move ι ξ y γ t;
   (∀i j:ℕ, ∃L:Polynomial K,ω (part H i j)=L.map (algebraMap K E) ∧
    L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0)) ∧
   α≠0∧U.coeff 0≠0∧U.natDegree≤30 ∧
   ω P=Polynomial.C α*U∧ω Q=Polynomial.C α*Polynomial.X^m ∧
   (∀D,ω (pderiv 2 D)=(ω D).derivative) ∧
   (ω (Rank.side P)).natDegree≤U.natDegree+1 ∧
   (ω (Rank.side Q)).natDegree≤ m+1∧(ω (Rank.side Q)).coeff 0=0:=by
 obtain⟨γ,α,hα,hQ,a,ha,hR⟩:=move_power hi ht hq hr hs hb he
 let ω:=move ι ξ y γ t
 let U:=Polynomial.C (α⁻¹)*ω P
 have hd:R∣Q:=by
  rw[he]
  exact dvd_mul_of_dvd_left (dvd_pow_self R (by omega:m≠0)) _
 have hP₀:=move_coprime hi ht hp hd ha hR
 have hP:ω P=Polynomial.C α*U:=by
  dsimp only[U]
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ hα,map_one,one_mul]
 have hu:U.coeff 0≠0:=by
  change (ω P).coeff 0≠0 at hP₀
  rw[hP,Polynomial.coeff_C_mul] at hP₀
  exact right_ne_zero_of_mul hP₀
 have hdu:U.natDegree=degreeOf 2 P:=by
  have hh:=move_degree hi ht γ P
  change (ω P).natDegree=_ at hh
  rw[hP,Polynomial.natDegree_C_mul hα] at hh
  exact hh
 have hdq:degreeOf 2 Q=m:=by
  rw[←move_degree hi ht γ Q,hQ,Polynomial.natDegree_C_mul hα,Polynomial.natDegree_X_pow]
 refine⟨γ,α,U,move_shifted_parts ι ξ y γ t hi ht hw hE,hα,hu,hdu.trans_le hdeg,hP,hQ,move_diff ι ξ y γ t,?_,?_,?_⟩
 · rw[move_degree hi ht,hdu]
   simpa[degreeOf_X] using move_side_le 2 P
 · rw[move_degree hi ht,←hdq]
   simpa[degreeOf_X] using move_side_le 2 Q
 · exact side_shift ω hm he (by change (move ι ξ y γ t R).coeff 0=0;rw[hR];simp)

end
end
section
open MvPolynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
theorem move_side_mul(R B:Form k):side (R*B)=side R*B+R*side B:=by
 simp only[side,pderiv_mul]
 ring

private theorem side_quotient(ι:k →+* K)(ξ y γ:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){Q R B:Form k}{α a:E}
  (hs:degreeOf 3 R=0)(hb:degreeOf 2 B=0)(he:Q=R*B)
  (hα:α≠0)(hQ:move ι ξ y γ t Q=Polynomial.C α*Polynomial.X)
  (ha:a≠0)(hR:move ι ξ y γ t R=Polynomial.C a*Polynomial.X):
  ∃L:K,α⁻¹*(move ι ξ y γ t (side Q)).coeff 0=algebraMap K E L:=by
 let ω:=move ι ξ y γ t
 let ψ:=move ι ξ y γ (0:K)
 have hB:=Polynomial.eq_C_of_natDegree_eq_zero ((move_degree hi ht γ B).trans hb)
 have heq:α=a*(ω B).coeff 0:=by
  rw[he,map_mul,hR,hB,mul_right_comm,←map_mul] at hQ
  exact Polynomial.C_injective (mul_right_cancel₀ Polynomial.X_ne_zero hQ.symm)

 have hS:degreeOf 3 (side R)=0:=
  Nat.eq_zero_of_le_zero ((move_side_le 3 R).trans (by simp[degreeOf_X,hs]))
 have h₁:a=algebraMap K E ((ψ R).coeff 1):=by
  have h:=congrArg (fun p:Polynomial E=>p.coeff 1) (move_simple ι ξ y γ t hs)
  simpa[hR,Polynomial.coeff_map,ψ] using h
 refine⟨((ψ (side R)).coeff 0)/((ψ R).coeff 1), ?_⟩
 rw[map_div₀,←h₁]
 have mul (p q:Polynomial E):(p*q).coeff 0=p.coeff 0*q.coeff 0:=map_mul Polynomial.constantCoeff p q
 rw[he,move_side_mul,map_add,map_mul,map_mul,hR,Polynomial.coeff_add,
   mul,mul,
   move_simple ι ξ y γ t hS,Polynomial.coeff_map]
 change α⁻¹*(algebraMap K E ((ψ (side R)).coeff 0)*(ω B).coeff 0 +
    (Polynomial.C a*Polynomial.X).coeff 0*(ω (side B)).coeff 0)=_
 simp only[Polynomial.coeff_C_mul,Polynomial.coeff_X_zero,mul_zero,zero_mul,add_zero]
 field_simp
 rw[heq]
 ring

theorem move_simple_total(ι:k →+* K)(ξ y:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
  (hq:Q≠0)(hdeg:degreeOf 2 P≤30)
  (hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0)
  (hb:degreeOf 2 B=0)(he:Q=R*B)
  (hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬ T∣P)
  (hw:weightedTotalDegree Fin.val H≤7)(hE:part H 0 2≠0):
  ∃(γ:K) (α:E) (U:Polynomial E),let ω:=move ι ξ y γ t;
   (∀i j:ℕ, ∃L:Polynomial K,ω (part H i j)=L.map (algebraMap K E) ∧
    L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0)) ∧
   α≠0∧U.coeff 0≠0∧U.natDegree≤30 ∧
   ω P=Polynomial.C α*U∧ω Q=Polynomial.C α*Polynomial.X ∧
   (∀D,ω (pderiv 2 D)=(ω D).derivative) ∧
   (ω (Rank.side P)).natDegree≤U.natDegree+1 ∧
   (ω (Rank.side Q)).natDegree≤1+1∧(∃L:K,α⁻¹*(ω (Rank.side Q)).coeff 0=algebraMap K E L):=by
 obtain⟨γ,α,hα,hQ,a,ha,hR⟩:=move_power (m:=1) hi ht hq hr hs hb (by simpa using he)
 rw[pow_one] at hQ
 let ω:=move ι ξ y γ t
 let U:=Polynomial.C (α⁻¹)*ω P
 have hd:R∣Q:=by
  rw[he]
  exact dvd_mul_right ..
 have hP₀:=move_coprime hi ht hp hd ha hR
 have hP:ω P=Polynomial.C α*U:=by
  dsimp only[U]
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ hα,map_one,one_mul]
 have hu:U.coeff 0≠0:=by
  change (ω P).coeff 0≠0 at hP₀
  rw[hP,Polynomial.coeff_C_mul] at hP₀
  exact right_ne_zero_of_mul hP₀
 have hdu:U.natDegree=degreeOf 2 P:=by
  have hh:=move_degree hi ht γ P
  change (ω P).natDegree=_ at hh
  rw[hP,Polynomial.natDegree_C_mul hα] at hh
  exact hh
 have hdq:degreeOf 2 Q=1:=by
  rw[←move_degree hi ht γ Q,hQ,Polynomial.natDegree_C_mul hα,Polynomial.natDegree_X]
 refine⟨γ,α,U,move_shifted_parts ι ξ y γ t hi ht hw hE,hα,hu,hdu.trans_le hdeg,hP,hQ,move_diff ι ξ y γ t,?_,?_,?_⟩
 · rw[move_degree hi ht,hdu]
   simpa[degreeOf_X] using move_side_le 2 P
 · rw[move_degree hi ht]
   simpa[degreeOf_X,hdq] using move_side_le 2 Q
 · exact side_quotient ι ξ y γ t hi ht hs hb he hα hQ ha hR

end
end Aster71.Plane.QuadTaylor.FormalFlow
end
set_option maxHeartbeats 1420000
set_option maxRecDepth 9000
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
def tangent(R P:Form k):=pderiv 2 R*side P-side R*pderiv 2 P

private theorem slope_scalar{L J a b α M N g₀ A D T f:E}(hα:α≠0)
  (hab:a*b=α)(hf:L*f=J)
  (hs:α⁻¹*(M-A*N-D*(g₀*b))+(2*T+f)*A=0):
  L*b*(a*M-g₀*(α*D))=(L*(N-2*(α*T))-α*J)*(α*A):=by
 have hh:M-A*N-D*(g₀*b)+α*((2*T+f)*A)=0:=by
  have h:=congrArg (fun t=>α*t) hs
  rw[mul_add,←mul_assoc,mul_inv_cancel₀ hα,one_mul,mul_zero] at h
  exact h
 rw[←hf]
 linear_combination L*α*hh+L*M*hab

theorem coeff_at_one(ι:k →+* K)(ξ y γ:K)(t:E)(D:Form k):
  (Polynomial.constantCoeff.comp (move ι ξ y γ t)) (pderiv 2 D) =
    (move ι ξ y γ t D).coeff 1:=by
 change (move ι ξ y γ t (pderiv 2 D)).coeff 0=_
 rw[move_diff,Polynomial.coeff_derivative]
 simp

theorem zero_inj(ι:k →+* K)(ξ y γ:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){A:Form k}(hA:degreeOf 2 A=0)
  (hz:(Polynomial.constantCoeff.comp (move ι ξ y γ t)) A=0):A=0:=by
 have he:=Polynomial.eq_C_of_natDegree_eq_zero ((move_degree hi ht γ A).trans hA)
 apply move_injective hi ht γ
 change (move ι ξ y γ t A).coeff 0=0 at hz
 rw[map_zero,he,hz,map_zero]

theorem slope_identity[CharP k 2130706433](ι:k →+* K)(ξ y γ:K)(t:E)
  (hi:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (ht:Transcendental K t){P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
  (hr:degreeOf 2 R=1)(hb:degreeOf 2 B=0)(he:Q=R*B)
  (hdeg:degreeOf 2 (part H 0 2)≤1)
  {α f:E}{U:Polynomial E}
  (hα:α≠0)
  (hP:move ι ξ y γ t P=Polynomial.C α*U)
  (hQ:move ι ξ y γ t Q=Polynomial.C α*Polynomial.X)
  (hf:(move ι ξ y γ t (part H 0 2)).coeff 1*f =
   (move ι ξ y γ t (part H 1 1)).coeff 1-(move ι ξ y γ t (part H 3 0)).coeff 0)
  (hs:α⁻¹*((move ι ξ y γ t (side P)).coeff 0-U.coeff 0*(move ι ξ y γ t (side Q)).coeff 1-U.coeff 1*(move ι ξ y γ t (side Q)).coeff 0)+(2*U.coeff 2+f)*U.coeff 0=0)
  : let φ:=Polynomial.constantCoeff.comp (move ι ξ y γ t)
   let L:=pderiv 2 (part H 0 2)
   let J:=pderiv 2 (part H 1 1)-part H 3 0
   φ R=0∧φ (L*B*tangent R P) =
     φ ((L*(pderiv 2 (side Q)-pderiv 2 (pderiv 2 P))-pderiv 2 Q*J)*P):=by
 let ω:=move ι ξ y γ t
 let φ:=Polynomial.constantCoeff.comp ω
 have hq:φ Q=0:=by
  change (move ι ξ y γ t Q).coeff 0=0
  rw[hQ]
  simp
 have hR:φ R=0:=by
  rw[he,map_mul] at hq
  refine(mul_eq_zero.mp hq).resolve_right (fun h=> ?_)
  have hh:=zero_inj ι ξ y γ t hi ht hb h
  rw[he,hh,mul_zero,map_zero] at hQ
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hα) Polynomial.X_ne_zero hQ.symm
 have hQ₁:φ (pderiv 2 Q)=α:=by
  change (move ι ξ y γ t (pderiv 2 Q)).coeff 0=α
  rw[move_diff,hQ]
  simp
 have hab:φ (pderiv 2 R)*φ B=α:=by
  rw[←hQ₁,he,pderiv_mul,map_add,map_mul,map_mul,hR,zero_mul,add_zero]
 have hN:φ (side Q)=φ (side R)*φ B:=by
  rw[he,move_side_mul,map_add,map_mul,map_mul,hR,zero_mul,add_zero]
 have h₀:φ P=α*U.coeff 0:=by
  change (move ι ξ y γ t P).coeff 0=_
  rw[hP,Polynomial.coeff_C_mul]
 have h₁:φ (pderiv 2 P)=α*U.coeff 1:=by
  rw[show φ (pderiv 2 P)=_ from coeff_at_one ι ξ y γ t P,hP,Polynomial.coeff_C_mul]
 have h₂:φ (pderiv 2 (pderiv 2 P))=2*(α*U.coeff 2):=by
  rw[show φ (pderiv 2 (pderiv 2 P))=_ from coeff_at_one ι ξ y γ t (pderiv 2 P),
     move_diff,Polynomial.coeff_derivative,hP,Polynomial.coeff_C_mul]
  push_cast
  ring

 have hf':φ (pderiv 2 (part H 0 2))*f=φ (pderiv 2 (part H 1 1)-part H 3 0):=by
  rw[map_sub,show φ (pderiv 2 _)=_ from coeff_at_one ι ξ y γ t (part H 0 2),
   show φ (pderiv 2 _)=_ from coeff_at_one ι ξ y γ t (part H 1 1)]
  exact hf
 have hs':α⁻¹*(φ (side P)-U.coeff 0*φ (pderiv 2 (side Q))-U.coeff 1*(φ (side R)*φ B))+
   (2*U.coeff 2+f)*U.coeff 0=0:=by
  rw[←hN,show φ (pderiv 2 _)=_ from coeff_at_one ι ξ y γ t (side Q)]
  exact hs
 refine⟨hR,?_⟩
 change φ (_*B*tangent R P)=φ ((_*(_-_)-_*_)*P)
 rw[map_mul,map_mul,tangent,map_sub,map_mul,map_mul,map_mul,map_sub,map_mul,map_sub,
  map_mul,hQ₁,h₀,h₁,h₂]
 exact slope_scalar hα hab hf' hs'

end Aster71.Plane.QuadTaylor.FormalFlow
end
end

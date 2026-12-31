import ProximityPrize.SubmissionLower.PlaneImage
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadPoleProcess
import ProximityPrize.SubmissionLower.QuadSingle
import Mathlib.Algebra.Polynomial.FieldDivision
import ProximityPrize.SubmissionLower.QuadMoveSlope
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.FieldTheory.RatFunc.AsPolynomial
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial Quadratic Aster71.Plane.QuadTaylor Fractional
open scoped Classical
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
private theorem no_root{R T:Type} [CommRing R][CommRing T][IsDomain R][IsDomain T]
  (e:R →+* T)(hi:Function.Injective e)
  {p:Polynomial R}(hp:Prime p)(hd:p.natDegree=2)
  (a b c:R)(ha:a≠0)(h:p=pc a*px^2+pc b*px+pc c)
  (w:T)(hw:Cleared e w)(hr:p.eval₂ e w=0):False:=by
 obtain⟨A,B,hB,hA⟩:=hw
 have hB':B≠0:=fun hb=>hB (hb ▸ map_zero e)
 have he:a*A^2+b*A*B+c*B^2=0:=by
  apply hi
  rw[h] at hr
  simp only[Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
   Polynomial.eval₂_C,Polynomial.eval₂_X] at hr
  simp only[map_add,map_mul,map_pow,←hA,map_zero]
  linear_combination (e B)^2*hr
 have small (r s:R) (hs:p∣(pc r*px+pc s)):r=0:=by
  have hz:pc r*px+pc s=0:=by
   by_contra hn
   have hu:(pc r*px+pc s).natDegree≤1:=
    (Polynomial.natDegree_add_le ..).trans (max_le
     ((Polynomial.natDegree_mul_le ..).trans (by simp)) (by simp))
   exact(show ¬p.natDegree≤1 from by omega) ((Polynomial.natDegree_le_of_dvd hs hn).trans hu)
  simpa using congrArg (fun q:Polynomial R=>q.coeff 1) hz
 have hc:p∣(pc B*px+pc (-A))*(pc (a*B)*px+pc (b*B+a*A)):=by
  refine⟨pc (B^2),?_⟩
  rw[h]
  have hm:=congrArg (Polynomial.C (R:=R)) he
  simp only[map_mul,map_add,map_zero,map_neg,map_pow] at hm ⊢
  linear_combination -hm
 rcases hp.dvd_or_dvd hc with hl|hr'
 · exact hB' (small _ _ hl)
 · exact(mul_ne_zero ha hB') (small _ _ hr')

local notation "j" => algebraMap K E

private theorem push_at(ι:k →+* K)(ξ y γ:K)(t:E)
  (D F v:Polynomial K)(H:Roof (Polynomial k)):
  (((quadraticEquiv H).eval₂ (upper ι ξ y γ) (-pc D*px-pc F)).eval v).map j =
   FormalFlow.image (FormalFlow.move ι ξ y γ t)
    (v.map j) ((-D*v-F).map j) H:=by
 let mapV:=(Polynomial.mapRingHom j).comp (Polynomial.evalRingHom v)
 let ω:=FormalFlow.move ι ξ y γ t
 have ht:mapV.comp (coeffMap ι ξ) =
   Polynomial.eval₂RingHom (ω.comp C) (ω (X 0)):=by
  ext c<;>simp[mapV,coeffMap,double,ω,FormalFlow.move]
 induction H using MvPolynomial.induction_on with
 | C c=>
  rw[quadraticEquiv_C,Polynomial.eval₂_C,upper,eval₂Hom_C,FormalFlow.image,eval₂Hom_C]
  exact DFunLike.congr_fun ht c
 | add f g hf hg=>
  rw[map_add,Polynomial.eval₂_add,Polynomial.eval_add,Polynomial.map_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,Polynomial.eval₂_mul,Polynomial.eval_mul,Polynomial.map_mul,hf,map_mul]
  refine congrArg (_ * ·) ?_
  refine Fin.lastCases ?_ (fun r=> ?_) i
  · rw[show Fin.last 3=(3:Fin 4) by decide,quadraticEquiv_X_last]
    simp[FormalFlow.image]
  · rw[quadraticEquiv_X_lower,Polynomial.eval₂_C,upper,eval₂Hom_X']
    fin_cases r<;>simp[FormalFlow.image,FormalFlow.move,double]

theorem no_line[Infinite k][Infinite K](ι:k →+* K)(ξ y γ:K)(t:E)
  (hι:Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K))
  (hgen:Full ι ξ y){H:Roof (Polynomial k)}(hp:Prime H)(hd:degreeOf 3 H=2)
  (D F:Polynomial K)
  (hline:∀v:Polynomial K,FormalFlow.image (FormalFlow.move ι ξ y γ t)
   (v.map j) ((-D*v-F).map j) H=0):False:=by
 have h':Prime (quadraticEquiv H):=(MulEquiv.prime_iff quadraticEquiv).mpr hp
 have hd':=(quadraticEquiv_natDegree H).trans hd
 have ha:part H 2≠0:=by
  change (quadraticEquiv H).coeff 2≠0
  rw[←hd',Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr h'.ne_zero
 refine no_root (upper ι ξ y γ) (upper_inj hι γ) h' hd' _ _ _ ha (display H hd) _
  (all_line hgen γ D F) ?_
 apply Polynomial.funext
 intro v
 apply Polynomial.map_injective (algebraMap K E) (algebraMap K E).injective
 rw[push_at ι ξ y γ t,hline,Polynomial.eval_zero,Polynomial.map_zero]

end Aster71.Plane.Quad.Dense
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
section
open Polynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => algebraMap K E
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
private theorem normalize_part{β:K}(hb:β≠0){n:ℕ}{P:Polynomial E}
  (h:∃L:Polynomial K,P=L.map ι∧L.natDegree≤n):
  ∃p:Polynomial K,P=p.map ι*C (ι β)∧p.natDegree≤n:=by
 obtain⟨L,rfl,hL⟩:=h
 refine⟨C β⁻¹*L,?_,(natDegree_C_mul_le ..).trans hL⟩
 rw[Polynomial.map_mul,map_C,mul_comm (C _) _,mul_assoc,←map_mul,
  ←map_mul,inv_mul_cancel₀ hb,map_one,map_one,mul_one]

private theorem divide_constant{m:K}(hm:m≠0){p:Polynomial K}{n:ℕ}
  (hp:p.natDegree≤n):∃d:Polynomial K,C m*d=p∧d.natDegree≤n:=by
 refine⟨C m⁻¹*p,?_,(natDegree_C_mul_le ..).trans hp⟩
 rw[←mul_assoc,←map_mul,mul_inv_cancel₀ hm,map_one,one_mul]

private theorem vanish_num{a b:Polynomial K}{U:Polynomial E}{e:ℕ}
  (hne:a≠0∨b≠0)
  (hw:a.map ι*U+b.map ι*X^e=0):
  ∀i,IsAlgebraic K (U.coeff i):=by
 have ha:a.map ι≠0:=by
  intro hn
  rw[hn,zero_mul,zero_add] at hw
  have h₀:=(mul_eq_zero.mp hw).resolve_right (pow_ne_zero e X_ne_zero)
  have inj:=Polynomial.map_injective _ (algebraMap K E).injective
  rcases hne with h|h
  · exact h (inj (hn.trans (Polynomial.map_zero _).symm))
  · exact h (inj (h₀.trans (Polynomial.map_zero _).symm))
 have he:((-(b*X^e))/a).map ι=U:=by
  rw[Polynomial.map_div,Polynomial.map_neg,Polynomial.map_mul,Polynomial.map_pow,map_X,
   ←eq_neg_of_add_eq_zero_left hw]
  exact mul_div_cancel_left₀ _ ha
 intro i
 rw[←he,coeff_map]
 exact isAlgebraic_algebraMap _

private theorem solve_line{R:Type} [CommRing R]
  (x m p q r s t l D F c v:R)(hD:m*D=r)(hF:m*F=s-(p-x*D)*D)
  (ha:D*(q-x*F)+(p-x*D)*F-t=0)(hb:F*(q-x*F)-l=0):
  x*c*(-D*v-F)^2+(m*c*v^2+p*c*v+q*c)*(-D*v-F) +
   (r*c*v^3+s*c*v^2+t*c*v+l*c)=0:=by
 linear_combination -c*v^3*hD-c*v^2*hF-c*v*ha-c*hb
theorem pole_certificate[Infinite K][CharP E 2130706433]
  (h:FormalFlow P Q H)(hw:MvPolynomial.weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* Polynomial E)
  (hparts:∀i j:ℕ, ∃L:Polynomial K,ω (part H i j)=L.map ι ∧
   L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0))
  (hline:∀D F:Polynomial K,
   (∀v:Polynomial K,image ω (v.map ι) ((-D*v-F).map ι) H=0)→False)
  {α:E}{e:ℕ}{U:Polynomial E}
  (he:1≤e)(he30:e≤30)(hα:α≠0)(hu:U.coeff 0≠0)(hu30:U.natDegree≤30)
  (hP:ω P=C α*U)(hQ:ω Q=C α*X^e)
  (hd:∀R,ω (MvPolynomial.pderiv 2 R)=(ω R).derivative)
  (htr:¬∀i,IsAlgebraic K (U.coeff i)):
  ∃(f g u w a b:Polynomial K) (β:K),
   let G:=
    poleG α e U (ω (side P)) (ω (side Q)) (f.map ι) (g.map ι)
   G≠0∧f.natDegree≤2∧g.natDegree≤4 ∧
   u.natDegree≤2∧w.natDegree≤4∧a.natDegree≤5∧b.natDegree≤7 ∧
   (G*(G-C (e:E)*U^2-u.map ι*X^e*U-w.map ι*X^(2*e)) =
    X^(3*e+1)*(a.map ι*U+b.map ι*X^e)) ∧
   f.coeff 0=u.coeff 0∧g.coeff 0=w.coeff 0∧β≠0 ∧
   ω (part H 0 2)=X*C (ι β)∧ω (part H 2 1)=(e:Polynomial E)*C (ι β) ∧
   (e=1→(ω (part H 0 2)).coeff 1*ι (f.coeff 1) =
    (ω (part H 1 1)).coeff 1-(ω (part H 3 0)).coeff 0):=by
 have he':(e:E)≠0:=by
  intro heq
  have:=Nat.le_of_dvd (by omega:0<e) ((CharP.cast_eq_zero_iff E 2130706433 e).mp heq)
  omega
 have hek:(e:K)≠0:=by
  intro hz
  apply he'
  simpa only[map_natCast,map_zero] using congrArg (algebraMap K E) hz
 obtain⟨A,hA,hA',hA₀⟩:=hparts 0 2
 obtain⟨M,hM',hM₀,_⟩:=hparts 2 1
 obtain⟨β,hβ,hE,hB⟩:=
  pole_leading h hw hα he he' hu hP hQ hd A M hA hA' (hA₀ rfl rfl) hM' hM₀
 have parts (i j:ℕ):∃p:Polynomial K,
   ω (part H i j)=p.map ι*C (ι β)∧p.natDegree≤7-2*i-3*j:=by
  obtain⟨p,hp,hpd,-⟩:=hparts i j
  exact normalize_part hβ ⟨p,hp,hpd⟩
 obtain⟨p,hp,hpd⟩:=parts 1 1
 obtain⟨q,hq,hqd⟩:=parts 0 1
 obtain⟨r,hr,hrd⟩:=parts 3 0
 obtain⟨s,hs,hsd⟩:=parts 2 0
 obtain⟨t,ht,htd⟩:=parts 1 0
 obtain⟨l,hl,hld⟩:=parts 0 0
 obtain⟨D,hD,hDd⟩:=divide_constant hek hrd
 have bd (M N:Polynomial K):(M*N).natDegree≤M.natDegree+N.natDegree:=natDegree_mul_le
 have bx (M:Polynomial K):(X*M).natDegree≤1+M.natDegree:=by
  exact(bd ..).trans (by rw[natDegree_X])
 have bp:(p-X*D).natDegree≤2:=
  (natDegree_sub_le ..).trans (max_le hpd ((bx D).trans (by omega)))
 have bs:(s-(p-X*D)*D).natDegree≤3:=
  (natDegree_sub_le ..).trans (max_le hsd ((bd ..).trans (by omega)))
 obtain⟨F,hF,hFd⟩:=divide_constant hek bs
 have bq:(q-X*F).natDegree≤4:=
  (natDegree_sub_le ..).trans (max_le hqd ((bx F).trans (by omega)))
 let u:=p-2*X*D
 let w:=q-2*X*F
 let a:=D*(q-X*F)+(p-X*D)*F-t
 let b:=F*(q-X*F)-l
 have ha:a.natDegree≤5:=
  (natDegree_sub_le ..).trans (max_le (natDegree_add_le_of_degree_le
   ((bd ..).trans (by omega)) ((bd ..).trans (by omega))) htd)
 have hb:b.natDegree≤7:=
  (natDegree_sub_le ..).trans (max_le ((bd ..).trans (by omega)) hld)
 have b₂:((2:Polynomial K)*X).natDegree≤1:=by
  rw[show(2:Polynomial K)=C (2:K) by rw[map_ofNat]]
  exact(natDegree_C_mul_le ..).trans (natDegree_X.le)
 have bu:u.natDegree≤2:=
  (natDegree_sub_le ..).trans (max_le hpd ((bd ..).trans (by omega)))
 have bw:w.natDegree≤4:=
  (natDegree_sub_le ..).trans (max_le hqd ((bd ..).trans (by omega)))
 have hd':(e:Polynomial E)*D.map ι=r.map ι:=by
  simpa only[Polynomial.map_mul,map_C,map_natCast,Polynomial.map_natCast] using congrArg (Polynomial.map ι) hD
 have hf':(e:Polynomial E)*F.map ι=s.map ι-(p.map ι-X*D.map ι)*D.map ι:=by
  simpa only[Polynomial.map_mul,map_C,map_natCast,Polynomial.map_natCast,Polynomial.map_sub,map_X] using
   congrArg (Polynomial.map ι) hF
 have hne:a≠0∨b≠0:=by
  by_contra! hz
  apply hline D F
  intro v
  rw[expand hw,hE,hB,hp,hq,hr,hs,ht,hl,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_neg]
  refine solve_line _ _ _ _ _ _ _ _ _ _ _ _ hd' hf' ?_ ?_
  · simpa only[a,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,map_X,Polynomial.map_zero]
     using congrArg (Polynomial.map ι) hz.1
  · simpa only[b,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_zero]
     using congrArg (Polynomial.map ι) hz.2
 let G:=poleG α e U (ω (side P)) (ω (side Q)) ((p-X*D).map ι) ((q-X*F).map ι)
 have hQ':ω Q≠0:=by rw[hQ];exact mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ X_ne_zero)
 have hU:U*ω Q=X^e*ω P:=by rw[hP,hQ];ring
 have hβ':C (ι β)≠(0:Polynomial E):=
  C_ne_zero.mpr ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hβ)
 have hg:G=poleT α e U (ω (side P)) (ω (side Q))+(e:Polynomial E)*U^2 +
   (p.map ι-X*D.map ι)*X^e*U+(q.map ι-X*F.map ι)*X^(2*e):=by
  rw[show G=_ from poleG_split ..,Polynomial.map_sub,Polynomial.map_mul,map_X,
   Polynomial.map_sub,Polynomial.map_mul,map_X]
 have heq:G*(G-C (e:E)*U^2-u.map ι*X^e*U-w.map ι*X^(2*e)) =
   X^(3*e+1)*(a.map ι*U+b.map ι*X^e):=by
  simpa only[u,w,a,b,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,
   map_X,map_natCast,Polynomial.map_ofNat] using
   formal_clear h hw ω e hQ' hβ' hU (poleT_scaled hα (by omega) hP hQ hd)
    hE hB hp hq hr hs ht hl hd' hf' hg
 have hnG:G≠0:=by
  intro hz
  rw[hz,zero_mul] at heq
  exact htr (vanish_num hne ((mul_eq_zero.mp heq.symm).resolve_left (pow_ne_zero _ X_ne_zero)))
 refine⟨p-X*D,q-X*F,u,w,a,b,β,hnG,bp,bq,bu,bw,ha,hb,heq,?_,?_,hβ,hE,hB,?_⟩
 · simp[coeff_zero_eq_eval_zero,u]
 · simp[coeff_zero_eq_eval_zero,w]
 · intro he1
   subst e
   simp only[Nat.cast_one,map_one,one_mul] at hD
   rw[hE,hp,hr,←hD]
   simp only[coeff_mul_C,coeff_X_one,coeff_map,coeff_sub,coeff_X_mul,map_sub]
   ring

theorem pole_multiple[Infinite K][CharP E 2130706433]
  (h:FormalFlow P Q H)(hw:MvPolynomial.weightedTotalDegree Fin.val H≤7)
  (ω:Form k →+* Polynomial E)
  (hparts:∀i j:ℕ, ∃L:Polynomial K,ω (part H i j)=L.map ι ∧
   L.natDegree≤7-2*i-3*j∧(i=0→j=2→ L≠0))
  (hline:∀D F:Polynomial K,
   (∀v:Polynomial K,image ω (v.map ι) ((-D*v-F).map ι) H=0)→False)
  {α:E}{e:ℕ}{U:Polynomial E}
  (he:2≤e)(he30:e≤30)(hα:α≠0)(hu:U.coeff 0≠0)(hu30:U.natDegree≤30)
  (hP:ω P=C α*U)(hQ:ω Q=C α*X^e)
  (hd:∀R,ω (MvPolynomial.pderiv 2 R)=(ω R).derivative)
  (hM:(ω (side P)).natDegree≤U.natDegree+1)
  (hN:(ω (side Q)).natDegree≤e+1)(hN₀:(ω (side Q)).coeff 0=0):
  ∀i,IsAlgebraic K (U.coeff i):=by
 have he':(e:E)≠0:=by
  intro heq
  have:=Nat.le_of_dvd (by omega:0<e) ((CharP.cast_eq_zero_iff E 2130706433 e).mp heq)
  omega
 by_contra htr
 obtain⟨f,g,u,w,a,b,β,hg,bp,bq,bu,bw,ha,hb,heq,_⟩:=
  pole_certificate h hw ω hparts hline (by omega:1≤e) he30 hα hu hu30 hP hQ hd htr
 apply htr
 obtain⟨hg₀,hg₁,hR⟩:=poleG_bounds (α:=α) he hN₀ hM hN
  ((natDegree_map_le (f:=ι)).trans bp) ((natDegree_map_le (f:=ι)).trans bq)
 exact Aster71.Plane.Quad.Singularity.multiple_deg
  he he' hu hg hg₀ hg₁ hR bu bw ha hb hu30 he30 heq

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Aster71.Plane.Quad
variable{k:Type} [Field k]
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem via_fraction(k:Type)[Field k]:
  ∃(ι:k →+* FractionRing (MvPolynomial (Fin 2) k)) (ξ y:FractionRing (MvPolynomial (Fin 2) k)),
   Function.Injective (eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* _) ∧
   Dense.Fractional.Full ι ξ y:=by
 let K:=FractionRing (MvPolynomial (Fin 2) k)
 let f:=algebraMap (MvPolynomial (Fin 2) k) K
 let ι:=f.comp C
 let ξ:=f (X 0)
 let y:=f (X 1)
 have hview:(eval₂Hom ι ![ξ,y]:MvPolynomial (Fin 2) k →+* K)=f:=by
  ext i
  · simp[ι]
  · fin_cases i<;>simp[ξ,y]
 have hif:Function.Injective f:=IsFractionRing.injective _ _
 refine⟨ι,ξ,y,by rw[hview];exact hif, ?_⟩
 intro a
 obtain⟨p,q,hq,rfl⟩:=IsFractionRing.div_surjective (MvPolynomial (Fin 2) k) a
 have hn:f q≠0:=(map_ne_zero_iff f hif).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,by rw[hview];exact hn,by rw[hview];exact div_mul_cancel₀ _ hn⟩

theorem no_multiple[Infinite k][CharP k 2130706433]
  {P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}{m:ℕ}
  (h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (hPrime:Prime H)(hW:degreeOf 3 H=2)(hprep:Dense.Prepared P Q)
  (hm:2≤ m)(hm30:m≤30)(hq:Q≠0)(hP:degreeOf 2 P≤30)
  (hr:degreeOf 2 R=1)(hs:degreeOf 3 R=0)(hb:degreeOf 2 B=0)
  (he:Q=R^m*B)(hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬ T∣P):False:=by
 let K:=FractionRing (MvPolynomial (Fin 2) k)
 let E:=RatFunc K
 obtain⟨ι,ξ,y,hi,hgen⟩:=via_fraction k
 letI:Infinite K:=Infinite.of_injective ι ι.injective
 letI:CharP K 2130706433:=charP_of_injective_ringHom ι.injective _
 letI:CharP E 2130706433:=charP_of_injective_ringHom (algebraMap K E).injective _
 let t:E:=RatFunc.X
 have ht:Transcendental K t:=RatFunc.transcendental_X
 obtain⟨γ,α,U,hg⟩:=move_total ι ξ y t hi ht hm hq hP hr hs hb he hp hw (part_ne hw hW)
 dsimp only at hg
 obtain⟨hparts,hα,hu,hu30,hP',hQ',hd,hM,hN,hN₀⟩:=hg
 refine Dense.forbidden ι ξ y γ t hi ht hprep m U ?_ ?_
 · rw[hP',hQ']
   ring
 · exact pole_multiple h hw (move ι ξ y γ t) hparts
    (Dense.no_line ι ξ y γ t hi hgen hPrime hW) hm hm30 hα hu hu30 hP' hQ' hd hM hN hN₀

end
end Aster71.Plane.QuadTaylor.FormalFlow
end
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open Polynomial Rank
variable{k K E:Type} [Field k][Field K][Field E][Algebra K E]
variable{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι" => algebraMap K E
theorem poleG_simple{α:E}{U M N f g:Polynomial E}
  (hM:M.natDegree≤U.natDegree+1)(hN:N.natDegree≤2)
  (hf:f.natDegree≤2)(hg:g.natDegree≤4):
  let G:=poleG α 1 U M N f g
  G.coeff 0=0 ∧
  G.coeff 1=U.coeff 0*(U.coeff 1+f.coeff 0-α⁻¹*N.coeff 0) ∧
  G.coeff 2=α⁻¹*(M.coeff 0-U.coeff 0*N.coeff 1-U.coeff 1*N.coeff 0) +
   (2*U.coeff 2+f.coeff 1)*U.coeff 0 +
   (U.coeff 1^2+f.coeff 0*U.coeff 1+g.coeff 0) ∧
  (G-X*U*U.derivative).natDegree≤ max (1+2+U.natDegree) (2*1+4):=by
 dsimp only[poleG]
 refine⟨?_,?_,?_,?_⟩
 · simp[coeff_zero_eq_eval_zero]
 · rw[mul_comm f,mul_assoc _ f U,mul_comm g,mul_assoc X U N,mul_assoc X U U.derivative]
   simp[coeff_C_mul,coeff_X_pow_mul',mul_coeff_one,coeff_derivative]
   ring
 · rw[mul_comm f,mul_assoc _ f U,mul_comm g,mul_assoc X U N,mul_assoc X U U.derivative]
   simp[coeff_C_mul,coeff_X_pow_mul',mul_coeff_one,coeff_derivative]
   ring
 · have bd (a b:Polynomial E):(a*b).natDegree≤a.natDegree+b.natDegree:=natDegree_mul_le
   rw[show ∀A B C D:Polynomial E,A+B+C+D-B=A+C+D by intros;ring]
   apply natDegree_add_le_of_degree_le
   · apply natDegree_add_le_of_degree_le
     · refine(natDegree_C_mul_le ..).trans ?_
       refine(natDegree_sub_le ..).trans (max_le ?_ ?_)
       · apply(natDegree_mul_le ..).trans
         rw[natDegree_X_pow]
         omega
       · have h:=(bd (X*U) N).trans (Nat.add_le_add_right (bd X U) _)
         rw[natDegree_X] at h
         omega
     · have h:=(bd (f*X^1) U).trans (Nat.add_le_add_right (bd f _) _)
       rw[natDegree_X_pow] at h
       omega
   · apply(natDegree_mul_le ..).trans
     rw[natDegree_X_pow]
     omega


end Aster71.Plane.QuadTaylor.FormalFlow
end

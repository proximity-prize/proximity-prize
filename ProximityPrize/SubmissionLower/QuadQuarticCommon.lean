import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.Push
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import ProximityPrize.SubmissionLower.QuadRepeated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ProximityPrize.SubmissionLower.QuadFormalImage
import ProximityPrize.SubmissionLower.PlanePrepared
import Mathlib.FieldTheory.RatFunc.IntermediateField
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
open Polynomial
section
variable{K:Type} [Field K]
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem quartic_deriv_nonconstant[CharP K 2130706433]{g:K[X]}
  (h1:g.natDegree≠0)(h2:g.natDegree<2130706433):g.derivative≠0:=by
 intro h
 have hg:g≠0:=by rintro rfl;simp at h1
 have hx:(g.natDegree:K)≠0:=mt (CharP.cast_eq_zero_iff K 2130706433 _).mp
  (fun d=>(not_le_of_gt h2) (Nat.le_of_dvd (Nat.pos_of_ne_zero h1) d))
 have h₀:=congrArg (fun f:K[X]=>f.coeff (g.natDegree-1)) h
 rw[coeff_derivative,←Nat.cast_add_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero h1),coeff_zero] at h₀
 exact(mul_ne_zero (leadingCoeff_ne_zero.mpr hg) hx) h₀

theorem quartic_sep[CharP K 2130706433]{Δ:K[X]}(h:Squarefree Δ)
  (hd:Δ.natDegree<2130706433):IsCoprime Δ Δ.derivative:=by
 have hn:Δ≠0:=h.ne_zero
 refine isCoprime_of_dvd _ _ (fun h=>hn h.1) ?_
 intro z hu hz hdv hdv'
 obtain⟨g,hi,hg⟩:=WfDvdMonoid.exists_irreducible_factor hu hz
 have hgb:g.natDegree≠0:=by
  intro h0
  obtain⟨a,ha⟩:=natDegree_eq_zero.mp h0
  apply hi.not_isUnit
  rw[←ha]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun e=>hi.ne_zero (by rw[←ha,e,map_zero])))
 have hgd:g∣Δ:=dvd_trans hg hdv
 have hnd:=quartic_deriv_nonconstant hgb ((natDegree_le_of_dvd hgd hn).trans_lt hd)
 have hj:g∣Δ.derivative:=dvd_trans hg hdv'
 obtain⟨r,hr⟩:=hgd
 rw[hr,derivative_mul] at hj
 have hgr:=(dvd_add_left (dvd_mul_right g r.derivative)).mp hj
 rcases hi.prime.dvd_or_dvd hgr with hbad|hgr
 · exact(not_le_of_gt (natDegree_derivative_lt hgb)) (natDegree_le_of_dvd hbad hnd)
 apply hi.not_isUnit
 apply h
 rw[hr]
 exact mul_dvd_mul_left g hgr

def quarticSlope(a r s:K)(F G:K[X]):K[X]:=
 2*(F^2+C r*F*G+C s*G^2)*(2*F+C r*G)+4*C a*G^3

theorem quartic_diff{a b r s:K}{F G Z:K[X]}
  (he:Z^2=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4)):
  Z∣quarticSlope a r s F G*(F.derivative*G-F*G.derivative):=by
 have hd:=congrArg derivative he
 simp only[derivative_pow,derivative_add,derivative_mul,derivative_C,derivative_ofNat,map_natCast] at hd
 refine⟨2*Z.derivative*G-4*Z*G.derivative,?_⟩
 unfold quarticSlope
 linear_combination -G*hd+4*G.derivative*he


theorem quartic_coprime{a b r s:K}{F G Z:K[X]}
  (hc:IsCoprime F G)
  (he:Z^2=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4)):
  IsCoprime Z G:=by
 have h4:IsCoprime (F^4) G:=by simpa only[pow_one] using (hc.pow (m:=4) (n:=1))
 have h:Z*Z=F^4+G*((C r*F+C s*G)*(2*F^2+C r*F*G+C s*G^2)+
   4*(C a*F*G^2+C b*G^3)):=by rw[←pow_two,he];ring
 exact IsCoprime.of_mul_left_left (y:=Z) (by rw[h];exact h4.add_mul_left_left _)

private theorem quartic_map{S:Type} [CommRing S](φ:K[X] →+* S)
  {F G Z:K[X]}(hZ:φ Z=0)(u:S)(hu:u*φ G=1)
  {a b r s:K}(he:Z^2=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4))
  (Δ:K[X])(hΔ:Δ=(X^2+C r*X+C s)^2+4*(C a*X+C b))
  (hs:IsCoprime Δ Δ.derivative):
  ∀U:K[X],Z∣quarticSlope a r s F G*U→φ U=0:=by
 let ψ:=eval₂RingHom (φ.comp C) (φ F*u)
 have hC (t:K):ψ (C t)=φ (C t):=by simp[ψ]
 have hX:φ F=ψ X*φ G:=by
  have:ψ X=φ F*u:=by simp[ψ]
  rw[this,mul_assoc,hu,mul_one]
 have h₁:ψ Δ*(φ G)^4=φ (Z^2):=by
  rw[he,hΔ]
  simp only[map_pow,map_add,map_mul,map_ofNat,hC,hX]
  ring
 have h₂:ψ Δ.derivative*(φ G)^3=φ (quarticSlope a r s F G):=by
  rw[hΔ]
  unfold quarticSlope
  simp only[derivative_pow,derivative_mul,derivative_add,derivative_C,derivative_ofNat,
   derivative_X,map_pow,map_add,map_mul,map_ofNat,map_natCast,hC,hX,map_zero,map_one]
  ring
 have h₀:ψ Δ=0:=by
  calc
   ψ Δ=ψ Δ*(φ G)^4*u^4:=by rw[mul_assoc,←mul_pow,mul_comm (φ G),hu];simp
   _=0:=by rw[h₁,map_pow,hZ];simp
 obtain⟨i,j,h⟩:=hs.map ψ
 rw[h₀,mul_zero,zero_add] at h
 intro U hU
 obtain⟨T,hT⟩:=hU
 calc
  φ U=j*(u^3)*(ψ Δ.derivative*(φ G)^3)*φ U:=by
   rw[mul_mul_mul_comm j,←mul_pow,h,hu];simp
  _=0:=by rw[h₂,mul_assoc,←map_mul,hT,map_mul,hZ];simp

theorem quartic_dvd{a b r s:K}{F G Z:K[X]}
  (hc:IsCoprime F G)
  (he:Z^2=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4))
  (Δ:K[X])(hΔ:Δ=(X^2+C r*X+C s)^2+4*(C a*X+C b))
  (hs:IsCoprime Δ Δ.derivative):
  Z∣F.derivative*G-F*G.derivative:=by
 let I:Ideal K[X]:=Ideal.span {Z}
 let φ:=Ideal.Quotient.mk I
 have hZ:φ Z=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
 obtain⟨i,u,hu⟩:=(quartic_coprime hc he).map φ
 rw[hZ,mul_zero,zero_add] at hu
 exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
  (quartic_map φ hZ u hu he Δ hΔ hs _ (quartic_diff he)))

end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
private theorem low_linear(r s:K):(C r*X+C s).natDegree≤1:=by
 refine(natDegree_add_le _ _).trans (max_le ?_ (by simp))
 exact(natDegree_C_mul_le _ _).trans (by simp)

private theorem other_square{u v y:K[X]}(hu:u.natDegree=2)(hv:v.natDegree≤1)
  (hv':v≠0)(h2:(2:K)≠0)(he:u^2+v=y^2):False:=by
 have h:(y+u)*(y-u)=v:=by
  calc (y+u)*(y-u)=y^2-u^2:=by ring
   _=v:=by rw[←he];ring
 have hp:(y+u).natDegree≤1:=
  (natDegree_le_of_dvd ⟨_,h.symm⟩ hv').trans hv
 have hm:(y-u).natDegree≤1:=
  (natDegree_le_of_dvd ⟨y+u,by rw[mul_comm,h]⟩ hv').trans hv
 have hd:=natDegree_sub_le_of_le hp hm
 have hdiff:y+u-(y-u)=C (2:K)*u:=by rw[map_ofNat];ring
 rw[hdiff,natDegree_C_mul h2,hu] at hd
 exact(by decide:¬(2≤ max 1 1)) hd

private theorem singular_quartic(u v:K[X])(hu:u.natDegree=2)(hm:u.Monic)
  (hv:v.natDegree≤1)(hv':v≠0)(h2:(2:K)≠0)
  (hn:¬Squarefree (u^2+v)):
  ∃w:K,(u^2+v).eval w=0∧(u^2+v).derivative.eval w=0:=by
 have hlt:v.natDegree<(u^2).natDegree:=by rw[natDegree_pow,hu];omega
 have hd:(u^2+v).natDegree=4:=by rw[natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_pow,hu]
 have hm':(u^2+v).leadingCoeff=1:=by
  rw[leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt)]
  exact(hm.pow 2).leadingCoeff
 have hne:u^2+v≠0:=fun h=>by rw[h,natDegree_zero] at hd;contradiction
 unfold Squarefree at hn
 obtain⟨g,hgg⟩:=not_forall.mp hn
 obtain⟨⟨m,h⟩,hnu⟩:=not_imp.mp hgg
 have hg:g≠0:=fun hz=>hne (by rw[h,hz];simp)
 have hmn:m≠0:=fun hz=>hne (by rw[h,hz,mul_zero])
 have hgp:g.natDegree≠0:=by
  intro hz
  apply hnu
  obtain⟨a,ha⟩:=natDegree_eq_zero.mp hz
  rw[←ha] at hg ⊢
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun e=>hg (by rw[e,map_zero])))
 rw[h,natDegree_mul (mul_ne_zero hg hg) hmn,natDegree_mul hg hg] at hd
 by_cases h₁:g.natDegree=1
 · obtain⟨w,hw⟩:=exists_root_of_natDegree_eq_one h₁
   change eval w g=0 at hw
   refine⟨w,?_⟩
   rw[h]
   simp[derivative_mul,hw]
 obtain⟨c,hc⟩:=natDegree_eq_zero.mp (show m.natDegree=0 by omega)
 rw[←hc] at h
 rw[h,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C] at hm'
 have he:c=(g.leadingCoeff*c)^2:=by
  calc
   c=(g.leadingCoeff*g.leadingCoeff*c)*c:=by rw[hm',one_mul]
   _=_:=by ring
 exfalso
 apply other_square (y:=g*C (g.leadingCoeff*c)) hu hv hv' h2
 rw[h,mul_pow,←map_pow,←he,pow_two]

theorem quartic_root[CharP K 2130706433]
  (a b r s:K)(ha:a≠0∨b≠0)(Δ:K[X])
  (hΔ:Δ=(X^2+C r*X+C s)^2+4*(C a*X+C b))(hn:¬ Squarefree Δ):
  ∃w:K,Δ.eval w=0∧Δ.derivative.eval w=0:=by
 subst Δ
 rw[add_assoc (X^2) (C r*X)] at hn ⊢
 have h2:(2:K)≠0:=by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
 have h4:(4:K)≠0:=by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp)
 have hlt:(C r*X+C s).natDegree<((X:K[X])^2).natDegree:=by
  rw[natDegree_X_pow];exact lt_of_le_of_lt (low_linear r s) Dp
 refine singular_quartic _ _ ?_ ?_ ?_ ?_ h2 hn
 · rw[natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_X_pow]
 · show leadingCoeff _=1
   rw[leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt)]
   exact(monic_X_pow _).leadingCoeff
 · rw[←map_ofNat (C:K →+* K[X]) 4,natDegree_C_mul h4]
   exact low_linear a b
 rw[←map_ofNat (C:K →+* K[X]) 4]
 refine mul_ne_zero (C_ne_zero.mpr h4) fun h=> ?_
 rcases ha with ha|hb
 · apply ha
   simpa[coeff_C_mul_X,coeff_C] using congrArg (fun f:K[X]=>f.coeff 1) h
 apply hb
 simpa[coeff_C_mul_X,coeff_C] using congrArg (fun f:K[X]=>f.coeff 0) h

end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
section
private theorem twist_degree{F G:K[X]}(hg:G≠0)
  (hn:F.derivative*G-F*G.derivative≠0):
  ∃c:K,let D:=F-C c*G
       D≠0∧D.natDegree≠G.natDegree ∧
       D.derivative*G-D*G.derivative=F.derivative*G-F*G.derivative:=by
 suffices ∃c:K,(F-C c*G).coeff G.natDegree=0 by
  obtain⟨c,hc⟩:=this
  let D:=F-C c*G
  have ht:D.derivative*G-D*G.derivative=F.derivative*G-F*G.derivative:=by
   unfold D
   rw[derivative_sub,derivative_mul,derivative_C];ring
  have hd:D≠0:=by
   intro h
   rw[h] at ht
   exact hn (by rw[←ht];simp)
  refine⟨c,hd,?_,ht⟩
  intro h
  apply leadingCoeff_ne_zero.mpr hd
  show D.coeff D.natDegree=0
  rw[h]
  exact hc
 refine⟨F.coeff G.natDegree/G.leadingCoeff,?_⟩
 rw[coeff_sub,coeff_C_mul,coeff_natDegree,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg),sub_self]

private theorem order_four{D G Z:K[X]}(hd:D≠0)(hg:G≠0)
  (hne:D.natDegree≠G.natDegree)
  (a b c d:K)(hx:c≠0∨d≠0)
  (he:Z^2=D^4+C a*(D^3*G)+C b*(D^2*G^2)+C c*(D*G^3)+C d*G^4):
  D.natDegree+G.natDegree≤Z.natDegree:=by
 have h₁:(C a*(D^3*G)).natDegree≤3*D.natDegree+G.natDegree:=by
  apply(natDegree_C_mul_le _ _).trans
  rw[natDegree_mul (pow_ne_zero _ hd) hg,natDegree_pow]
 have h₂:(C b*(D^2*G^2)).natDegree≤2*D.natDegree+2*G.natDegree:=by
  apply(natDegree_C_mul_le _ _).trans
  rw[natDegree_mul (pow_ne_zero _ hd) (pow_ne_zero _ hg),natDegree_pow,natDegree_pow]
 have h₃:(C c*(D*G^3)).natDegree≤D.natDegree+3*G.natDegree:=by
  apply(natDegree_C_mul_le _ _).trans
  rw[natDegree_mul hd (pow_ne_zero _ hg),natDegree_pow]
 have h₄:=natDegree_C_mul_le d (G^4)
 rw[natDegree_pow] at h₄
 suffices 2*(D.natDegree+G.natDegree)≤(Z^2).natDegree by
  rw[natDegree_pow] at this;omega
 rw[he]
 rcases hne.lt_or_gt with h|h
 · by_cases hz:d=0
   · have hc:=hx.resolve_right (not_not.mpr hz)
     rw[hz,map_zero,zero_mul,add_zero]
     have hi:(D^4+C a*(D^3*G)+C b*(D^2*G^2)).natDegree<(C c*(D*G^3)).natDegree:=by
      rw[natDegree_C_mul hc,natDegree_mul hd (pow_ne_zero _ hg),natDegree_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by omega))
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by omega))
      rw[natDegree_pow];omega
     rw[natDegree_add_eq_right_of_natDegree_lt hi,natDegree_C_mul hc,
      natDegree_mul hd (pow_ne_zero _ hg),natDegree_pow]
     omega
   have hi:(D^4+C a*(D^3*G)+C b*(D^2*G^2)+C c*(D*G^3)).natDegree<(C d*G^4).natDegree:=by
    rw[natDegree_C_mul hz,natDegree_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by omega))
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by omega))
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by omega))
    rw[natDegree_pow];omega
   rw[natDegree_add_eq_right_of_natDegree_lt hi,natDegree_C_mul hz,natDegree_pow]
   omega
 simp only[add_assoc]
 have hi:(C a*(D^3*G)+(C b*(D^2*G^2)+(C c*(D*G^3)+C d*G^4))).natDegree<(D^4).natDegree:=by
  rw[natDegree_pow]
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) ?_)
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) ?_)
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) (by omega))
 rw[natDegree_add_eq_left_of_natDegree_lt hi,natDegree_pow]
 omega

private theorem wronskian_lt{D G:K[X]}(hne:D.natDegree≠G.natDegree):
  (D.derivative*G-D*G.derivative).natDegree<D.natDegree+G.natDegree:=by
 refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
 · by_cases hd:D.natDegree=0
   · rw[eq_C_of_natDegree_eq_zero hd,derivative_C,zero_mul,natDegree_zero,natDegree_C]
     omega
   exact lt_of_le_of_lt natDegree_mul_le
    (Nat.add_lt_add_right (natDegree_derivative_lt hd) _)
 by_cases hg:G.natDegree=0
 · rw[eq_C_of_natDegree_eq_zero hg,derivative_C,mul_zero,natDegree_zero,natDegree_C]
   omega
 exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_left (natDegree_derivative_lt hg) _)

theorem quartic_pencil[CharP K 2130706433]
  (a b r s:K)(ha:a≠0∨b≠0)(Δ:K[X])
  (hΔ:Δ=(X^2+C r*X+C s)^2+4*(C a*X+C b))
  (F G Z:K[X])(hg:G≠0)(hc:IsCoprime F G)
  (hn:F.derivative*G-F*G.derivative≠0)
  (he:Z^2=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4)):
  ∃w:K,Δ.eval w=0∧Δ.derivative.eval w=0:=by
 apply quartic_root a b r s ha Δ hΔ
 intro hs
 have hdeg:Δ.natDegree<2130706433:=by
  have h₁ (r s:K):(C r*X+C s).natDegree≤1:=by
   refine(natDegree_add_le _ _).trans (max_le ?_ (by simp))
   exact(natDegree_C_mul_le _ _).trans (by simp)
  rw[hΔ,add_assoc (X^2)]
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
  · have hlt:(C r*X+C s).natDegree<((X:K[X])^2).natDegree:=by
     rw[natDegree_X_pow];exact lt_of_le_of_lt (h₁ r s) Dp
    rw[natDegree_pow,natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_X_pow];decide
  refine lt_of_le_of_lt natDegree_mul_le ?_
  have h4:(4:K[X]).natDegree=0:=natDegree_natCast 4
  rw[h4];have:=h₁ a b;omega
 have hp:=quartic_sep hs hdeg
 have hz:=quartic_dvd hc he Δ hΔ hp
 obtain⟨t,hd,hne,ht⟩:=twist_degree hg hn
 let D:=F-C t*G
 have hx:Δ.derivative.eval t≠0∨Δ.eval t≠0:=by
  obtain⟨U,V,h⟩:=hp
  by_contra! h'
  have h₀:=congrArg (eval t) h
  simp[h'.1,h'.2] at h₀
 have hlow:D.natDegree+G.natDegree≤Z.natDegree:=by
  apply order_four hd hg hne (4*t+2*r) ((2*t+r)^2+2*(t^2+r*t+s)) _ _ hx
  rw[he,hΔ]
  simp only[derivative_add,derivative_pow,derivative_mul,derivative_C,derivative_X,derivative_ofNat,
   eval_mul,eval_C,eval_X,eval_pow,eval_add,eval_natCast,eval_ofNat,eval_zero,eval_one,
   map_pow,map_add,map_mul,map_ofNat,map_natCast,map_zero,map_one]
  ring
 have hup:=wronskian_lt hne
 rw[ht] at hup
 exact(not_le_of_gt hup) (hlow.trans (natDegree_le_of_dvd hz hn))

end
section
theorem quartic_wronskian[CharP K 2130706433](N:RatFunc K)
  (ht:¬ IsAlgebraic K N)(hf:N.num.natDegree<2130706433)
  (hg:N.denom.natDegree<2130706433):
  N.num.derivative*N.denom-N.num*N.denom.derivative≠0:=by
 have hcop:=N.isCoprime_num_denom
 intro he
 rw[sub_eq_zero] at he
 have hnf:N.num.natDegree=0:=by
  by_contra h
  have hf':=quartic_deriv_nonconstant h hf
  have hdiv:N.num∣N.num.derivative:=hcop.dvd_of_dvd_mul_right ⟨_,he⟩
  exact(natDegree_derivative_lt h).not_ge (natDegree_le_of_dvd hdiv hf')
 have hng:N.denom.natDegree=0:=by
  by_contra h
  have hg':=quartic_deriv_nonconstant h hg
  have hdiv:N.denom∣N.denom.derivative:=hcop.symm.dvd_of_dvd_mul_left
   ⟨N.num.derivative,by rw[←he,mul_comm]⟩
  exact(natDegree_derivative_lt h).not_ge (natDegree_le_of_dvd hdiv hg')
 obtain⟨c,h⟩:=N.eq_C_iff.mpr ⟨hnf,hng⟩
 exact ht ⟨X-C c,X_sub_C_ne_zero c,by simp[h,RatFunc.algebraMap_eq_C]⟩

theorem quartic_ratfunc[CharP K 2130706433]
  (a b r s:K)(ha:a≠0∨b≠0)(Δ:K[X])
  (hΔ:Δ=(X^2+C r*X+C s)^2+4*(C a*X+C b))
  (N Y:RatFunc K)(ht:¬ IsAlgebraic K N)
  (hf:N.num.natDegree<2130706433)(hg:N.denom.natDegree<2130706433)
  (he:Y^2=aeval N Δ):
  ∃w:K,Δ.eval w=0∧Δ.derivative.eval w=0:=by
 let φ:=algebraMap K[X] (RatFunc K)
 let F:=N.num
 let G:=N.denom
 let U:=(F^2+C r*F*G+C s*G^2)^2+4*(C a*F*G^3+C b*G^4)
 have hF:φ F=N*φ G:=(div_eq_iff (RatFunc.algebraMap_ne_zero N.denom_ne_zero)).mp N.num_div_denom
 have hC (c:K):φ (C c)=algebraMap K (RatFunc K) c:=RatFunc.algebraMap_C _
 have hU:(Y*φ G^2)^2=φ U:=by
  unfold U
  rw[mul_pow,he,hΔ]
  simp only[map_add,map_mul,map_pow,map_ofNat,aeval_C,aeval_X,hC,hF]
  ring
 have hi:IsIntegral K[X] ((Y*φ G^2)^2):=
  IsIntegrallyClosed.isIntegral_iff.mpr ⟨U,hU.symm⟩
 obtain⟨Z,hZ⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide:0<2) hi
 apply quartic_pencil a b r s ha Δ hΔ F G Z N.denom_ne_zero N.isCoprime_num_denom
  (quartic_wronskian N ht hf hg)
 apply RatFunc.algebraMap_injective K
 rw[map_pow,hZ]
 exact hU


end
end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem quartic_monic{A:Type} [CommRing A][IsDomain A](a b r s:A):
  ((X^2+C r*X+C s)^2+4*(C a*X+C b)).Monic:=by
 have hlin (a b:A):(C a*X+C b).natDegree≤1:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
 have hlt:(C r*X+C s).natDegree<((X:A[X])^2).natDegree:=by
  rw[natDegree_X_pow];exact lt_of_le_of_lt (hlin r s) Dp
 have hd:(4*(C a*X+C b)).natDegree<((X^2+(C r*X+C s))^2).natDegree:=by
  rw[natDegree_pow,natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_X_pow]
  refine lt_of_le_of_lt natDegree_mul_le ?_
  have h4:(4:A[X]).natDegree=0:=natDegree_natCast 4
  rw[h4];have:=hlin a b;omega
 rw[add_assoc (X^2)]
 show leadingCoeff _=1
 rw[leadingCoeff_add_of_degree_lt' (degree_lt_degree hd),leadingCoeff_pow,
   leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),leadingCoeff_X_pow,one_pow]

variable{K:Type} [Field K]

theorem quartic_integral(a b r s:K[X])(w:RatFunc K)
  (hw:(w^2+algebraMap K[X] (RatFunc K) r*w+algebraMap K[X] (RatFunc K) s)^2 +
   4*(algebraMap K[X] (RatFunc K) a*w+algebraMap K[X] (RatFunc K) b)=0)
  (hd:2*(w^2+algebraMap K[X] (RatFunc K) r*w+algebraMap K[X] (RatFunc K) s)*(2*w+algebraMap K[X] (RatFunc K) r) +
   4*algebraMap K[X] (RatFunc K) a=0):
  ∃W:K[X],(W^2+r*W+s)^2+4*(a*W+b)=0∧2*(W^2+r*W+s)*(2*W+r)+4*a=0:=by
 have hi:IsIntegral K[X] w:=by
  refine⟨_,quartic_monic a b r s,?_⟩
  change aeval w ((X^2+C r*X+C s)^2+4*(C a*X+C b))=0
  simpa only[map_add,map_mul,map_pow,map_ofNat,aeval_X,aeval_C] using hw
 obtain⟨W,hW⟩:=IsIntegrallyClosed.isIntegral_iff.mp hi
 refine⟨W,(RatFunc.algebraMap_injective K) ?_,(RatFunc.algebraMap_injective K) ?_⟩
 · simpa only[map_add,map_mul,map_pow,map_ofNat,map_zero,hW] using hw
 simpa only[map_add,map_mul,map_pow,map_ofNat,map_zero,hW] using hd


theorem quartic_gp{A:Type} [CommRing A][IsDomain A]
  (w p q a b g:A)(h4:(4:A)≠0)
  (hg:2*g= -(w^2+p*w+q))
  (he:(w^2+p*w+q)^2+4*(a*w+b)=0)
  (hd:2*(w^2+p*w+q)*(2*w+p)+4*a=0):
  a=g*(2*w+p)∧b= -g^2-a*w:=by
 constructor
 · apply mul_left_cancel₀ h4
   linear_combination hd-2*(2*w+p)*hg
 apply mul_left_cancel₀ h4
 linear_combination he+(2*g-(w^2+p*w+q))*hg

theorem quartic_split{A:Type} [CommRing A](w p q a b g:A)
  (hg:2*g= -(w^2+p*w+q))
  (ha:a=g*(2*w+p))(hb:b= -g^2-a*w):
  (X^2+C p*X+C q)^2+4*(C a*X+C b) =
   (X-C w)^2*((X-C (-p-w))^2-4*C g):=by
 have hq:q= -2*g-w^2-p*w:=by linear_combination hg
 rw[hb,ha,hq]
 simp only[map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat]
 ring


end
section
variable{K:Type} [Field K][CharP K 2130706433]
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000
theorem quartic_ratroot(a b r s:K)(ha:a≠0∨b≠0)
  (N Y:RatFunc K)(ht:¬ IsAlgebraic K N)
  (hf:N.num.natDegree<2130706433)(hg:N.denom.natDegree<2130706433)
  (he:Y^2=aeval N ((X^2+C r*X+C s)^2+4*(C a*X+C b))):
  ∃w:K,(w^2+r*w+s)^2+4*(a*w+b)=0∧2*(w^2+r*w+s)*(2*w+r)+4*a=0:=by
 obtain⟨w,hw,hd⟩:=quartic_ratfunc a b r s ha _ rfl N Y ht hf hg he
 simp only[derivative_add,derivative_pow,derivative_mul,derivative_C,derivative_X,derivative_ofNat,
   eval_mul,eval_C,eval_X,eval_pow,eval_add,eval_natCast,eval_ofNat,eval_zero,eval_one,
   map_pow,map_add,map_mul,map_ofNat,map_natCast,map_zero,map_one] at hw hd
 exact⟨w,hw,by linear_combination hd⟩



end
section
variable{K:Type} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
private theorem low_degree(a b r s W:K[X])
  (ha:a.natDegree≤5)(hb:b.natDegree≤7)(hr:r.natDegree≤2)(hs:s.natDegree≤4)
  (he:(W^2+r*X*W+s*X^2)^2+4*(a*X^4*W+b*X^5)=0):W.natDegree≤3:=by
 by_contra! h
 have hd (V:K[X]) (j:ℕ):(V*X^j).natDegree≤V.natDegree+j:=
  (natDegree_mul_le ..).trans (by rw[natDegree_X_pow])
 have h₁:(r*X*W).natDegree<(W^2).natDegree:=by
  apply lt_of_le_of_lt (natDegree_mul_le ..)
  have hm:=natDegree_mul_le (p:=r) (q:=X)
  rw[natDegree_X] at hm
  rw[natDegree_pow]
  omega
 have h₂:(s*X^2).natDegree<(W^2+r*X*W).natDegree:=by
  rw[natDegree_add_eq_left_of_natDegree_lt h₁,natDegree_pow]
  have:=hd s 2
  omega
 have h₃:(4*(a*X^4*W+b*X^5)).natDegree<(W^2+r*X*W+s*X^2).natDegree*2:=by
  rw[natDegree_add_eq_left_of_natDegree_lt h₂,natDegree_add_eq_left_of_natDegree_lt h₁,natDegree_pow]
  rw[←map_ofNat C 4]
  apply lt_of_le_of_lt (natDegree_C_mul_le ..)
  apply lt_of_le_of_lt (natDegree_add_le ..)
  have:=hd b 5
  have:=hd a 4
  have:=natDegree_mul_le (p:=a*X^4) (q:=W)
  omega
 rw[←neg_eq_iff_add_eq_zero.mpr he,natDegree_neg,natDegree_pow] at h₃
 omega

theorem quartic_decompose[CharP K 2130706433](a b r s:K[X])
  (ha:a.natDegree≤5)(hb:b.natDegree≤7)(hr:r.natDegree≤2)(hs:s.natDegree≤4)
  (hab:a≠0∨b≠0)(w:K[X])
  (he:(w^2+r*X*w+s*X^2)^2+4*(a*X^4*w+b*X^5)=0)
  (hd:2*(w^2+r*X*w+s*X^2)*(2*w+r*X)+4*(a*X^4)=0):
  ∃w₀ g:K[X],X∣w∧X∣w₀∧X^3∣g∧g≠0∧w₀.natDegree≤3 ∧
   g.natDegree≤6∧ ∀U:K[X],(U^2+r*X*U+s*X^2)^2+4*(a*X^4*U+b*X^5) =
   (U-w)^2*((U-w₀)^2-4*g):=by
 have h2:(2:K)≠0:=by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
 have h4:(4:K[X])≠0:=by
  have:(4:K)≠0:=by
   simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp)
  simpa only[map_ofNat] using C_ne_zero.mpr this
 let g:=C ((2:K)⁻¹)*(-(w^2+r*X*w+s*X^2))
 have hg:2*g= -(w^2+r*X*w+s*X^2):=by
  have:(2:K[X])*C ((2:K)⁻¹)=1:=by rw[←map_ofNat C 2,←map_mul,mul_inv_cancel₀ h2,map_one]
  unfold g;rw[←mul_assoc,this,one_mul]
 obtain⟨ha',hb'⟩:=quartic_gp w (r*X) (s*X^2) (a*X^4) (b*X^5) g h4 hg he hd
 have hw:X∣w:=by
  have h:=congrArg (eval 0) he
  rw[X_dvd_iff,coeff_zero_eq_eval_zero]
  simpa using h
 have hdw:=low_degree a b r s w ha hb hr hs he
 have hdr:=natDegree_mul_le (p:=r) (q:=X)
 rw[natDegree_X] at hdr
 refine⟨-(r*X)-w,g,hw,dvd_sub (dvd_neg.mpr (dvd_mul_left ..)) hw,?_,?_,?_,?_,?_⟩
 · obtain⟨W,hW⟩:=hw
   have h₁:(W^2+r*W+s)^2+4*(a*W+b)*X=0:=by
    apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=K)))
    rw[hW] at he
    linear_combination he
   have hx:X∣W^2+r*W+s:=by
    have hj:=congrArg (eval 0) h₁
    rw[X_dvd_iff,coeff_zero_eq_eval_zero]
    simpa using hj
   obtain⟨T,hT⟩:=hx
   unfold g
   rw[hW]
   exact⟨-(C ((2:K)⁻¹)*T),by linear_combination -(C ((2:K)⁻¹)*X^2)*hT⟩
 · intro h
   rw[h,zero_mul] at ha'
   have ha₀:=(mul_eq_zero.mp ha').resolve_right (pow_ne_zero _ X_ne_zero)
   rw[h,ha',zero_mul] at hb'
   simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,sub_zero] at hb'
   exact hab.elim (fun q=>q ha₀) (fun q=>q ((mul_eq_zero.mp hb').resolve_right (pow_ne_zero _ X_ne_zero)))
 · apply(natDegree_sub_le ..).trans
   rw[natDegree_neg]
   omega
 · apply(natDegree_C_mul_le ..).trans
   rw[natDegree_neg]
   refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
   · rw[natDegree_pow];omega
   · apply(natDegree_mul_le ..).trans;omega
   · apply(natDegree_mul_le ..).trans;rw[natDegree_X_pow];omega
 intro U
 have h:=congrArg (eval U) (quartic_split _ _ _ _ _ _ hg ha' hb')
 simpa only[eval_pow,eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_ofNat] using h


end
end
section
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
section
namespace Label
variable{K:Type} [Field K][Infinite K][CharP K 2130706433]
local notation "R" => MvPolynomial (Fin 2) K
local notation "p" => (2130706433:ℕ)
variable{σ:K →+* K}{Γ:Finset K}{x:K→K}

private def stretch(σ:K →+* K)(F:R):R:=
 ∑m∈F.support,C (σ (F.coeff m))*(X 0^m 0*X 1^(p*m 1))

private theorem at_point(F:R){a b c:K}(hc:c^p=σ b):
  eval ![σ a,c] (stretch σ F)=σ (eval ![a,b] F):=by
 conv_rhs=>rw[F.as_sum,map_sum,map_sum]
 unfold stretch
 rw[map_sum]
 refine sum_congr rfl fun m _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,pow_mul]
 simp only[map_mul,map_pow,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,hc]

private theorem stretch_ne(σ:K →+* K){F:R}(hf:F≠0):
  stretch σ F≠0:=by
 letI:Fact (Nat.Prime p):=⟨(CharP.char_is_prime_or_zero K p).resolve_right Dp⟩
 intro h
 apply hf
 let S:=Set.range (frobenius K p)
 refine MvPolynomial.funext_set (fun _=>S) (fun _=>
  Set.infinite_range_of_injective (frobenius_inj K p)) ?_
 intro u hu
 obtain⟨b,hb⟩:=hu 1 (Set.mem_univ _)
 have h₁:b^p=u 1:=hb
 have hh:(σ b)^p=σ (u 1):=by rw[←map_pow,h₁]
 have ha:=at_point F (a:=u 0) hh
 have he: ![u 0,u 1]=u:=by ext i;fin_cases i<;>rfl
 rw[he,h,map_zero] at ha
 rw[map_zero]
 exact σ.injective (ha.symm.trans (map_zero σ).symm)

private theorem stretch_width(σ:K →+* K)(F:R)(i:Fin 2):
  (stretch σ F).degreeOf i≤(if i=0 then 1 else p)*F.degreeOf i:=by
 apply(degreeOf_sum_le ..).trans
 refine Finset.sup_le fun m hm=> ?_
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
  ((Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)).trans ?_))
 fin_cases i
 · simpa[degreeOf_X] using (le_degreeOf_of_mem_support 0 hm)
 · simpa[degreeOf_X] using Nat.mul_le_mul_left p (le_degreeOf_of_mem_support 1 hm)

private theorem stretch_deriv(σ:K →+* K)(F:R):
  pderiv 1 (stretch σ F)=0:=by
 have hz:(p:R)=0:=by exact CharP.cast_eq_zero _ p
 unfold stretch
 rw[map_sum]
 refine sum_eq_zero fun m _=> ?_
 simp only[pderiv_mul,pderiv_pow,Nat.cast_mul,pderiv_C,
  pderiv_X_of_ne (by decide:(0:Fin 2)≠1),hz,zero_mul,mul_zero,zero_add]

private theorem flat(F:R)(hf:F≠0)(hd:F.degreeOf 0=0)
  (hx:Set.InjOn x ↑Γ)(hs:∀a∈Γ,eval ![a,x a] F=0):Γ.card≤F.degreeOf 1:=by
 let A:= ∑m∈F.support,Polynomial.C (F.coeff m)* Polynomial.X^m 1
 have he (u:Fin 2→K):A.eval (u 1)=eval u F:=by
  conv_rhs=>rw[F.as_sum,map_sum]
  unfold A
  rw[Polynomial.eval_finsetSum]
  refine sum_congr rfl fun m hm=> ?_
  have hh:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq hd)
  rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,hh,pow_zero,one_mul,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
 have hn:A≠0:=by
  intro h
  apply hf
  apply MvPolynomial.funext
  intro u
  rw[←he,h,Polynomial.eval_zero,map_zero]
 rw[←card_image_of_injOn hx]
 refine (Polynomial.card_le_degree_of_subset_roots («p»:=A) ?_).trans
  (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=>
   (Polynomial.natDegree_C_mul_X_pow_le ..).trans (le_degreeOf_of_mem_support 1 hm))
 intro b hb
 obtain⟨a,ha,rfl⟩:=mem_image.mp hb
 exact(Polynomial.mem_roots hn).mpr ((he ![a,x a]).trans (hs a ha))

private theorem cost(σ:K →+* K)(x:K→K)(hx:Set.InjOn x ↑Γ)
  (hσ:∀a∈Γ,σ a=a∧σ (x a)=x a^p)
  {F:R}(hf:Irreducible F)(hd:F.degreeOf 1<p)
  (hs:∀a∈Γ,eval ![a,x a] F=0):
  Γ.card≤F.degreeOf 0*(p*F.degreeOf 1+1)+F.degreeOf 1*(F.degreeOf 0+1):=by
 by_cases h₀:F.degreeOf 0=0
 · simpa[h₀] using flat F hf.ne_zero h₀ hx hs
 by_cases h₁:F.degreeOf 1=0
 · simpa[h₁] using Koala29.Polar.zero_slope hf.ne_zero h₁ hs
 have hq:¬ F∣stretch σ F:=by
  intro h
  obtain⟨G,hG⟩:=Koala29.Polar.divides_twice hf (Nat.pos_of_ne_zero h₁) hd h
   (by rw[stretch_deriv];exact dvd_zero _)
  have hb:(stretch σ F).degreeOf 0≤F.degreeOf 0:=by simpa using stretch_width σ F 0
  have hn:=right_ne_zero_of_mul (show F^2*G≠0 from hG ▸ stretch_ne σ hf.ne_zero)
  rw[hG,sq,degreeOf_mul_eq (mul_ne_zero hf.ne_zero hf.ne_zero) hn,degreeOf_mul_eq hf.ne_zero hf.ne_zero] at hb
  omega
 refine(Koala29.Bivariate.bezout hf hq (x:=x) ?_).trans
  (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _ ?_))
 · intro a ha
   obtain⟨h₀,h₁⟩:=hσ a ha
   have he:=at_point F (a:=a) h₁.symm
   rw[h₀,hs a ha,map_zero] at he
   exact⟨hs a ha,he⟩
 · exact(show(stretch σ F).degreeOf 1≤p*F.degreeOf 1 by
    simpa using stretch_width σ F 1).trans (Nat.le_succ _)
 · exact(show(stretch σ F).degreeOf 0≤F.degreeOf 0 by
    simpa using stretch_width σ F 0).trans (Nat.le_succ _)


theorem card(σ:K →+* K)(x:K→K)(hx:Set.InjOn x ↑Γ)
  (hσ:∀a∈Γ,σ a=a∧σ (x a)=x a^p)
  {F:R}{a b:ℕ}(hf:F≠0)(ha:F.degreeOf 0≤a)
  (hb:F.degreeOf 1≤b)(hs:b<p)(h:∀a∈Γ,eval ![a,x a] F=0):
  Γ.card≤a*(p*b+1)+b*(a+1):=by
 let Z (G:R):=Γ.filter fun t=>eval ![t,x t] G=0
 have he:Z F=Γ:=filter_true_of_mem h
 suffices ht:∀A:R,A≠0→ A.degreeOf 0≤a→ A.degreeOf 1≤b →
   (Z A).card≤A.degreeOf 0*(p*b+1)+A.degreeOf 1*(a+1) by
  rw[←he]
  exact(ht F hf ha hb).trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb))
 intro A
 induction A using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact fun h=>(h rfl).elim
 | unit u hu=>
  intro _ _ _
  have hz:Z u= ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun y hy=>
   (hu.map (eval ![y,x y])).ne_zero (mem_filter.mp hy).2)
  rw[hz,card_empty];exact Nat.zero_le _
 | mul f g hf hg ih=>
  intro hne h₀ h₁
  have hfn:=right_ne_zero_of_mul hne
  rw[degreeOf_mul_eq hg.ne_zero hfn] at h₀ h₁
  have hsub:Z (g*f)⊆Z g ∪ Z f:=by
   intro t ht
   obtain⟨hm,he'⟩:=mem_filter.mp ht
   rw[map_mul,mul_eq_zero] at he'
   exact mem_union.mpr (he'.imp (fun h=>mem_filter.mpr ⟨hm,h⟩)
    (fun h=>mem_filter.mpr ⟨hm,h⟩))
  have hl:=cost σ x (Γ:=Z g) (hx.mono (fun _ ht=>(mem_filter.mp ht).1))
   (fun _ ht=>hσ _ (mem_filter.mp ht).1) hg (by omega) (fun _ ht=>(mem_filter.mp ht).2)
  have hr:=ih hfn (by omega) (by omega)
  rw[degreeOf_mul_eq hg.ne_zero hfn,degreeOf_mul_eq hg.ne_zero hfn,
   add_mul,add_mul,add_add_add_comm]
  refine(card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ hr))
  exact hl.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
   (Nat.mul_le_mul_left _ (by omega)) _)) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _)))


end Label

end
section
namespace Label
variable{k:Type} [Field k]
local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)

def axis(x y v z:F₀):Form k →+* F₀:=eval₂Hom ι ![x,y,v,z]

def contact(σ:k →+* k):F₀ →+* F₀:=
 IsFractionRing.lift (g:=(ιp).comp (Polynomial.mapRingHom σ))
  ((RatFunc.algebraMap_injective k).comp (Polynomial.map_injective σ σ.injective))

@[simp] theorem contact_polynomial (σ:k →+* k) (g:Polynomial k):
  contact σ (ιp g)=ιp (g.map σ):=by
 unfold contact
 rw[IsFractionRing.lift_algebraMap]
 rfl

@[simp] theorem contact_C (σ:k →+* k) (z:k):
  contact σ (ι z)=ι (σ z):=by
 rw[←RatFunc.algebraMap_C,contact_polynomial,Polynomial.map_C,RatFunc.algebraMap_C]

@[simp] theorem contact_X (σ:k →+* k):
  contact σ Ξ=Ξ:=by
 rw[←RatFunc.algebraMap_X,contact_polynomial,Polynomial.map_X,RatFunc.algebraMap_X]

def chart(v:F₀):Form k →+* MvPolynomial (Fin 2) F₀:=
 eval₂Hom (C.comp ι) ![C Ξ,X 0,C v,X 1]

theorem chart_width(v:F₀)(F:Form k)(i:Fin 2):
  (chart v F).degreeOf i≤F.degreeOf (if i=0 then 1 else 3):=by
 conv_lhs=>rw[F.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 unfold chart
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp only[RingHom.comp_apply,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Finset.univ_eq_empty,Finset.prod_empty,mul_one]
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
  ((Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
   (Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
    (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_))
 fin_cases i
 · simpa[degreeOf_X] using le_degreeOf_of_mem_support 1 hm
 · simpa[degreeOf_X] using le_degreeOf_of_mem_support 3 hm

@[simp] theorem chart_axis (y v z:F₀) (F:Form k):
  eval ![y,z] (chart v F)=axis Ξ y v z F:=by
 suffices h:(eval ![y,z]).comp (chart v)=axis Ξ y v z by
  exact DFunLike.congr_fun h _
 apply MvPolynomial.ringHom_ext
 · intro b;simp[axis,chart]
 intro i
 fin_cases i<;>simp[axis,chart]

theorem axis_constants(y v z:k)(F:Form k):
  axis Ξ (ι y) (ι v) (ι z) F =
   ιp (eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C y,Polynomial.C v,Polynomial.C z] F):=by
 suffices h:axis Ξ (ι y) (ι v) (ι z) =
   (ιp).comp (eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C y,Polynomial.C v,Polynomial.C z]) by
  exact DFunLike.congr_fun h _
 apply MvPolynomial.ringHom_ext
 · intro b;simp[axis]
 intro i
 fin_cases i<;>simp[axis]

theorem chart_ne[Infinite k]{F:Form k}(hf:F≠0):∃v:k,chart (ι v) F≠0:=by
 by_contra! hn
 apply hf
 apply MvPolynomial.funext
 intro u
 have h:=chart_axis (ι (u 1)) (ι (u 2)) (ι (u 3)) F
 rw[hn,map_zero,axis_constants] at h
 have he:=(RatFunc.algebraMap_injective k) (h.symm.trans (map_zero ιp).symm)
 have hx:(Polynomial.evalRingHom (u 0)).comp
   (eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C (u 1),Polynomial.C (u 2),Polynomial.C (u 3)])
   = eval u:=by
  apply MvPolynomial.ringHom_ext
  · intro b;simp
  intro i
  fin_cases i<;>simp
 rw[←hx,RingHom.comp_apply,he,map_zero,map_zero]

variable[Infinite k][CharP k 2130706433]

theorem bound(σ:k →+* k)(Λ:Finset k)(g:k→ Polynomial k)
  (hg:Set.InjOn g ↑Λ)(hfix:∀z∈Λ,(g z).map σ=g z)
  (ht:∀z∈Λ,σ z=z^2130706433)
  {F:Form k}{a b:ℕ}(hf:F≠0)
  (hy:F.degreeOf 1≤a)(hz:F.degreeOf 3≤b)
  (hb:b<2130706433)
  (h:∀z∈Λ,∀v:k,axis Ξ (ιp (g z)) (ι v) (ι z) F=0):
  Λ.card≤a*(2130706433*b+1)+b*(a+1):=by
 letI:CharP F₀ 2130706433:=charP_of_injective_ringHom (ι).injective _
 letI:Infinite F₀:=Infinite.of_injective ι (ι).injective
 let Y:k→F₀:=fun z=>ιp (g z)
 have hY:Set.InjOn Y ↑Λ:=fun _ ha _ hb h=>hg ha hb ((RatFunc.algebraMap_injective k) h)
 let Γ:=Λ.image Y
 let x':=fun a=>ι (Function.invFunOn Y ↑Λ a)
 have hx (z:k) (hz:z∈Λ):x' (Y z)=ι z:=by
  dsimp only[x']
  rw[hY.leftInvOn_invFunOn hz]
 have hi:Set.InjOn x' ↑Γ:=by
  intro a ha b hb he
  obtain⟨c,hc,rfl⟩:=mem_image.mp ha
  obtain⟨d,hd,rfl⟩:=mem_image.mp hb
  rw[hx c hc,hx d hd] at he
  rw[(ι).injective he]
 have hs:∀t∈Γ,contact σ t=t∧contact σ (x' t)=x' t^2130706433:=by
  intro a ha
  obtain⟨b,hb,rfl⟩:=mem_image.mp ha
  rw[hx b hb,contact_C,ht b hb,map_pow]
  exact⟨by simp[Y,hfix b hb],rfl⟩
 obtain⟨v,hv⟩:=chart_ne hf
 rw[←card_image_of_injOn hY]
 refine card (contact σ) x' hi hs hv ((chart_width _ _ 0).trans hy)
  ((chart_width _ _ 1).trans hz) hb ?_
 intro a ha
 obtain⟨b,hb,rfl⟩:=mem_image.mp ha
 rw[hx b hb,chart_axis]
 exact h b hb v


end Label

end
end
section
open MvPolynomial Finset Aster71.Plane.Quad
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
namespace Label
open Aster71.Plane.Quad.Dense
variable{k:Type} [Field k]{P Q:Form k}

def fixed(z:k):Form k →+* Form k:=
 eval₂Hom C ![X 0,X 1,X 2,C z]

private lemma fixed_twice(z s:k)(P:Form k):
  fixed s (fixed z P)=fixed z P:=by
 have h:(fixed s).comp (fixed z)=fixed z:=by
  ext i
  · simp[fixed]
  fin_cases i<;>simp[fixed]
 exact DFunLike.congr_fun h P

private lemma fixed_val{Φ L:Type} [Field Φ][Field L](ν:Polynomial k →+* Φ)
  (ρ:Φ →+* L)(y v w:Φ)(t:L)(z:k)(F:Form k):
  eval₂Hom (ρ.comp ν) ![ρ y,ρ v,t] (restore (fixed z F)) =
   ρ (eval₂Hom ν ![y,v,w] (restore (fixed z F))):=by
 have h:(eval₂Hom (ρ.comp ν) ![ρ y,ρ v,t]).comp (restore.comp (fixed z)) =
   ρ.comp ((eval₂Hom ν ![y,v,w]).comp (restore.comp (fixed z))):=by
  ext i
  · simp[fixed,restore]
  fin_cases i<;>simp[fixed,restore]
  change eval₂ _ _ (X 1)=ρ (eval₂ _ _ (X 1))
  simp
 exact DFunLike.congr_fun h F

theorem fixed_at(u:Fin 4→k)(z:k)(F:Form k):
  eval u (fixed z F)=eval ![u 0,u 1,u 2,z] F:=by
 have h:(eval u).comp (fixed z)=eval ![u 0,u 1,u 2,z]:=by
  ext i
  · simp[fixed]
  fin_cases i<;>simp[fixed]
 exact DFunLike.congr_fun h F


private lemma lower_restore(F:Form k):lower (restore F)=F:=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp[lower,restore,insertTime]
 | add A B ha hb=>simp only[map_add,ha,hb]
 | mul_X F i hf=>
  rw[map_mul,map_mul,hf,restore,eval₂Hom_X']
  cases i using Fin.cases
  · rw[Fin.cons_zero,lower_C,insert_X]
  · rw[Fin.cons_succ,lower_X]



theorem variation[Infinite k](hpq:Dense.Prepared P Q):
  ∃a b:k,fixed a P*fixed b Q-fixed b P*fixed a Q≠0:=by
 by_contra! hs
 have hc (z:k):fixed z P*Q=P*fixed z Q:=by
  apply MvPolynomial.funext
  intro u
  have hu: ![u 0,u 1,u 2,u 3]=u:=by funext i;fin_cases i<;>rfl
  have he:=congrArg (eval u) (sub_eq_zero.mp (hs z (u 3)))
  rw[map_mul,map_mul,fixed_at,fixed_at,fixed_at,fixed_at,hu] at he
  rw[map_mul,map_mul,fixed_at,fixed_at]
  exact he
 obtain⟨Φ,hΦ,ν,_,_,_,_,_,_,_,_,⟨Y,v,w,hi,L,hL,ρ,s,hq,he⟩,_⟩:=hpq 0
 let μ:=eval₂Hom (ρ.comp ν) ![ρ Y,ρ v,s]
 change μ (restore Q)≠0 at hq
 change μ (restore P)=ρ w*μ (restore Q) at he
 have hzero (z:k):fixed z Q=0:=by
  have hf (F:Form k):μ (restore (fixed z F)) =
    ρ (eval₂Hom ν ![Y,v,w] (restore (fixed z F))):=
   fixed_val ν ρ Y v w s z F
  have hp:=congrArg μ (congrArg restore (hc z))
  rw[map_mul,map_mul,map_mul,map_mul,he,mul_right_comm (ρ w)] at hp
  have hm:=mul_right_cancel₀ hq hp
  have hr:restore (fixed z P)=X 2*restore (fixed z Q):=by
   apply hi
   apply ρ.injective
   rw[map_mul,eval₂Hom_X',map_mul,←hf,←hf]
   exact hm
  have hg:=congrArg lower hr
  rw[lower_restore,map_mul,lower_X,lower_restore] at hg
  change fixed z P=X 3*fixed z Q at hg
  have h0:=congrArg (fixed 0) hg
  have h1:=congrArg (fixed 1) hg
  rw[fixed_twice,map_mul,fixed_twice] at h0 h1
  rw[show fixed (0:k) (X 3)=0 by simp[fixed],zero_mul] at h0
  rw[show fixed (1:k) (X 3)=1 by simp[fixed],one_mul,h0] at h1
  exact h1.symm
 have hz:Q=0:=by
  apply MvPolynomial.funext
  intro u
  have hv:=fixed_at u (u 3) Q
  rw[show ![u 0,u 1,u 2,u 3]=u by funext i;fin_cases i<;>rfl,hzero,map_zero] at hv
  rw[map_zero]
  exact hv.symm
 exact hq (by rw[hz,map_zero,map_zero])



theorem fixed_width(z:k)(A:Form k)(i:Fin 4):
  (fixed z A).degreeOf i≤ if i=3 then 0 else A.degreeOf i:=by
 conv_lhs=>rw[A.as_sum,map_sum]
 apply(degreeOf_sum_le ..).trans
 refine Finset.sup_le fun m hm=> ?_
 unfold fixed
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Finset.univ_eq_empty,Finset.prod_empty,mul_one]
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
  ((Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
   (Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
    (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_))
 fin_cases i
 · simpa[degreeOf_X] using le_degreeOf_of_mem_support 0 hm
 · simpa[degreeOf_X] using le_degreeOf_of_mem_support 1 hm
 · simpa[degreeOf_X] using le_degreeOf_of_mem_support 2 hm
 · simp[degreeOf_X]

theorem eval_fixed{L:Type} [CommRing L](φ:k →+* L)(x y v t:L)
  (z:k)(F:Form k):
  eval₂Hom φ ![x,y,v,t] (fixed z F)=eval₂Hom φ ![x,y,v,φ z] F:=by
 suffices h:(eval₂Hom φ ![x,y,v,t]).comp (fixed z)=eval₂Hom φ ![x,y,v,φ z] by
  exact DFunLike.congr_fun h F
 apply MvPolynomial.ringHom_ext
 · intro r;simp[fixed]
 intro i;fin_cases i<;>simp[fixed]

end Label

end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000
namespace Vertical
open MvPolynomial FormalFlow

variable{k:Type} [Field k]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)

structure Coef(S:Type) where
 E:S
 e:S
 p:S
 q:S
 r:S
 s:S
 t:S
 l:S

variable{S:Type} [CommRing S]

def coef(H:Frm)(ω:Form k →+* S):Coef S:=
 ⟨ω (part H 0 2),ω (part H 2 1),ω (part H 1 1),ω (part H 0 1),
  ω (part H 3 0),ω (part H 2 0),ω (part H 1 0),ω (part H 0 0)⟩

namespace Coef

variable(c:Coef S)
def D:=c.e^2*c.r
def F:=c.e^2*c.s-c.e*c.p*c.r+c.E*c.r^2
def A:=c.D*(c.q*c.e^3-c.E*c.F)+(c.p*c.e^3-c.E*c.D)*c.F-c.e^6*c.t
def B:=c.F*(c.q*c.e^3-c.E*c.F)-c.e^6*c.l
def Z(V:S):=c.e*V^2+c.p*V+c.q
def R(V W:S):=c.E*W^2+c.Z V*W+(c.r*V^3+c.s*V^2+c.t*V+c.l)

theorem divide(V W:S)(hA:c.A=0)(hB:c.B=0):
  c.e^6*c.R V W =
  (c.e^3*W+(c.D*V+c.F))*(c.e^3*(c.E*W+c.Z V)-c.E*(c.D*V+c.F)):=by
 unfold A at hA
 unfold B at hB
 simp only[R,Z,D,F] at hA hB ⊢
 linear_combination -V*hA-hB

end Coef

def raw(H:Frm):Coef (Form k):=coef H (RingHom.id _)

theorem raw_A(H:Frm)(ω:Form k →+* S):
  ω (raw H).A=(coef H ω).A:=by
 simp only[raw,coef,Coef.A,Coef.D,Coef.F,RingHom.id_apply,map_add,map_sub,map_mul,map_pow]

theorem raw_B(H:Frm)(ω:Form k →+* S):
  ω (raw H).B=(coef H ω).B:=by
 simp only[raw,coef,Coef.B,Coef.F,RingHom.id_apply,map_add,map_sub,map_mul,map_pow]

theorem raw_width{H:Frm}(hb:H.totalDegree≤18)(i:Fin 4)(hi:i=1∨i=3):
  (raw H).A.degreeOf i≤7*(if i=1 then 18 else 0) ∧
  (raw H).B.degreeOf i≤7*(if i=1 then 18 else 0):=by
 let C₀:=if i=1 then 18 else 0
 have h (j k:ℕ):(part H j k).degreeOf i≤C₀:=by
  rcases hi with rfl|rfl
  · exact degree_part_y hb j k
  · rw[part_free]
    omega
 let c:=raw H
 have hD:c.D.degreeOf i≤3*C₀:=by
  refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) (h 3 0)).trans ?_)
  change 2*(part H 2 1).degreeOf i+C₀≤_
  have:=h 2 1
  omega
 have hF:c.F.degreeOf i≤3*C₀:=by
  unfold Coef.F
  apply(degreeOf_add_le ..).trans
  refine max_le ((degreeOf_sub_le ..).trans (max_le ?_ ?_)) ?_
  · refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) (h 2 0)).trans ?_)
    change 2*(part H 2 1).degreeOf i+C₀≤_
    have:=h 2 1;omega
  · refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
     (Nat.add_le_add (h 2 1) (h 1 1))) (h 3 0)).trans ?_)
    omega
  · refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (h 0 2) (degreeOf_pow_le ..)).trans ?_)
    change C₀+2*(part H 3 0).degreeOf i≤_
    have:=h 3 0;omega
 have ht (A:Form k) (j k:ℕ) (ha:A.degreeOf i≤3*C₀):
   (part H j k*c.e^3-c.E*A).degreeOf i≤4*C₀:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
   ((Nat.add_le_add (h j k) (degreeOf_pow_le ..)).trans ?_))
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add (h 0 2) ha).trans ?_)))
  · change C₀+3*(part H 2 1).degreeOf i≤_
    have:=h 2 1;omega
  · omega
 have he (j:ℕ):(c.e^6*part H j 0).degreeOf i≤7*C₀:=by
  refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) (h j 0)).trans ?_)
  change 6*(part H 2 1).degreeOf i+C₀≤_
  have:=h 2 1;omega
 constructor
 · refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add hD (ht _ 0 1 hF)).trans ?_))
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add (ht _ 1 1 hD) hF).trans ?_)))) (he 1))
   all_goals change _≤7*C₀;omega
 · refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
    ((Nat.add_le_add hF (ht _ 0 1 hF)).trans ?_)) (he 0))
   change _≤7*C₀;omega

private def up:Form k →+* Frm:=
 eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,X 0,X 1,0]

private theorem up_image:image (up (k:=k)) (X 2) (X 3)=RingHom.id _:=by
 have he:Polynomial.eval₂RingHom ((up (k:=k)).comp C) (up (X 0))=C:=by
  ext a<;>simp[up]
 unfold image
 rw[he]
 ext1
 · apply RingHom.ext
   intro p
   simp
 · rename_i i
   fin_cases i<;>simp[up]

private theorem up_degree(A:Form k):degreeOf 3 (up A)=0:=by
 induction A using MvPolynomial.induction_on with
 | C c=>simp[up]
 | add p q hp hq=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (by rw[hp,hq];simp))
 | mul_X p i hp=>
  rw[map_mul]
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  rw[hp]
  fin_cases i<;>simp[up,degreeOf_X]


theorem forget_label(F:Form k)(h:F.degreeOf 3=0)
  (ι:k →+* S)(x y v s t:S):
  eval₂Hom ι ![x,y,v,s] F=eval₂Hom ι ![x,y,v,t] F:=by
 refine eval₂Hom_congr' rfl ?_ rfl
 intro i hi _
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 fin_cases i<;>first | rfl | exact(hn h).elim

private theorem up_ne{A:Form k}(ha:A≠0)(hd:degreeOf 3 A=0):
  up A≠0:=by
 let f:Frm →+* Form k:=eval₂Hom (Polynomial.eval₂RingHom C (X 0)) ![X 1,X 2,0,0]
 have he:f.comp up=Label.fixed (0:k):=by
  apply MvPolynomial.ringHom_ext
  · intro r;simp[f,up,Label.fixed]
  intro i
  fin_cases i<;>simp[f,up,Label.fixed]
 have hid:(eval₂Hom C ![X 0,X 1,X 2,X 3]:Form k →+* Form k)=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro r;simp
  intro i;fin_cases i<;>simp
 intro h
 have hc:Label.fixed (0:k) A=0:=by rw[←he,RingHom.comp_apply,h,map_zero]
 unfold Label.fixed at hc
 rw[forget_label A hd _ _ _ _ _ (X 3),hid] at hc
 exact ha hc

theorem residual{H:Frm}(hw:weightedTotalDegree Fin.val H≤7)
  (hp:part H 2 1≠0)(hHs:Prime H)(hW:degreeOf 3 H=2):
  (raw H).A≠0∨(raw H).B≠0:=by
 by_contra! h
 let c:=coef H up
 have hA:c.A=0:=by rw[show c.A=up (raw H).A from (raw_A H _).symm,h.1,map_zero]
 have hB:c.B=0:=by rw[show c.B=up (raw H).B from (raw_B H _).symm,h.2,map_zero]
 have hR:c.R (X 2) (X 3)=H:=by
  have h:=expand hw up (X 2) (X 3)
  rw[up_image,RingHom.id_apply] at h
  exact h.symm
 have he:=c.divide (X 2) (X 3) hA hB
 rw[hR] at he
 have he₀:c.e≠0:=up_ne hp (part_free H 2 1)
 have hn:=mul_ne_zero (pow_ne_zero 6 he₀) hHs.ne_zero
 rw[he] at hn
 have h₀:(c.e^3).degreeOf 3≤0:=by
  refine(degreeOf_pow_le ..).trans ?_
  change 3*(up (part H 2 1)).degreeOf 3≤_
  simp[up_degree]
 have hD:(c.D*X 2+c.F).degreeOf 3≤0:=by
  have hD:c.D=up (raw H).D:=by simp[c,raw,coef,Coef.D]
  have hF:c.F=up (raw H).F:=by simp[c,raw,coef,Coef.F]
  rw[hD,hF]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  all_goals simp[up_degree,degreeOf_X]
 have hZ:(c.Z (X 2)).degreeOf 3≤0:=by
  unfold Coef.Z
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans
   (max_le ((degreeOf_mul_le ..).trans ((Nat.add_le_add le_rfl (degreeOf_pow_le ..)).trans ?_))
    ((degreeOf_mul_le ..).trans ?_))) ?_)
  all_goals simp[c,coef,up_degree,degreeOf_X]
 have hd:c.E.degreeOf 3=0:=up_degree _
 have reject (L:Frm) (hl:L≠0) (ht:L.degreeOf 3≤1) (ht':H∣L):False:=by
  obtain⟨a,rfl⟩:=ht'
  rw[degreeOf_mul_eq hHs.ne_zero (right_ne_zero_of_mul hl),hW] at ht
  omega
 rcases hHs.dvd_or_dvd (show H∣_ from he ▸ dvd_mul_left H (c.e^6)) with h|h
 · refine reject _ (left_ne_zero_of_mul hn) ?_ h
   refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) (hD.trans Dp))
   rw[degreeOf_X];simp[Nat.eq_zero_of_le_zero h₀]
 · refine reject _ (right_ne_zero_of_mul hn) ?_ h
   refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans
    ((Nat.add_le_add h₀ ((degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
     (hZ.trans (by decide:0≤1))))).trans Dp))
     ((degreeOf_mul_le ..).trans ?_))
   · simp[hd,degreeOf_X]
   · omega


end Vertical

end
section
open Polynomial
variable{K:Type} [Field K]
variable[CharP K 2130706433]
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
private theorem branch_constant{W D g U Y:K[X]}
  (hW:X∣W)(hD:X∣D)(hg:X^3∣g)(hgp:g≠0)
  (hd:D.natDegree≤3)(hgd:g.natDegree≤6)
  (hU:U.natDegree≤3)(hu:U.eval 0≠0)(hy:Y.eval 0= -(U.eval 0)^2)
  (he:Y^2=(U-W)^2*((U-D)^2-4*g)):
  ∃c:K,Y=(U-W)*(2*(C c*X^3)-(U-D)) ∧
   (C c*X^3)*(U-D-C c*X^3)=g:=by
 have h2:(2:K)≠0:=by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
 have h4:(4:K[X])≠0:=by
  have:(4:K)≠0:=by
   simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp)
  simpa only[map_ofNat] using C_ne_zero.mpr this
 rw[X_dvd_iff,coeff_zero_eq_eval_zero] at hW hD
 have hun:U-W≠0:=sub_ne_zero.mpr (fun e=>hu (e.symm ▸ hW))
 obtain⟨J,hJ⟩:=(IsIntegrallyClosed.pow_dvd_pow_iff (by decide:2≠0)).mp
  (show(U-W)^2∣Y^2 from ⟨_,he⟩)
 have he':J^2=(U-D)^2-4*g:=by
  rw[hJ,mul_pow] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hun) he
 have hj:J.eval 0= -U.eval 0:=by
  rw[hJ,eval_mul,eval_sub,hW,sub_zero] at hy
  apply mul_left_cancel₀ hu
  rw[hy];ring
 let A:=C ((2:K)⁻¹)*(J+(U-D))
 have hA:2*A=J+(U-D):=by
  have:(2:K[X])*C ((2:K)⁻¹)=1:=by rw[←map_ofNat C 2,←map_mul,mul_inv_cancel₀ h2,map_one]
  unfold A;rw[←mul_assoc,this,one_mul]
 have hprod:A*(U-D-A)=g:=by
  apply mul_left_cancel₀ h4
  linear_combination -(he')+(J+(U-D)-2*A-2*J)*hA
 have hA₀:A.eval 0=0:=by simp[A,hj,hD]
 have hn:¬ X∣U-D-A:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero]
  simpa[hA₀,hD] using hu
 have hak:X^3∣A:=
  prime_X.pow_dvd_of_dvd_mul_right _ hn (hprod.symm ▸ hg)
 have han:A≠0:=left_ne_zero_of_mul (hprod.symm ▸ hgp)
 have ha:A.natDegree≤3:=by
  by_contra! ht
  have ht':(U-D).natDegree<A.natDegree:=(natDegree_sub_le ..).trans_lt (by omega)
  have h₁:=natDegree_mul han (right_ne_zero_of_mul (hprod.symm ▸ hgp))
  rw[hprod,natDegree_sub_eq_right_of_natDegree_lt ht'] at h₁
  omega
 obtain⟨T,hT⟩:=hak
 have hdeg:T.natDegree=0:=by
  have ht:T≠0:=right_ne_zero_of_mul (hT ▸ han)
  rw[hT,natDegree_mul (pow_ne_zero 3 X_ne_zero) ht,natDegree_X_pow] at ha
  omega
 have ht:C (T.coeff 0)*X^3=A:=by rw[←eq_C_of_natDegree_eq_zero hdeg,mul_comm,←hT]
 refine⟨T.coeff 0,?_,by rw[ht,hprod]⟩
 rw[ht,hA,add_sub_cancel_right,←hJ]

theorem quartic_unique{a b r s W D g U V Y Z:K[X]}
  (hW:X∣W)(hD:X∣D)(hg:X^3∣g)(hgp:g≠0)
  (hd:D.natDegree≤3)(hgd:g.natDegree≤6)
  (hs:∀p:K[X],(p^2+r*X*p+s*X^2)^2+4*(a*X^4*p+b*X^5) =
   (p-W)^2*((p-D)^2-4*g))
  (hU:U.natDegree≤3)(hu:U.eval 0≠0)(hy:Y.eval 0= -(U.eval 0)^2)
  (he:Y^2=(U^2+r*X*U+s*X^2)^2+4*(a*X^4*U+b*X^5))
  (hV:V.natDegree≤3)(hv:V.eval 0≠0)(hz:Z.eval 0= -(V.eval 0)^2)
  (hf:Z^2=(V^2+r*X*V+s*X^2)^2+4*(a*X^4*V+b*X^5))
  (x:K)(hx:x≠0)(hp:Y.eval x≠0)
  (h:U.eval x=V.eval x)(h':Y.eval x=Z.eval x):U=V:=by
 obtain⟨c,hc,hc'⟩:=branch_constant hW hD hg hgp hd hgd hU hu hy (he.trans (hs U))
 obtain⟨d,hd₁,hd'⟩:=branch_constant hW hD hg hgp hd hgd hV hv hz (hf.trans (hs V))
 rw[hc,hd₁] at h'
 rw[hc] at hp
 simp only[eval_mul,eval_sub,eval_pow,eval_X,eval_ofNat,eval_C,←h] at h' hp
 have eq:=sub_left_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul hp) h')
 have h2:(2:K)≠0:=by
  simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
 have:c=d:=mul_right_cancel₀ (pow_ne_zero _ hx) (mul_left_cancel₀ h2 eq)
 subst d
 exact sub_left_inj.mp (sub_left_inj.mp
  (mul_left_cancel₀ (left_ne_zero_of_mul (hc'.symm ▸ hgp)) (hc'.trans hd'.symm)))


end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Vertical
variable{S T:Type} [CommRing S][CommRing T]

namespace Coef
variable(c:Coef S)
def map(φ:S →+* T):Coef T:=
 ⟨φ c.E,φ c.e,φ c.p,φ c.q,φ c.r,φ c.s,φ c.t,φ c.l⟩

def f(x:S):=c.e*c.s-(c.p-x*c.r)*c.r
def a(x:S):=c.r*(c.e*c.q-x*c.f x)+(c.p-x*c.r)*c.f x-c.e^2*c.t
def b(x:S):=c.f x*(c.e*c.q-x*c.f x)-c.e^3*c.l
def u(x:S):=c.p-2*x*c.r
def w(x:S):=c.e*c.q-2*x*c.f x

def eqn(x N J:S):=
 J^2+(N^2+c.p*x*N+c.e*c.q*x^2)*J+
  x^2*(c.r*N^3+c.e*c.s*x*N^2+c.e^2*c.t*x^2*N+c.e^3*c.l*x^3)=0
def spectral(x N J:S):=2*J+N^2+c.p*x*N+c.e*c.q*x^2

theorem compare{x:S}(he:c.E=c.e*x)(ha:c.A≠0∨c.B≠0):
  c.a x≠0∨c.b x≠0:=by
 have hA:c.A=c.e^4*c.a x:=by unfold A a f D F;rw[he];ring
 have hB:c.B=c.e^3*c.b x:=by unfold B b f F;rw[he];ring
 rw[hA,hB] at ha
 exact ha.imp right_ne_zero_of_mul right_ne_zero_of_mul

theorem discriminant(x N J:S)(h:c.eqn x N J):
  (c.spectral x N J)^2=(N^2+c.u x*x*N+c.w x*x^2)^2+
   4*(c.a x*x^4*N+c.b x*x^5):=by
 unfold eqn at h
 simp only[spectral,u,w,a,b,f]
 linear_combination 4*h

theorem discr_map(φ:S →+* T){x:S}(N J:T)
  (h:(c.map φ).eqn (φ x) N J):
  ((c.map φ).spectral (φ x) N J)^2=
   (N^2+φ (c.u x*x)*N+φ (c.w x*x^2))^2+4*(φ (c.a x*x^4)*N+φ (c.b x*x^5)):=by
 simpa only[map,a,b,u,w,f,map_mul,map_add,map_sub,map_pow,map_ofNat] using
  (c.map φ).discriminant (φ x) N J h

theorem eqn_of_scaled[IsDomain S]{x α β P J:S}(hE:c.E=c.e*x)
  (hx:x≠0)(hm:α*β=1)
  (he:c.E*J^2+(c.e*P^2+c.p*P*(α*x)+c.q*(α*x)^2)*(α*x)*J+
   (c.r*P^3+c.s*P^2*(α*x)+c.t*P*(α*x)^2+c.l*(α*x)^3)*(α*x)^3=0):
  c.eqn x (c.e*β*P) (c.e^2*β^3*J):=by
 obtain⟨M,hM⟩:∃M,P=α*M:=⟨β*P,by rw[←mul_assoc,hm,one_mul]⟩
 obtain⟨L,hL⟩:∃L,J=α^3*L:=⟨β^3*J,by rw[←mul_assoc,←mul_pow,hm,one_pow,one_mul]⟩
 have hα:α≠0:=left_ne_zero_of_mul (hm.symm ▸ (one_ne_zero:(1:S)≠0))
 have h₀:c.e*L^2+(c.e*M^2+c.p*M*x+c.q*x^2)*L+
   (c.r*M^3+c.s*M^2*x+c.t*M*x^2+c.l*x^3)*x^2=0:=by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 6 hα) hx)
  rw[hM,hL,hE] at he
  linear_combination he
 have h₁:c.e*β*P=c.e*M:=by rw[hM,←mul_assoc,mul_assoc c.e,mul_comm β,hm,mul_one]
 have h₂:c.e^2*β^3*J=c.e^2*L:=by
  rw[hL,←mul_assoc,mul_assoc (c.e^2),mul_comm (β^3),←mul_pow,hm,one_pow,mul_one]
 rw[h₁,h₂]
 unfold eqn
 linear_combination c.e^3*h₀
end Coef

open Polynomial

variable{K:Type} [Field K]
structure Small(c:Coef K[X]):Prop where
 he:c.e.natDegree≤0
 hp:c.p.natDegree≤2
 hq:c.q.natDegree≤4
 hr:c.r.natDegree≤1
 hs:c.s.natDegree≤3
 ht:c.t.natDegree≤5
 hl:c.l.natDegree≤7

theorem Small.width{c:Coef K[X]}(hc:Small c):
  (c.a X).natDegree≤5∧(c.b X).natDegree≤7 ∧
   (c.u X).natDegree≤2∧(c.w X).natDegree≤4:=by
 obtain⟨he,hp,hq,hr,hs,ht,hl⟩:=hc
 have hx:(X:K[X]).natDegree≤1:=natDegree_X.le
 have hd {A B:K[X]} {m n:ℕ} (ha:A.natDegree≤ m) (hb:B.natDegree≤n):
   (A*B).natDegree≤ m+n:=(natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
 have hr':(c.p-X*c.r).natDegree≤2:=
  (natDegree_sub_le ..).trans (max_le hp (hd hx hr))
 have hf:(c.f X).natDegree≤3:=
  (natDegree_sub_le ..).trans (max_le (hd he hs) (hd hr' hr))
 have hq':(c.e*c.q-X*c.f X).natDegree≤4:=
  (natDegree_sub_le ..).trans (max_le (hd he hq) (hd hx hf))
 have he' (n:ℕ):(c.e^n).natDegree≤0:=by rw[natDegree_pow,Nat.eq_zero_of_le_zero he,mul_zero]
 have h2:(2*X:K[X]).natDegree≤1:=by
  rw[←map_ofNat C 2];exact(natDegree_C_mul_le ..).trans hx
 exact⟨(natDegree_sub_le ..).trans (max_le (natDegree_add_le_of_degree_le
  (hd hr hq') (hd hr' hf)) (hd (he' 2) ht)),
  (natDegree_sub_le ..).trans (max_le (hd hf hq') (hd (he' 3) hl)),
  (natDegree_sub_le ..).trans (max_le hp (hd h2 hr)),
  (natDegree_sub_le ..).trans (max_le (hd he hq) (hd h2 hf))⟩


end Vertical

end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
namespace Label
open scoped Classical

variable{k:Type} [Field k]

section
open Polynomial

private theorem shifted(P:k[X])(t:k)[CharP k 2130706433]:
  (X-C t)^2130706433∣P.comp (X^2130706433)-C (P.eval (t^2130706433)):=by
 letI:Fact (Nat.Prime 2130706433):=
  ⟨(CharP.char_is_prime_or_zero k 2130706433).resolve_right Dp⟩
 have h:=map_dvd (compRingHom (X^2130706433))
  (X_sub_C_dvd_sub_C_eval (p:=P) (a:=t^2130706433))
 rw[map_sub,map_sub] at h
 change X.comp (X^2130706433)-(C (t^2130706433)).comp (X^2130706433) ∣
  P.comp (X^2130706433)-(C _).comp _ at h
 rw[X_comp,C_comp,C_comp] at h
 rw[sub_pow_char,map_pow] at *
 exact h

private theorem spaced{P Q R S:k[X]} [CharP k 2130706433]
  (hR:R.natDegree≤359)(hS:S.natDegree≤359)
  (h:P.comp (X^2130706433)*S=Q.comp (X^2130706433)*R)(t:k):
  C (P.eval (t^2130706433))*S=C (Q.eval (t^2130706433))*R:=by
 have hd:(X-C t)^2130706433 ∣
   C (P.eval (t^2130706433))*S-C (Q.eval (t^2130706433))*R:=by
  have h₁:=dvd_mul_of_dvd_left (shifted P t) S
  have h₂:=dvd_mul_of_dvd_left (shifted Q t) R
  rw[sub_mul,h] at h₁
  rw[sub_mul] at h₂
  simpa only[sub_sub_sub_cancel_left] using dvd_sub h₂ h₁
 by_contra hn
 have h₀:=natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
 rw[natDegree_pow,natDegree_X_sub_C] at h₀
 have ht:=h₀.trans ((natDegree_sub_le _ _).trans
  (max_le ((natDegree_C_mul_le ..).trans hS) ((natDegree_C_mul_le ..).trans hR)))
 exact(by decide:¬2130706433*1≤359) ht

theorem separate[CharP k 2130706433]{P Q R S:k[X]}
  (hP:P.natDegree≤359)(hQ:Q.natDegree≤359)
  (hR:R.natDegree≤359)(hS:S.natDegree≤359)
  (hS₀:S≠0)(σ:k →+* k)(hσ:∀z,σ z^2130706433=z)
  (a b:k)(h:P.eval a*Q.eval b-P.eval b*Q.eval a≠0)
  (Λ:Finset k)(he:∀z∈Λ,P.eval z*S.eval (σ z)=R.eval (σ z)*Q.eval z):
  Λ.card≤359*2130706433+359:=by
 let L:=P.comp (X^2130706433)*S-Q.comp (X^2130706433)*R
 have hl:L≠0:=by
  intro e
  have hi (z:k):C (P.eval z)*S=C (Q.eval z)*R:=by
   have hp:=spaced hR hS (sub_eq_zero.mp e) (σ z)
   rwa[hσ] at hp
  apply(mul_ne_zero (C_ne_zero.mpr h) hS₀)
  rw[map_sub,map_mul,map_mul]
  linear_combination C (Q.eval b)*hi a-C (Q.eval a)*hi b
 rw[←Finset.card_image_of_injective Λ σ.injective]
 refine(card_le_degree_of_subset_roots (p:=L) ?_).trans ((natDegree_sub_le _ _).trans
  (max_le ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_)))
 · intro u hu
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
   rw[mem_roots hl,IsRoot.def]
   unfold L
   rw[eval_sub,eval_mul,eval_mul,eval_comp,eval_comp,eval_pow,eval_X,hσ,he z hz,mul_comm]
   exact sub_self _
 · rw[natDegree_comp,natDegree_X_pow]
   exact Nat.add_le_add (Nat.mul_le_mul_right _ hP) hS
 · rw[natDegree_comp,natDegree_X_pow]
   exact Nat.add_le_add (Nat.mul_le_mul_right _ hQ) hR

end
open MvPolynomial Aster71.Plane.Quad

def strand{K:Type} [CommRing K](ι:k →+* K)(x y v:K):
  Form k →+* Polynomial K:=
 eval₂Hom (Polynomial.C.comp ι) ![Polynomial.C x,Polynomial.C y,Polynomial.C v,Polynomial.X]

theorem strand_width{K:Type} [CommRing K][IsDomain K](ι:k →+* K)
  (x y v:K)(F:Form k):(strand ι x y v F).natDegree≤F.degreeOf 3:=by
 conv_lhs=>rw[F.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=> ?_
 unfold strand
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp only[Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Finset.univ_eq_empty,Finset.prod_empty,mul_one,RingHom.comp_apply,←map_pow]
 exact(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans
  ((Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_X_pow_le ..).trans
   (le_degreeOf_of_mem_support 3 hm))))

theorem strand_eval{K:Type} [CommRing K](ι:k →+* K)
  (x y v t:K)(F:Form k):
  (strand ι x y v F).eval t=eval₂Hom ι ![x,y,v,t] F:=by
 suffices hh:(Polynomial.evalRingHom t).comp (strand ι x y v)=eval₂Hom ι ![x,y,v,t] by
  exact DFunLike.congr_fun hh _
 apply MvPolynomial.ringHom_ext
 · intro r;simp[strand]
 intro i;fin_cases i<;>simp[strand]

def Same(P Q R S:Form k)(z z':k):Prop:=
 ∀y v:Polynomial k,let ev:=fun c=>eval₂Hom Polynomial.C ![Polynomial.X,y,v,Polynomial.C c]
  ev z P*ev z' S=ev z' R*ev z Q

private theorem same_at{P Q R S:Form k}{z z' :k}
  (h:Same P Q R S z z')(x y v:k):
  eval ![x,y,v,z] P*eval ![x,y,v,z'] S=eval ![x,y,v,z'] R*eval ![x,y,v,z] Q:=by
 have hh (t:k):(Polynomial.evalRingHom x).comp (eval₂Hom Polynomial.C
   ![Polynomial.X,Polynomial.C y,Polynomial.C v,Polynomial.C t])=eval ![x,y,v,t]:=by
  apply MvPolynomial.ringHom_ext
  · intro r;simp
  intro i;fin_cases i<;>simp
 have he:=congrArg (Polynomial.evalRingHom x) (h (Polynomial.C y) (Polynomial.C v))
 rw[map_mul,map_mul] at he
 simp only[←hh,RingHom.comp_apply]
 exact he

theorem distinct[Infinite k][CharP k 2130706433]
  (P Q R S:Form k)(σ:k →+* k)(hσ:∀z,σ z^2130706433=z)
  (hpq:Dense.Prepared P Q)(hs:S≠0)
  (hP:degreeOf 3 P≤359)(hQ:degreeOf 3 Q≤359)
  (hR:degreeOf 3 R≤359)(hS:degreeOf 3 S≤359)
  (Λ:Finset k)(he:∀z∈Λ,Same P Q R S z (σ z)):
  Λ.card≤359*2130706433+359:=by
 obtain⟨a,b,hd⟩:=variation hpq
 obtain⟨u,hu⟩:∃u:Fin 4→k,eval u
   ((fixed a P*fixed b Q-fixed b P*fixed a Q)*S)≠0:=by
  by_contra! hz
  exact mul_ne_zero hd hs (MvPolynomial.funext fun u=>(hz u).trans (map_zero _).symm)
 rw[map_mul,map_sub,map_mul,map_mul,fixed_at,fixed_at,fixed_at,fixed_at] at hu
 let ι₀:=strand (RingHom.id k) (u 0) (u 1) (u 2)
 have ev (t:k) (F:Form k):
   (ι₀ F).eval t=eval ![u 0,u 1,u 2,t] F:=strand_eval _ _ _ _ _ _
 refine separate (P:=ι₀ P) (Q:=ι₀ Q) (R:=ι₀ R) (S:=ι₀ S) ((strand_width _ _ _ _ _).trans hP) ((strand_width _ _ _ _ _).trans hQ)
  ((strand_width _ _ _ _ _).trans hR) ((strand_width _ _ _ _ _).trans hS) ?_
  σ hσ a b ?_ Λ ?_
 · intro h
   have H:=ev (u 3) S
   rw[h,Polynomial.eval_zero,show ![u 0,u 1,u 2,u 3]=u by funext i;fin_cases i<;>rfl] at H
   exact right_ne_zero_of_mul hu H.symm
 · rw[ev,ev,ev,ev]
   exact left_ne_zero_of_mul hu
 intro z hz
 rw[ev,ev,ev,ev]
 exact same_at (he z hz) _ _ _

end Label

end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
namespace Vertical
open Polynomial
variable{K:Type} [Field K]

local notation "L" => RatFunc K
local notation "M" => RatFunc (RatFunc K)
local notation "ι" => (algebraMap K[X] L)
local notation "κ" => (algebraMap L[X] M)

def extend(K:Type)[Field K]:K[X] →+* RatFunc (RatFunc K):=
 (algebraMap (RatFunc K) (RatFunc (RatFunc K))).comp (algebraMap K[X] (RatFunc K))

def Varied(c:Coef K[X]):Prop:=
 ∃N J:M, ¬ IsAlgebraic L N∧N.num.natDegree≤359∧N.denom.natDegree≤359 ∧
  (c.map (extend K)).eqn (extend K X) N J

theorem varied_of_ratio{c:Coef K[X]}{U V:L[X]}{J:M}{s t:L}
  (hN:U.natDegree≤359)(hD:V.natDegree≤359)
  (hvar:U.eval s*V.eval t-U.eval t*V.eval s≠0)
  (he:(c.map (extend K)).eqn (extend K X) (κ U/κ V) J):Varied c:=by
 have hu:U≠0:=by intro h;simp[h] at hvar
 have hv:V≠0:=by intro h;simp[h] at hvar
 refine⟨_,J,?_,(natDegree_le_of_dvd (RatFunc.num_div_dvd U hv) hu).trans hN,
  (natDegree_le_of_dvd (RatFunc.denom_div_dvd U V) hv).trans hD,he⟩
 apply RatFunc.transcendental_of_ne_C
 rintro ⟨b,hb⟩
 have h₀:=(div_eq_iff (RatFunc.algebraMap_ne_zero hv)).mp hb
 rw[←RatFunc.algebraMap_C,←map_mul] at h₀
 have h₁:=RatFunc.algebraMap_injective _ h₀
 rw[h₁,eval_mul,eval_mul,eval_C,eval_C] at hvar
 apply hvar
 ring

structure Branch(c:Coef K[X]) where
 N:K[X]
 J:K[X]
 degree:N.natDegree≤3
 unit:N.eval 0≠0
 sign:J.eval 0= -(N.eval 0)^2
 valid:c.eqn X N J

def Branch.Y{c:Coef K[X]}(p:Branch c):=c.spectral X p.N p.J

theorem unique[CharP K 2130706433]{c:Coef K[X]}
  (hc:Small c)(he:c.E=c.e*X)(hr:c.A≠0∨c.B≠0)
  (ht:Varied c)(p q:Branch c)(x:K)(hx:x≠0)
  (hp:p.Y.eval x≠0)
  (hN:p.N.eval x=q.N.eval x)(hJ:p.J.eval x=q.J.eval x):p.N=q.N:=by
 letI:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap K L).injective _
 obtain⟨N,J,htr,hf,hg,h⟩:=ht
 have hh:ι (c.a X*X^4)≠0∨ι (c.b X*X^5)≠0:=
  (c.compare he hr).imp
   (fun h=>RatFunc.algebraMap_ne_zero (mul_ne_zero h (pow_ne_zero _ X_ne_zero)))
   (fun h=>RatFunc.algebraMap_ne_zero (mul_ne_zero h (pow_ne_zero _ X_ne_zero)))
 obtain⟨w,hw,hd⟩:=quartic_ratroot _ _ (ι (c.u X*X)) (ι (c.w X*X^2)) hh N
  ((c.map (extend K)).spectral (extend K X) N J) htr (by omega) (by omega)
   (by
    simp only[map_add,map_pow,map_ofNat,map_mul,aeval_X,aeval_C]
    simpa only[extend,RingHom.comp_apply,map_mul,map_pow] using c.discr_map (extend K) N J h)
 obtain⟨W,hW,hD⟩:=quartic_integral (c.a X*X^4) (c.b X*X^5) (c.u X*X) (c.w X*X^2) w hw hd
 obtain⟨ha,hb,hu,hw'⟩:=hc.width
 obtain⟨D,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=quartic_decompose _ _ _ _ ha hb hu hw'
  (c.compare he hr) W hW hD
 refine quartic_unique h₁ h₂ h₃ h₄ h₅ h₆ h₇ p.degree p.unit ?_
  (c.discriminant X _ _ p.valid) q.degree q.unit ?_ (c.discriminant X _ _ q.valid)
  x hx hp hN ?_
 · simp[Coef.spectral,p.sign];ring
 · simp[Coef.spectral,q.sign];ring
 · simp[Coef.spectral,hN,hJ]

end Vertical

end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

def curve(ι:k →+* K)(ξ y γ s:K):Form k →+* K[X]:=
 MvPolynomial.eval₂Hom (C.comp ι) ![C ξ,C y,X+C γ,C s]

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

theorem curve_eval(ι:k →+* K)(ξ y γ s v:K)(A:Form k):
  (curve ι ξ y γ s A).eval v=eval₂Hom ι ![ξ,y,v+γ,s] A:=by
 suffices h:(evalRingHom v).comp (curve ι ξ y γ s)=eval₂Hom ι ![ξ,y,v+γ,s] by
  exact DFunLike.congr_fun h A
 apply MvPolynomial.ringHom_ext
 · intro r;simp[curve]
 intro i;fin_cases i<;>simp[curve]

theorem curve_width(ι:k →+* K)(ξ y γ s:K)(A:Form k):
  (curve ι ξ y γ s A).natDegree≤degreeOf 2 A:=by
 conv_lhs=>rw[A.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=> ?_
 unfold curve
 rw[MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp only[RingHom.comp_apply,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
  Finset.univ_eq_empty,Finset.prod_empty,mul_one,←map_pow]
 refine(natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans
  ((natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans ?_)))
 simpa[natDegree_pow,natDegree_X_add_C] using MvPolynomial.le_degreeOf_of_mem_support 2 hm

theorem curve_diff(ι:k →+* K)(ξ y γ s:K)(A:Form k):
  curve ι ξ y γ s (pderiv 2 A)=(curve ι ξ y γ s A).derivative:=by
 induction A using MvPolynomial.induction_on with
 | C c=>simp[curve,MvPolynomial.pderiv_C]
 | add p q hp hq=>simp only[map_add,hp,hq,derivative_add]
 | mul_X p i hp=>
  have he:curve ι ξ y γ s (pderiv 2 (MvPolynomial.X i)) =
    (curve ι ξ y γ s (MvPolynomial.X i)).derivative:=by
   fin_cases i<;>simp[curve,MvPolynomial.pderiv_X,Pi.single_apply]
  rw[MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,derivative_mul,hp,he]

theorem curve_part(ι:k →+* K)(ξ y γ s t:K)(H:Frm)(i j:ℕ):
  curve ι ξ y γ s (part H i j)=curve ι ξ y γ t (part H i j):=
 forget_label _ (part_free ..) _ _ _ _ _ _

theorem coef_shift(ι:k →+* K)(ξ y γ s t:K)(H:Frm):
  coef H (curve ι ξ y γ s)=coef H (curve ι ξ y γ t):=by
 unfold coef
 simp only[curve_part ι ξ y γ s t]

theorem small_curve(ι:k →+* K)(ξ y γ s:K)(hw:weightedTotalDegree Fin.val H≤7):
  Small (coef H (curve ι ξ y γ s)):=by
 have hd (i j:ℕ):(curve ι ξ y γ s (part H i j)).natDegree≤7-2*i-3*j:=by
  apply(curve_width ..).trans
  by_cases h:part H i j=0
  · simp[h]
  have:=part_degree hw h
  omega
 exact⟨hd 2 1,hd 1 1,hd 0 1,hd 3 0,hd 2 0,hd 1 0,hd 0 0⟩

theorem centerline[Infinite K](ι:k →+* K)(ξ y v s:K)
  (hQ:degreeOf 2 Q≤1)(hw:weightedTotalDegree Fin.val H≤7)
  (hf:part H 0 2*pderiv 2 Q=part H 2 1*Q)
  (hq:eval₂Hom ι ![ξ,y,v,s] (pderiv 2 Q)≠0)
  (he:eval₂Hom ι ![ξ,y,v,s] (part H 2 1)≠0):
  ∃γ α e:K,α≠0∧e≠0∧curve ι ξ y γ s Q=C α*X ∧
   curve ι ξ y γ s (part H 2 1)=C e ∧
   curve ι ξ y γ s (part H 0 2)=C e*X:=by
 obtain⟨a,b,hab⟩:=exists_eq_X_add_C_of_natDegree_le_one ((curve_width ι ξ y 0 s Q).trans hQ)
 have heq:curve ι ξ y 0 s (pderiv 2 Q)=C a:=by
  rw[curve_diff,hab];simp
 have han:a≠0:=by
  have h:=congrArg (eval v) heq
  rw[curve_eval,add_zero,eval_C] at h
  exact h ▸ hq
 let γ:= -b/a
 have hcut:curve ι ξ y γ s Q=C a*X:=by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro u _
  change eval u _=eval u _
  have h':=congrArg (eval (u+γ)) hab
  rw[curve_eval,add_zero,eval_add,eval_mul,eval_C,eval_X,eval_C] at h'
  rw[curve_eval,eval_mul,eval_C,eval_X,h',mul_add]
  have he:a*γ= -b:=by unfold γ;rw[mul_comm,div_mul_cancel₀ _ han]
  rw[he];ring
 have hc:=(small_curve ι ξ y γ s hw).he
 obtain⟨e,he'⟩:∃e,curve ι ξ y γ s (part H 2 1)=C e:=
  ⟨_,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hc)⟩
 have hen:e≠0:=by
  have h:=congrArg (eval (v-γ)) he'
  rw[curve_eval,sub_add_cancel,eval_C] at h
  exact h ▸ he
 refine⟨γ,a,e,han,hen,hcut,he',?_⟩
 have ha:=congrArg (curve ι ξ y γ s) hf
 rw[map_mul,map_mul,curve_diff,hcut,he'] at ha
 apply mul_right_cancel₀ (C_ne_zero.mpr han)
 rw[show(derivative (C a*X))=C a by simp] at ha
 rw[ha];ring


end Vertical

end
section
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "L" => RatFunc K
local notation "M" => RatFunc (RatFunc K)
local notation "ιₐ" => (algebraMap K[X] L)
local notation "ιᵦ" => (algebraMap L[X] M)
local notation "cc" => (RatFunc.C : K →+* L)
local notation "dd" => (RatFunc.C : L →+* M)
local notation "px" => (RatFunc.X : L)

def strand(ι:k →+* K)(ξ y γ:K):Form k →+* Polynomial L:=
 Label.strand ((cc).comp ι) (cc ξ) (cc y) (px+cc γ)

theorem strand_eval(ι:k →+* K)(ξ y γ s:K)(A:Form k):
  (strand ι ξ y γ A).eval (cc s)=ιₐ (curve ι ξ y γ s A):=by
 rw[strand,Label.strand_eval]
 suffices h:eval₂Hom ((cc).comp ι)
   ![cc ξ,cc y,px+cc γ,cc s]=(ιₐ).comp (curve ι ξ y γ s) by
  exact DFunLike.congr_fun h _
 apply MvPolynomial.ringHom_ext
 · intro r;simp[curve]
 intro i;fin_cases i<;>simp[curve]

theorem strand_degree(ι:k →+* K)(ξ y γ:K)(A:Form k):
  (strand ι ξ y γ A).natDegree≤degreeOf 3 A:=Label.strand_width _ _ _ _ _

theorem strand_constant(ι:k →+* K)(ξ y γ s:K)(A:Form k)
  (hd:degreeOf 3 A=0):
  ιᵦ (strand ι ξ y γ A)=extend K (curve ι ξ y γ s A):=by
 have h:(strand ι ξ y γ A).natDegree=0:=
  Nat.eq_zero_of_le_zero ((strand_degree ..).trans_eq hd)
 have eq:strand ι ξ y γ A=C (ιₐ (curve ι ξ y γ s A)):=by
  rw[←strand_eval,eq_C_of_natDegree_eq_zero h,eval_C]
 rw[eq,RatFunc.algebraMap_C,extend,RingHom.comp_apply,RatFunc.algebraMap_eq_C]

theorem strand_map(ι:k →+* K)(ξ y γ s:K)(H:Frm):
  coef H ((ιᵦ).comp (strand ι ξ y γ))=(coef H (curve ι ξ y γ s)).map (extend K):=by
 unfold coef Coef.map
 simp only[RingHom.comp_apply,strand_constant ι ξ y γ s _ (part_free H _ _)]

theorem strand_var(ι:k →+* K)(ξ y γ v s:K)(a b:k)
  (h:eval₂Hom ι ![ξ,y,v,s] (Label.fixed a P*Label.fixed b Q-Label.fixed b P*Label.fixed a Q)≠0):
  let ψ:=strand ι ξ y γ
  (ψ P).eval (cc (ι a))*(ψ Q).eval (cc (ι b)) -
   (ψ P).eval (cc (ι b))*(ψ Q).eval (cc (ι a))≠0:=by
 dsimp only
 rw[map_sub,map_mul,map_mul,Label.eval_fixed,Label.eval_fixed,Label.eval_fixed,Label.eval_fixed] at h
 rw[strand_eval,strand_eval,strand_eval,strand_eval,←map_mul,←map_mul,←map_sub]
 apply RatFunc.algebraMap_ne_zero
 intro he
 have h₀:=congrArg (eval (v-γ)) he
 rw[eval_sub,eval_mul,eval_mul,curve_eval,curve_eval,curve_eval,curve_eval,
  sub_add_cancel,eval_zero] at h₀
 exact h h₀

theorem varied_chart(ι:k →+* K)(ξ y γ v s:K)(a b:k)
  (h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (hp:degreeOf 3 P≤359)(hq:degreeOf 3 Q≤359)
  (hvar:eval₂Hom ι ![ξ,y,v,s] (Label.fixed a P*Label.fixed b Q-Label.fixed b P*Label.fixed a Q)≠0)
  (he:curve ι ξ y γ s (part H 2 1)≠0)
  (hE:curve ι ξ y γ s (part H 0 2)=curve ι ξ y γ s (part H 2 1)*X):
  Varied (coef H (curve ι ξ y γ s)):=by
 let c:=coef H (curve ι ξ y γ s)
 let ψ:=strand ι ξ y γ
 let ω:=(ιᵦ).comp ψ
 let φ:=extend K
 let x:=φ X
 let U:=C (ιₐ (c.e*X))*ψ P
 let V:=ψ Q
 have hv:(ψ P).eval (cc (ι a))*V.eval (cc (ι b)) -
   (ψ P).eval (cc (ι b))*V.eval (cc (ι a))≠0:=strand_var ι ξ y γ v s a b hvar
 have hUV:U.eval (cc (ι a))*V.eval (cc (ι b)) -
   U.eval (cc (ι b))*V.eval (cc (ι a))≠0:=by
  unfold U
  rw[eval_mul,eval_mul,eval_C,eval_C,mul_assoc,mul_assoc,←mul_sub]
  exact mul_ne_zero (RatFunc.algebraMap_ne_zero (mul_ne_zero he X_ne_zero)) hv
 have hn:ω Q≠0:=
  RatFunc.algebraMap_ne_zero (show V≠0 from fun h₀=>hUV (by simp[h₀]))
 have hx:x≠0:=by
  change (algebraMap L M) (ιₐ X)≠0
  intro h₀
  exact RatFunc.algebraMap_ne_zero X_ne_zero ((algebraMap L M).injective (h₀.trans (map_zero _).symm))
 let α:=ω Q/x
 let β:=x/ω Q
 have hα:ω Q=α*x:=(div_mul_cancel₀ _ hx).symm
 have hm:α*β=1:=by unfold α β;field_simp
 let d:=coef H ω
 have hd:d=c.map φ:=strand_map ι ξ y γ s H
 have hd':d.E=d.e*x:=by rw[hd];exact
  (show φ c.E=φ c.e*φ X by rw[←map_mul];exact congrArg φ hE)
 have h₀:d.E*(ω (Ray.chartJetFull P Q))^2+
   (d.e*(ω P)^2+d.p*ω P*ω Q+d.q*ω Q^2)*ω Q*ω (Ray.chartJetFull P Q)+
   (d.r*ω P^3+d.s*ω P^2*ω Q+d.t*ω P*ω Q^2+d.l*ω Q^3)*ω Q^3=0:=
  (h.scaled hw ω).1
 rw[hα] at h₀
 have hs:=d.eqn_of_scaled hd' hx hm h₀
 have hU:ιᵦ U/ιᵦ V=d.e*β*ω P:=by
  have had:ιᵦ (C (ιₐ (c.e*X)))=φ (c.e*X):=by
   rw[RatFunc.algebraMap_C]
   exact DFunLike.congr_fun (RatFunc.algebraMap_eq_C (K:=L)).symm _
  have hde:d.e=φ c.e:=by rw[hd];rfl
  rw[show U=C (ιₐ (c.e*X))*ψ P from rfl,map_mul,had,map_mul,←hde]
  change d.e*x*ω P/ω Q=d.e*(x/ω Q)*ω P
  ring
 refine varied_of_ratio (U:=U) (V:=V) ((natDegree_C_mul_le ..).trans
   ((strand_degree ..).trans hp)) ((strand_degree ..).trans hq) hUV (J:=d.e^2*β^3*ω (Ray.chartJetFull P Q)) ?_
 change (c.map φ).eqn x _ _
 rw[←hd,hU]
 exact hs

end Vertical

end
section
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


theorem jet_zero(ι:k →+* K)(ξ y γ s α:K)(P:Form k)
  (hq:curve ι ξ y γ s Q=C α*X):
  (curve ι ξ y γ s (Ray.chartJetFull P Q)).eval 0 =
   -((curve ι ξ y γ s P).eval 0)^2*α:=by
 simp only[Ray.chartJetFull,Ray.chartJet,map_add,map_mul,map_pow,map_sub,
  curve_diff,hq,derivative_C_mul,derivative_X,eval_mul,eval_add,eval_sub,eval_pow,
  eval_C,eval_X,eval_one]
 ring

structure Chart(ι:k →+* K) (ξ y γ s e α:K) (P Q:Form k) (H:Frm):Prop where
 flow:FormalFlow P Q H
 weight:weightedTotalDegree Fin.val H≤7
 hp:degreeOf 2 P≤3
 unit:(curve ι ξ y γ s P).eval 0≠0
 hq:curve ι ξ y γ s Q=C α*X
 he:curve ι ξ y γ s (part H 2 1)=C e
 hE:curve ι ξ y γ s (part H 0 2)=C e*X
 en:e≠0
 an:α≠0

namespace Chart
variable{ι:k →+* K}{ξ y γ s e α:K}(p:Chart ι ξ y γ s e α P Q H)
include p

theorem valid:
  (coef H (curve ι ξ y γ 0)).eqn X (C e*C α⁻¹*curve ι ξ y γ s P)
    (C e^2*C α⁻¹^3*curve ι ξ y γ s (Ray.chartJetFull P Q)):=by
 rw[coef_shift ι ξ y γ 0 s]
 have h:=(p.flow.scaled p.weight (curve ι ξ y γ s)).1
 rw[p.hq] at h
 have h₂:(coef H (curve ι ξ y γ s)).E=(coef H (curve ι ξ y γ s)).e*X:=by
  change curve ι ξ y γ s (part H 0 2)=curve ι ξ y γ s (part H 2 1)*X
  rw[p.hE,p.he]
 have hm:C α*C α⁻¹=1:=by rw[←map_mul,mul_inv_cancel₀ p.an,map_one]
 have hh:=(coef H (curve ι ξ y γ s)).eqn_of_scaled (P:=curve ι ξ y γ s P)
  (J:=curve ι ξ y γ s (Ray.chartJetFull P Q)) h₂ X_ne_zero hm h
 have he:(coef H (curve ι ξ y γ s)).e=C e:=p.he
 rw[he] at hh
 exact hh

def branch:Branch (coef H (curve ι ξ y γ 0)) where
 N:=C e*C α⁻¹*curve ι ξ y γ s P
 J:=C e^2*C α⁻¹^3*curve ι ξ y γ s (Ray.chartJetFull P Q)
 degree:=by
  apply natDegree_mul_le.trans
  rw[←map_mul,natDegree_C,zero_add]
  exact(curve_width ..).trans p.hp
 unit:=by
  simp only[eval_mul,eval_C]
  exact mul_ne_zero (mul_ne_zero p.en (inv_ne_zero p.an)) p.unit
 sign:=by
  simp only[eval_mul,eval_C,eval_pow,jet_zero ι ξ y γ s α P p.hq]
  have hα:=p.an
  field_simp
 <;>ring
 valid:=p.valid

theorem values(x V W:K)
  (hV:(curve ι ξ y γ s Q).eval x*V=(curve ι ξ y γ s P).eval x)
  (hW:(curve ι ξ y γ s (Ray.chartJetFull P Q)).eval x =
   (curve ι ξ y γ s Q).eval x^3*W):
  p.branch.N.eval x=e*x*V∧p.branch.J.eval x=e^2*x^3*W:=by
 have hα:=p.an
 simp only[branch,eval_mul,eval_C,eval_pow,←hV,hW,p.hq,eval_X]
 constructor<;>field_simp<;>ring

theorem spectral(x V W:K)
  (hN:p.branch.N.eval x=e*x*V)(hJ:p.branch.J.eval x=e^2*x^3*W):
  p.branch.Y.eval x=e*x^2*
   (2*(curve ι ξ y γ s (part H 0 2)).eval x*W+
    ((curve ι ξ y γ s (part H 2 1)).eval x*V^2+
    (curve ι ξ y γ s (part H 1 1)).eval x*V+(curve ι ξ y γ s (part H 0 1)).eval x)):=by
 unfold Branch.Y Coef.spectral
 simp only[eval_add,eval_mul,eval_pow,eval_X,eval_ofNat,hN,hJ]
 simp only[coef,curve_part ι ξ y γ 0 s,p.hE,p.he,eval_C,eval_mul,eval_X]
 ring

end Chart

end Vertical

end
end
end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


theorem project_curve(ι:k →+* K)(ξ y γ s:K)(σ:k →+* k)(τ:K →+* K)
  (hτ:∀a,τ (ι a)=ι (σ a))(hξ:τ ξ=ξ)(hy:τ y=y)(A:Form k):
  curve ι ξ y (τ γ) (τ s) (MvPolynomial.map σ A)=(curve ι ξ y γ s A).map τ:=by
 suffices (curve ι ξ y (τ γ) (τ s)).comp (MvPolynomial.map σ) =
   (mapRingHom τ).comp (curve ι ξ y γ s) from DFunLike.congr_fun this A
 apply MvPolynomial.ringHom_ext
 · intro a;simp[curve,hτ]
 intro i;fin_cases i<;>simp[curve,hξ,hy]

theorem jet_root(ι:k →+* K)(ξ y γ s α:K)(hf:FormalFlow P Q H)
  (hw:weightedTotalDegree Fin.val H≤7)
  (hq:curve ι ξ y γ s Q=C α*X)
  (hp:(curve ι ξ y γ s P).eval 0≠0)(hα:α≠0):
  (curve ι ξ y γ s (part H 0 2)).eval 0=0:=by
 have h:=congrArg (eval 0) (hf.scaled hw (curve ι ξ y γ s)).1
 simp only[hq,eval_add,eval_mul,eval_pow,jet_zero ι ξ y γ s α P hq,eval_C,eval_X,eval_zero,
  mul_zero,zero_mul,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),add_zero] at h
 exact(mul_eq_zero.mp h).resolve_right
  (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp)) hα))

theorem mapped_width(σ:k →+* k)(i:Fin 4)(A:Form k):
  degreeOf i (MvPolynomial.map σ A)=degreeOf i A:=by
 rw[MvPolynomial.degreeOf_eq_sup,MvPolynomial.support_map_of_injective _ σ.injective,
  ←MvPolynomial.degreeOf_eq_sup]

namespace Chart
variable{ι:k →+* K}{ξ y γ s e α:K}(p:Chart ι ξ y γ s e α P Q H)
include p

theorem mapped(σ:k →+* k)(τ:K →+* K)
  (hτ:∀a,τ (ι a)=ι (σ a))(hξ:τ ξ=ξ)(hy:τ y=y)
  (hf:FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H):
  Chart ι ξ y γ (τ s) e (τ α) (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H:=by
 have hq:curve ι ξ y (τ γ) (τ s) (MvPolynomial.map σ Q)=C (τ α)*X:=by
  rw[project_curve ι ξ y γ s σ τ hτ hξ hy,p.hq,Polynomial.map_mul,map_C,map_X]
 have hp:(curve ι ξ y (τ γ) (τ s) (MvPolynomial.map σ P)).eval 0≠0:=by
  rw[project_curve ι ξ y γ s σ τ hτ hξ hy,←map_zero τ,eval_map_apply,map_zero]
  exact(map_ne_zero_iff τ τ.injective).mpr p.unit
 have hα:=(map_ne_zero_iff τ τ.injective).mpr p.an
 have hr:=jet_root ι ξ y (τ γ) (τ s) (τ α) hf p.weight hq hp hα
 have he:=congrArg (eval (τ γ-γ)) p.hE
 rw[curve_part ι ξ y γ s (τ s),curve_eval,sub_add_cancel,eval_mul,eval_C,eval_X] at he
 rw[curve_eval,zero_add] at hr
 have eq:=sub_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans hr)).resolve_left p.en)
 rw[eq] at hp hq
 exact⟨hf,p.weight,by rw[mapped_width];exact p.hp,hp,hq,
  (curve_part ι ξ y γ (τ s) s H 2 1).trans p.he,
  (curve_part ι ξ y γ (τ s) s H 0 2).trans p.hE,p.en,hα⟩

theorem common[CharP K 2130706433]{R S:Form k}{t β:K}
  (q:Chart ι ξ y γ t e β R S H)
  (hr:(coef H (curve ι ξ y γ 0)).A≠0∨(coef H (curve ι ξ y γ 0)).B≠0)
  (hv:Varied (coef H (curve ι ξ y γ 0)))
  (x V W:K)
  (hV:(curve ι ξ y γ s Q).eval x*V=(curve ι ξ y γ s P).eval x)
  (hW:(curve ι ξ y γ s (Ray.chartJetFull P Q)).eval x =
   (curve ι ξ y γ s Q).eval x^3*W)
  (hV':(curve ι ξ y γ t S).eval x*V=(curve ι ξ y γ t R).eval x)
  (hW':(curve ι ξ y γ t (Ray.chartJetFull R S)).eval x =
   (curve ι ξ y γ t S).eval x^3*W)
  (hn:2*(curve ι ξ y γ s (part H 0 2)).eval x*W+
    ((curve ι ξ y γ s (part H 2 1)).eval x*V^2+
    (curve ι ξ y γ s (part H 1 1)).eval x*V+(curve ι ξ y γ s (part H 0 1)).eval x)≠0):
  curve ι ξ y γ s P*curve ι ξ y γ t S=curve ι ξ y γ t R*curve ι ξ y γ s Q:=by
 have hx:x≠0:=by
  intro hx;subst x
  apply p.unit
  rw[←hV,p.hq,eval_mul,eval_X,mul_zero,zero_mul]
 obtain⟨hN,hJ⟩:=p.values x V W hV hW
 obtain⟨hN',hJ'⟩:=q.values x V W hV' hW'
 have hs:p.branch.Y.eval x≠0:=by
  rw[p.spectral x V W hN hJ]
  exact mul_ne_zero (mul_ne_zero p.en (pow_ne_zero 2 hx)) hn
 have he:(coef H (curve ι ξ y γ 0)).E=(coef H (curve ι ξ y γ 0)).e*X:=by
  rw[coef_shift ι ξ y γ 0 s]
  change curve ι ξ y γ s (part H 0 2)=curve ι ξ y γ s (part H 2 1)*X
  rw[p.hE,p.he]
 have hh:=unique (small_curve ι ξ y γ 0 p.weight) he hr hv p.branch q.branch x hx hs
   (hN.trans hN'.symm) (hJ.trans hJ'.symm)
 change C e*C α⁻¹*curve ι ξ y γ s P=C e*C β⁻¹*curve ι ξ y γ t R at hh
 have cc:=congrArg (fun f:K[X]=>f*(C α*C β*X)) hh
 have hα:C α*C α⁻¹=1:=by rw[←map_mul,mul_inv_cancel₀ p.an,map_one]
 have hβ:C β*C β⁻¹=1:=by rw[←map_mul,mul_inv_cancel₀ q.an,map_one]
 rw[p.hq,q.hq]
 apply mul_left_cancel₀ (show C e≠0 from C_ne_zero.mpr p.en)
 linear_combination cc-(C e*curve ι ξ y γ s P*C β*X)*hα +
  (C e*curve ι ξ y γ t R*C α*X)*hβ

end Chart

end Vertical

end Aster71.Plane.QuadTaylor.Singular
end

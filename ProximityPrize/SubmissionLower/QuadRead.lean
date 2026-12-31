import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import ProximityPrize.SubmissionLower.QuadLift
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
section
open Polynomial
variable{K Φ:Type} [Field K][Field Φ]{ι:K →+* Φ}{z:Φ}
variable{f:Polynomial Φ}{G U V:Polynomial K}
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
theorem affine_zero(hz:z∉Set.range ι)(a b:K)
  (he:ι a+z*ι b=0):b=0∧a=0:=by
 by_cases hb:b=0
 · refine⟨hb,ι.injective ?_⟩
   simpa[hb] using he
 exfalso
 apply hz
 refine⟨-a/b,?_⟩
 rw[map_div₀,map_neg,div_eq_iff ((map_ne_zero_iff ι ι.injective).mpr hb)]
 rw[add_comm,add_eq_zero_iff_eq_neg] at he
 exact he.symm

theorem base_remainder(hz:z∉Set.range ι)(hG:G.Monic)
  (hd:G.map ι∣U.map ι+C z*V.map ι):
  G∣U∧G∣V:=by
 have hh:=(modByMonic_eq_zero_iff_dvd (hG.map ι)).mpr hd
 rw[add_modByMonic,C_mul',smul_modByMonic,
   ←map_modByMonic ι hG,←map_modByMonic ι hG] at hh
 have he (j:ℕ):
   (V %ₘ G).coeff j=0∧(U %ₘ G).coeff j=0:=by
  apply affine_zero hz
  simpa only[coeff_add,coeff_map,Polynomial.coeff_smul,smul_eq_mul,coeff_zero] using
   congrArg (fun p:Polynomial Φ=>p.coeff j) hh
 rw[←modByMonic_eq_zero_iff_dvd hG,←modByMonic_eq_zero_iff_dvd hG]
 exact⟨Polynomial.ext fun j=>by rw[(he j).2,coeff_zero],
  Polynomial.ext fun j=>by rw[(he j).1,coeff_zero]⟩

theorem descent_unit(hf:Irreducible f)(hm:f.Monic)(hj:∃j,f.coeff j∉Set.range ι)
  (hd:G.map ι∣f):IsUnit G:=by
 have h₀:G≠0:=by
  intro he
  rw[he,Polynomial.map_zero,zero_dvd_iff] at hd
  exact hf.ne_zero hd
 let g:=G*C G.leadingCoeff⁻¹
 have hgm:g.Monic:=monic_mul_leadingCoeff_inv h₀
 have hgu:IsUnit (C G.leadingCoeff⁻¹):=
  isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr h₀)))
 have hg:g.map ι∣f:=by
  rw[show g=G*C G.leadingCoeff⁻¹ from rfl,Polynomial.map_mul]
  have hd₀:G*C G.leadingCoeff⁻¹∣G:=by
   simpa only[mul_one] using mul_dvd_mul_left G (show C G.leadingCoeff⁻¹∣1 from hgu.dvd)
  rw[←Polynomial.map_mul]
  exact(Polynomial.map_dvd ι hd₀).trans hd
 have hu:IsUnit (g.map ι):=by
  rw[hf.isUnit_iff_not_associated_of_dvd hg]
  intro hh
  obtain⟨j,hj'⟩:=hj
  apply hj'
  rw[eq_of_monic_of_associated hm (hgm.map ι) hh,coeff_map]
  exact Set.mem_range_self _
 exact isUnit_of_mul_isUnit_left ((Polynomial.isUnit_map ι).mp hu)

theorem affine_divides(hz:z∉Set.range ι)(g₀:G≠0)
  (hd:G.map ι∣U.map ι+C z*V.map ι):
  G∣U∧G∣V:=by
 have hu:IsUnit (C G.leadingCoeff⁻¹):=
  isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr g₀)))
 have hp:G*C G.leadingCoeff⁻¹∣G:=by
  simpa only[mul_one] using mul_dvd_mul_left G (show C G.leadingCoeff⁻¹∣1 from hu.dvd)
 have hv:=base_remainder hz (monic_mul_leadingCoeff_inv g₀) ((Polynomial.map_dvd ι hp).trans hd)
 exact⟨(dvd_mul_right _ _).trans hv.1,(dvd_mul_right _ _).trans hv.2⟩

/-- In a quadratic extension, an affine monic factor determines the full equation. -/
theorem norm_product(hz:z∉Set.range ι)(hf:Irreducible f)(hm:f.Monic)
  (hj:∃j,f.coeff j∉Set.range ι)
  (hG:Irreducible G)(hd:f∣G.map ι)
  (he:f=U.map ι+C z*V.map ι){c d:K}
  (hquad:z^2=ι c*z+ι d):
  ∃e:K,e≠0 ∧
   U^2+C c*U*V-C d*V^2=G*C e:=by
 let D:=U^2+C c*U*V-C d*V^2
 let z':=ι c-z
 let F:=U.map ι+C z'*V.map ι
 have hz':z'∉Set.range ι:=by
  rintro ⟨a,ha⟩
  apply hz
  refine⟨c-a,?_⟩
  rw[map_sub,ha,show z'=ι c-z from rfl,sub_sub_cancel]
 have hprod:D.map ι=f*F:=by
  have hs:C z^2=C (ι c)*C z+C (ι d):=by
   rw[←map_pow,hquad,map_add,map_mul]
  simp only[D,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_pow,Polynomial.map_C,he,F,z',map_sub]
  linear_combination (V.map ι)^2*hs
 have hF:F≠0:=by
  intro h₀
  have hz₀ (j:ℕ):V.coeff j=0∧U.coeff j=0:=by
   apply affine_zero hz'
   simpa only[F,coeff_add,coeff_map,coeff_C_mul,coeff_zero] using
    congrArg (fun p:Polynomial Φ=>p.coeff j) h₀
  have hu:U=0:=Polynomial.ext fun j=>by rw[(hz₀ j).2,coeff_zero]
  have hv:V=0:=Polynomial.ext fun j=>by rw[(hz₀ j).1,coeff_zero]
  exact hf.ne_zero (by rw[he,hu,hv,Polynomial.map_zero,mul_zero,add_zero])
 have hdiv:G∣D:=by
  rcases hG.isCoprime_or_dvd D with ha|ha
  · have hb:=ha.map (mapRingHom ι)
    rw[coe_mapRingHom,hprod] at hb
    exact(hf.not_isUnit (hb.isUnit_of_dvd' hd (dvd_mul_right _ _))).elim
  · exact ha
 obtain⟨H,hH⟩:=hdiv
 obtain⟨L,hL⟩:=hd
 rw[hH,Polynomial.map_mul,hL,mul_assoc] at hprod
 have hRH:L*H.map ι=F:=mul_left_cancel₀ hf.ne_zero hprod
 have hH₀:H≠0:=by
  intro h₀
  rw[h₀,Polynomial.map_zero,mul_zero] at hRH
  exact hF hRH.symm
 have hhd:H.map ι∣U.map ι+C z'*V.map ι:=
  show H.map ι∣F by rw[←hRH];exact dvd_mul_left _ _
 obtain⟨hU,hV⟩:=affine_divides hz' hH₀ hhd
 have hdiv':H.map ι∣f:=by
  rw[he]
  exact dvd_add (Polynomial.map_dvd ι hU)
   (dvd_mul_of_dvd_right (Polynomial.map_dvd ι hV) _)
 have hunit:=descent_unit hf hm hj hdiv'
 have hconst:H=C (H.coeff 0):=
  eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hunit)
 refine⟨H.coeff 0, ?_,hH.trans (congrArg (G * ·) hconst)⟩
 intro he₀
 rw[he₀,map_zero] at hconst
 exact hH₀ hconst

end
section
open Polynomial Finset
variable{K E Φ:Type} [Field K][Field E][Field Φ]
variable{ι:K →+* Φ}{F:Subfield Φ}{δ:Derivation ℤ Φ Φ}
variable{f:Polynomial Φ}{G:Polynomial K}{z:Φ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
def QuietRow(F:Subfield Φ)(δ:Derivation ℤ Φ Φ)(A:Polynomial Φ):Prop:=
 ∀i,A.coeff i∈F∧δ (A.coeff i)=0

def Pencil(U V P:Polynomial Φ):Prop:=
 ∃c d e:Φ,P=C c*U^2+C d*U*V+C e*V^2

theorem finite_affine(hF:∀x∈F,x∈Set.range ι)
  (ha:∀i, ∃a b:Φ,a∈F∧b∈F∧δ a=0∧δ b=0 ∧
   f.coeff i=a+b*z):
  ∃U V:Polynomial K,QuietRow F δ (U.map ι)∧QuietRow F δ (V.map ι) ∧
   (U.map ι).natDegree≤f.natDegree∧(V.map ι).natDegree≤f.natDegree ∧
   f=U.map ι+C z*V.map ι:=by
 choose a b ha₀ hb₀ ha₁ hb₁ he using ha
 choose r hr using fun j=>hF _ (ha₀ j)
 choose s hs using fun j=>hF _ (hb₀ j)
 let line (t:ℕ→K):Polynomial K:= ∑i∈f.support,C (t i)*X^i
 have hcoeff (t:ℕ→K) (j:ℕ):
   ((line t).map ι).coeff j=if j∈f.support then ι (t j) else 0:=by
  classical
  rw[coeff_map]
  simp[line,finsetSum_coeff,coeff_C_mul,coeff_X_pow,ite_mul,eq_comm,apply_ite]
  split<;>tauto
 have bound (t:ℕ→K):((line t).map ι).natDegree≤f.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[hcoeff,if_neg (notMem_support_iff.mpr (coeff_eq_zero_of_natDegree_lt hj))]
 refine⟨line r,line s,fun i=> ?_,fun i=> ?_,bound r,bound s,?_⟩
 · rw[hcoeff,hr]
   split
   · exact⟨ha₀ i,ha₁ i⟩
   exact⟨F.zero_mem,map_zero δ⟩
 · rw[hcoeff,hs]
   split
   · exact⟨hb₀ i,hb₁ i⟩
   exact⟨F.zero_mem,map_zero δ⟩
 ext j
 rw[coeff_add,coeff_C_mul,hcoeff,hcoeff,hr,hs]
 split
 · rw[he,mul_comm]
 next hh=>rw[notMem_support_iff.mp hh,mul_zero,zero_add]


theorem plane_pencil(hF:∀x∈F,x∈Set.range ι)
  (ha:∀i, ∃a b:Φ,a∈F∧b∈F∧δ a=0∧δ b=0 ∧
   f.coeff i=a+b*z)
  (hz:z∉Set.range ι)(hf:Irreducible f)(hm:f.Monic)
  (hj:∃j,f.coeff j=z)
  (hG:Irreducible G)(hd:f∣G.map ι)
  (hquad:∃c d:K,z^2=ι c*z+ι d):
  ∃U V:Polynomial Φ,QuietRow F δ U∧QuietRow F δ V ∧
   U.natDegree≤f.natDegree∧V.natDegree≤f.natDegree∧Pencil U V (G.map ι):=by
 obtain⟨U,V,hU,hV,hdu,hdv,he⟩:=finite_affine hF ha
 obtain⟨j,rfl⟩:=hj
 obtain⟨c,d,hcd⟩:=hquad
 obtain⟨e,he₀,hprod⟩:=norm_product hz hf hm ⟨j,hz⟩ hG hd he hcd
 apply_fun Polynomial.map ι at hprod
 simp only[Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
  Polynomial.map_C] at hprod
 refine⟨_,_,hU,hV,hdu,hdv,(ι e)⁻¹,(ι e)⁻¹*ι c,-((ι e)⁻¹*ι d),?_⟩
 have h₀:C ((ι e)⁻¹)*C (ι e)=1:=by
  rw[←map_mul,inv_mul_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr he₀),map_one]
 rw[map_neg,map_mul,map_mul]
 linear_combination -(C ((ι e)⁻¹))*hprod-(G.map ι)*h₀

end
end Aster71.Plane.Quad
end
set_option maxHeartbeats 640000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open Polynomial
variable{Φ:Type} [Field Φ]
variable{U V P Q Y:Polynomial Φ}{F:Subfield Φ}
variable{δ:Derivation ℤ Φ Φ}{x:Φ}
theorem QuietRow.mul(hU:QuietRow F δ U)(hV:QuietRow F δ V):QuietRow F δ (U*V):=by
 intro i
 rw[coeff_mul]
 refine⟨F.sum_mem fun p _=>F.mul_mem (hU p.1).1 (hV p.2).1,?_⟩
 rw[map_sum]
 apply Finset.sum_eq_zero
 intro j _
 rw[δ.leibniz,(hV _).2,(hU _).2,smul_zero,smul_zero,zero_add]

theorem Pencil.coeffwise(hp:Pencil U V P)(hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (L:Φ→Φ)(hadd:∀a b,L (a+b)=L a+L b)
  (hmul:∀a b,b∈F→δ b=0→ L (a*b)=L a*b)
  (he:∀i,Q.coeff i=L (P.coeff i)):Pencil U V Q:=by
 obtain⟨a,b,c,rfl⟩:=hp
 refine⟨L a,L b,L c,?_⟩
 ext i
 rw[he]
 simp only[pow_two,mul_assoc,coeff_add,coeff_C_mul,hadd]
 rw[hmul a _ ((hU.mul hU) i).1 ((hU.mul hU) i).2,
  hmul b _ ((hU.mul hV) i).1 ((hU.mul hV) i).2,
  hmul c _ ((hV.mul hV) i).1 ((hV.mul hV) i).2]

theorem Pencil.differentiate(hp:Pencil U V P)(hU:QuietRow F δ U)
  (hV:QuietRow F δ V)(he:∀i,Q.coeff i=δ (P.coeff i)):Pencil U V Q:=by
 refine hp.coeffwise hU hV δ (map_add δ) ?_ he
 intro a b _ hb
 rw[δ.leibniz,hb,smul_zero,zero_add,smul_eq_mul,mul_comm]

theorem Pencil.scale(hp:Pencil U V P)(c:Φ):Pencil U V (C c*P):=by
 obtain⟨x,y,z,rfl⟩:=hp
 refine⟨c*x,c*y,c*z,?_⟩
 simp only[map_mul]
 ring

theorem Pencil.sub(hp:Pencil U V P)(hq:Pencil U V Q):Pencil U V (P-Q):=by
 obtain⟨a,b,c,rfl⟩:=hp
 obtain⟨d,e,f,rfl⟩:=hq
 refine⟨a-d,b-e,c-f,?_⟩
 simp only[map_sub]
 ring

theorem Pencil.separate(hU:QuietRow F δ U)(hV:QuietRow F δ V)(hx:x∉F)
  (hP:∀i,P.coeff i∈F)(hQ:∀i,Q.coeff i∈F)
  (hp:Pencil U V (P+C x*Q)):Pencil U V P∧Pencil U V Q:=by
 let S:=Submodule.span F ({1}:Set Φ)
 have hxs:x∉S:=by
  intro h
  obtain⟨a,h⟩:=Submodule.mem_span_singleton.mp h
  rw[Algebra.smul_def,mul_one] at h
  exact hx (h ▸ a.property)
 obtain⟨f,hf,hs⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hxs inferInstance
 have h0:f 1=0:=by
  apply(Submodule.mem_bot (R:=F)).mp
  rw[←hs]
  exact⟨1,Submodule.subset_span (Set.mem_singleton 1),rfl⟩
 let L:Φ→Φ:=fun a=>algebraMap F Φ (f a/f x)
 have ha (a b:Φ):L (a+b)=L a+L b:=by
  simp[L,add_div]
 have hm (a b:Φ) (hb:b∈F):L (a*b)=L a*b:=by
  let t:F:=⟨b,hb⟩
  rw[mul_comm,show b*a=t•a from rfl]
  change algebraMap F Φ (f (t•a)/f x)=_*algebraMap F Φ t
  rw[map_smul,smul_eq_mul,mul_div_assoc,map_mul,mul_comm]
 have h1:L 1=0:=by simp[L,h0]
 have h2:L x=1:=by simp[L,hf]
 have hq:Pencil U V Q:=by
  refine hp.coeffwise hU hV L ha (fun a b hb _=>hm a b hb) ?_
  intro i
  have h:=hm 1 _ (hP i)
  rw[one_mul,h1,zero_mul] at h
  rw[coeff_add,coeff_C_mul,ha,h,hm _ _ (hQ i),h2,one_mul,zero_add]
 exact⟨by simpa using hp.sub (hq.scale x),hq⟩

end Aster71.Plane.Quad
end

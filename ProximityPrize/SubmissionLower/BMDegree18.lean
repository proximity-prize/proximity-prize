import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.LinearAlgebra.Matrix.Nonsingular
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Plane.BM18
open Polynomial
theorem root_transcendental{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
  {f:Polynomial Φ}{i:ℕ}(hm:f.Monic)
  (hi:Transcendental K (f.coeff i)):
  Transcendental K (AdjoinRoot.root f):=by
 intro ha
 obtain⟨p,hp,hv⟩:=ha.isIntegral
 change Polynomial.aeval (AdjoinRoot.root f) p=0 at hv
 rw[AdjoinRoot.aeval_eq_of_algebra,AdjoinRoot.mk_eq_zero] at hv
 exact hi (Polynomial.isIntegral_coeff_of_dvd p f hp hm hv i).isAlgebraic
abbrev RootBase(E:Type) {Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  (f:Polynomial Φ)[Fact (Irreducible f)]:=
 IntermediateField.adjoin E ({AdjoinRoot.root f}:Set (AdjoinRoot f))
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial
open scoped Classical
private abbrev Poly4(E:Type)[Field E]:=MvPolynomial (Fin 4) E
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]{d m n:ℕ}
 {φ:Poly4 E →ₐ[E] Φ}{H:Poly4 E}{f:Polynomial Φ}
private theorem det_bound(M:Matrix (Fin m) (Fin m) (Poly4 E))
  (hd:∀i j,(M i j).totalDegree≤d):M.det.totalDegree≤ m*d:=by
 have aux (s:Finset (Fin m)) (σ:Equiv.Perm (Fin m)):
   (∏i∈s,M (σ i) i).totalDegree≤ s.card*d:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
   rw[prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*d)]
   exact(MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (hd _ _) ih)
 rw[Matrix.det_apply']
 apply MvPolynomial.totalDegree_finsetSum_le
 intro σ _
 have hsign:(((Equiv.Perm.sign σ:ℤ):Poly4 E)) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):E):=by simp
 rw[hsign]
 refine(MvPolynomial.totalDegree_mul ..).trans ?_
 rw[MvPolynomial.totalDegree_C,zero_add]
 simpa using aux univ σ
private theorem initial_count(hn:n≤m):
  ((univ:Finset (Fin m)).filter (fun j=>j.val<n)).card=n:=by
 let g:Fin n ↪ Fin m:=Fin.castLEEmb hn
 have h:((univ:Finset (Fin m)).filter (fun j=>j.val<n))=univ.map g:=by
  ext i
  simp only[mem_filter,mem_univ,true_and,mem_map]
  exact⟨fun hi=>⟨⟨i.val,hi⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩=>by rw[←hj];exact j.isLt⟩
 rw[h,card_map,card_fin]
private theorem determinant_power{M:Matrix (Fin m) (Fin m) (Poly4 E)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hn:n≤m)(L:Matrix (Fin m) (Fin m) Φ)
  (hL:L.IsLowerTriangular)(hdiag:∀i,L i i=1)
  (hz:∀i j:Fin m,j.val<n→((M.map φ)*L) i j=0):
  H^n∣M.det:=by
 obtain⟨t,ht,h⟩:=hf.finite_set
  (univ.image (fun x:Fin m×Fin m=>L x.1 x.2))
 have he:∀i j, ∃a,φ a=t*L i j:=fun i j=>h _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
 choose a ha using he
 let A:Matrix (Fin m) (Fin m) (Poly4 E):=Matrix.of a
 have hA:∀i j,φ (A i j)=t*L i j:=ha
 have hne:φ A.det≠0:=by
  change φ.toRingHom _≠_
  rw[RingHom.map_det,RingHom.mapMatrix_apply,Matrix.det_of_isLowerTriangular]
  · apply prod_ne_zero_iff.mpr
    intro i _
    change φ (A i i)≠_
    rw[hA,hdiag,mul_one]
    exact ht
  intro i j hij
  change φ (A i j)=0
  rw[hA,hL hij,mul_zero]
 have had:∀i j:Fin m,j.val<n→H∣(M*A) i j:=by
  intro i j hj
  apply(hp _).mp
  rw[Matrix.mul_apply,map_sum]
  calc
   _=((M.map φ)*L) i j*t:=by
    rw[Matrix.mul_apply,Finset.sum_mul]
    refine sum_congr rfl fun k _=> ?_
    rw[map_mul,hA,Matrix.map_apply]
    ring
   _=0:=by rw[hz _ _ hj,zero_mul]
 have hdv:H^n∣(M*A).det:=by
  rw[Matrix.det_apply']
  refine Finset.dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
  have ht':H^n= ∏j:Fin m,if j.val<n then H else 1:=by
   rw[←Finset.prod_filter,Finset.prod_const,initial_count hn]
  rw[ht']
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  split
  · exact had _ _ (by assumption)
  exact one_dvd _
 rw[Matrix.det_mul,mul_comm] at hdv
 have hprime:Prime H:=by
  refine⟨hH,fun h=>one_ne_zero (α:=Φ) ?_,?_⟩
  · rw[←map_one φ]
    exact(hp 1).mpr h.dvd
  intro x y hxy
  rw[←hp,map_mul,mul_eq_zero] at hxy
  rwa[←hp,←hp]
 exact hprime.pow_dvd_of_dvd_mul_left n (fun h=>hne ((hp _).mpr h)) hdv
private theorem rem_sum(p:Polynomial Φ)(hp:p.natDegree<m)
  (hg:f∣p)(hm:f.Monic)(j:ℕ):
  ∑i:Fin m,p.coeff i.val*((Polynomial.X^i.val:Polynomial Φ) %ₘ f).coeff j=0:=by
 let L:=modByMonicHom f
 have hl:L p=0:=(modByMonic_eq_zero_iff_dvd hm).mpr hg
 have hx:=congrArg (fun x:Polynomial Φ=>x.coeff j) hl
 change (L p).coeff j=(0:Polynomial Φ).coeff j at hx
 conv_lhs at hx=>rw[p.as_sum_range_C_mul_X_pow' hp]
 rw[map_sum,finsetSum_coeff,coeff_zero] at hx
 rw[Fin.sum_univ_eq_sum_range (fun i=>p.coeff i*((Polynomial.X^i:Polynomial Φ) %ₘ f).coeff j)]
 refine Eq.trans (Finset.sum_congr rfl fun i _=> ?_) hx
 rw[←smul_eq_C_mul,map_smul,smul_eq_C_mul,coeff_C_mul]
 rfl
theorem minor_degree{M:Matrix (Fin m) (Fin m) (MvPolynomial (Fin 4) E)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)(hH:H≠0)
  (hm:f.Monic)(hn:f.natDegree≤ m)
  (hd:∀i j,(M i j).totalDegree≤d)(hdet:M.det≠0)
  (hz:∀i, ∃p:Polynomial Φ,p.natDegree<m∧f∣p ∧
   ∀j:Fin m,p.coeff j.val=φ (M i j)):
  f.natDegree*H.totalDegree≤ m*d:=by
 let L:Matrix (Fin m) (Fin m) Φ:=Matrix.of fun i j=>
  if j.val<f.natDegree then ((Polynomial.X^i.val:Polynomial Φ) %ₘ f).coeff j.val
  else if i=j then 1 else 0
 have ht (i:Fin m) (hi:i.val<f.natDegree):
   (Polynomial.X^i.val:Polynomial Φ) %ₘ f=Polynomial.X^i.val:=by
  rw[modByMonic_eq_self_iff hm,degree_X_pow,degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hi
 have hL:L.IsLowerTriangular:=by
  intro i j hij
  change i<j at hij
  simp only[L,Matrix.of_apply]
  split
  · rename_i h
    rw[ht i (lt_trans hij h),coeff_X_pow,if_neg (by omega)]
  exact if_neg (ne_of_lt hij)
 have hdiag (i:Fin m):L i i=1:=by
  simp only[L,Matrix.of_apply]
  split
  · rename_i h
    rw[ht i h,coeff_X_pow,if_pos rfl]
  simp
 have hzero:∀i j:Fin m,j.val<f.natDegree→((M.map φ)*L) i j=0:=by
  intro i j hj
  obtain⟨p,hp',hg,hc⟩:=hz i
  rw[Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _=> ?_) (rem_sum p hp' hg hm j.val)
  rw[Matrix.map_apply,←hc]
  simp only[L,Matrix.of_apply,if_pos hj]
 have hpow:=determinant_power hp hf hH hn L hL hdiag hzero
 have dh (n:ℕ):(H^n).totalDegree=n*H.totalDegree:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hH) hH,
    ih,add_mul,one_mul]
 rw[←dh]
 exact(MvPolynomial.totalDegree_le_of_dvd_of_isDomain hpow hdet).trans (det_bound M hd)
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial
open scoped Classical
section
variable{R S:Type} [CommRing R][IsDomain R][CommRing S][IsDomain S]
 {e h:ℕ}{F G:Polynomial R}
def shifted(F G:Polynomial R)(e h:ℕ)(i:Fin (e+h)):Polynomial R:=
 Fin.addCases (motive:=fun _=>Polynomial R) (fun j=>Polynomial.X^j.val*F)
   (fun j=>Polynomial.X^j.val*G) i
@[simp] theorem shifted_left (F G:Polynomial R) (h:ℕ) (i:Fin e):
  shifted F G e h (Fin.castAdd h i)=Polynomial.X^i.val*F:=Fin.addCases_left i
@[simp] theorem shifted_right (F G:Polynomial R) (e:ℕ) (i:Fin h):
  shifted F G e h (Fin.natAdd e i)=Polynomial.X^i.val*G:=Fin.addCases_right i
theorem degree_shifted(hf:F.natDegree≤h)(hg:G.natDegree≤e)
  (i:Fin (e+h)):(shifted F G e h i).natDegree<e+h:=by
 induction i using Fin.addCases with
 | left i=>
  rw[shifted_left]
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_X_pow];omega
 | right i=>
  rw[shifted_right]
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_X_pow];omega
def syl(F G:Polynomial R)(e h:ℕ):Matrix (Fin (e+h)) (Fin (e+h)) R:=
 Matrix.of fun i j=>(shifted F G e h i).coeff j.val
private def assemble(g:Fin e→R):=
 ∑i:Fin e,C (g i)*Polynomial.X^i.val
private theorem assemble_coeff(g:Fin e→R)(j:Fin e):
  (assemble g).coeff j.val=g j:=by
 simp[assemble,finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff]
private theorem assemble_lt(g:Fin e→R)(he:0<e):(assemble g).natDegree<e:=by
 suffices (assemble g).natDegree≤e-1 from by omega
 refine natDegree_sum_le_of_forall_le _ _ fun i _=>natDegree_mul_le.trans ?_
 rw[natDegree_X_pow,natDegree_C];omega
theorem det_nonzero(hF:Prime F)(hG:¬F∣G)
  (hf:F.natDegree=h)(hg:G.natDegree≤e)(hh:0<h):
  (syl F G e h).det≠0:=by
 rw[←Matrix.nonsingular_iff_det_ne_zero,←Matrix.linearIndependent_row_iff,
  Fintype.linearIndependent_iff]
 intro g hrow
 let a:=fun i:Fin e=>g (Fin.castAdd h i)
 let b:=fun i:Fin h=>g (Fin.natAdd e i)
 have hz: ∑i:Fin (e+h),C (g i)*shifted F G e h i=0:=by
  ext j
  rw[finsetSum_coeff,coeff_zero]
  by_cases hj:j<e+h
  · have hz':=congrFun hrow (⟨j,hj⟩:Fin (e+h))
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hz'
    simp only[coeff_C_mul]
    exact hz'
  exact Finset.sum_eq_zero fun i _=>by
   rw[coeff_C_mul,coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (degree_shifted hf.le hg i) (le_of_not_gt hj)),mul_zero]
 have heq:assemble a*F+assemble b*G=0:=by
  rw[Fin.sum_univ_add] at hz
  simpa only[shifted_left,shifted_right,assemble,Finset.sum_mul,mul_assoc,a,b] using hz
 have hb:assemble b=0:=by
  by_contra h
  have hm:F∣assemble b*G:=by
   rw[eq_neg_of_add_eq_zero_right heq]
   exact dvd_neg.mpr (dvd_mul_left _ _)
  have:=natDegree_le_of_dvd ((hF.dvd_or_dvd hm).resolve_right hG) h
  exact(assemble_lt b hh).not_ge (hf ▸ this)
 rw[hb,zero_mul,add_zero] at heq
 have ha:=(mul_eq_zero.mp heq).resolve_right hF.ne_zero
 intro i
 induction i using Fin.addCases with
 | left i=>change a i=0;rw[←assemble_coeff a i,ha,coeff_zero]
 | right i=>change b i=0;rw[←assemble_coeff b i,hb,coeff_zero]
theorem det_map(σ:R →+* S)(F G:Polynomial R)(e h:ℕ):
  σ (syl F G e h).det=(syl (F.map σ) (G.map σ) e h).det:=by
 rw[RingHom.map_det]
 congr 1
 ext i j
 change σ ((shifted F G e h i).coeff j.val)=(shifted (F.map σ) (G.map σ) e h i).coeff j.val
 rw[←coeff_map]
 induction i using Fin.addCases<;>simp[Polynomial.map_mul]
theorem det_zero(hf:F.natDegree≤h)(hg:G.natDegree≤e)(hh:0<h)
  (x:R)(hz:F.eval x=0)(hw:G.eval x=0):(syl F G e h).det=0:=by
 by_contra hdet
 have hli:=Fintype.linearIndependent_iff.mp
  (Matrix.linearIndependent_cols_of_det_ne_zero hdet)
 have ha:(∑j:Fin (e+h),x^j.val•(syl F G e h).col j)=0:=by
  funext i
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  suffices ∑j:Fin (e+h),x^j.val*(shifted F G e h i).coeff j.val=0 from this
  have hx:(shifted F G e h i).eval x=0:=by
   induction i using Fin.addCases<;>simp[hz,hw]
  rw[(shifted F G e h i).as_sum_range_C_mul_X_pow' (degree_shifted hf hg i)] at hx
  rw[Fin.sum_univ_eq_sum_range (fun j=>x^j*(shifted F G e h i).coeff j)]
  simpa only[eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,mul_comm] using hx
 have:=hli _ ha ⟨0,by omega⟩
 exact one_ne_zero (by simpa using this:(1:R)=0)
theorem divides_by_root(hF:Prime F)(hh:0<F.natDegree)(σ:R →+* S)
  (hi:Function.Injective σ)(x:S)(hz:(F.map σ).eval x=0)
  (hw:(G.map σ).eval x=0):F∣G:=by
 by_contra hG
 apply det_nonzero hF hG rfl le_rfl hh
 apply hi
 rw[det_map,map_zero]
 exact det_zero natDegree_map_le natDegree_map_le hh x hz hw
end
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem elimination_bound(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤2*f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤4*d:=by
 have hd:∀i j,(syl F G e e i j).totalDegree≤d:=by
  intro i j
  change ((shifted F G e e i).coeff j.val).totalDegree≤d
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,coeff_X_pow_mul']
   split
   · exact hfd _
   simp
  | right i=>
   rw[shifted_right,coeff_X_pow_mul']
   split
   · exact hgd _
   simp
 have hdet:(syl F G e e).det≠0:=by
  intro hz'
  apply det_nonzero hprime hnd hfe (natDegree_map_le.trans hG) (hn.trans_le hl)
  rw[←det_map,hz',map_zero]
 have hm':=minor_degree hp hf hH hm (le_trans hl (Nat.le_add_right e e)) hd hdet
 have hv:f.natDegree*H.totalDegree≤(e+e)*d:=by
  apply hm'
  intro i
  refine⟨(shifted F G e e i).map φ.toRingHom,
   lt_of_le_of_lt natDegree_map_le (degree_shifted hF hG i),?_,fun j=>coeff_map ..⟩
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hz _
  | right i=>
   rw[shifted_right,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hw _
 apply Nat.le_of_mul_le_mul_left _ hn
 rw[←mul_assoc]
 exact hv.trans (Nat.mul_le_mul_right _ (by omega))
end
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial
open scoped Classical
section
variable{R K L:Type} [CommRing R][Field K][Field L][Algebra K L]
 {π:R →+* K}
theorem fractions_of_division(π:R →+* K)(σ:R →+* L)
  (hπ:∀a,algebraMap K L (π a)=σ a)
  (hs:∀x:K, ∃a b,algebraMap K L x=σ a/σ b):Fractions π:=by
 intro x
 obtain⟨a,b,h⟩:=hs x
 by_cases hb:σ b=0
 · rw[hb,div_zero] at h
   have hz:x=0:=(map_eq_zero_iff _ (algebraMap K L).injective).mp h
   exact⟨0,1,by simp,by simp[hz]⟩
 exact⟨a,b,fun hb'=>hb (by rw[←hπ,hb',map_zero]),(algebraMap K L).injective
  (by rw[hπ,map_mul,hπ,←(eq_div_iff hb).mp h])⟩
theorem clear_finite(h:Fractions π)(s:Finset K):
  ∃c:K,c≠0∧ ∀a∈s,∃p,π p=c*a:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,by simp⟩
 | @insert a s ha ih=>
  obtain⟨c,hc,hs⟩:=ih
  obtain⟨p,q,hq,hp⟩:=h a
  obtain⟨e,b,hb,he⟩:=h c
  refine⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact⟨e*p,by rw[map_mul,he,hp];ring⟩
  obtain⟨r,hr⟩:=hs x hx
  exact⟨b*r*q,by rw[map_mul,map_mul,hr];ring⟩
theorem clear_polynomial(h:Fractions π)(A:Polynomial K):
  ∃(p:Polynomial R) (c:K),c≠0∧p.natDegree≤A.natDegree ∧
   p.map π=C c*A:=by
 obtain⟨c,hc,ha⟩:=clear_finite h (A.support.image A.coeff)
 choose! q hq using ha
 let p:= ∑i∈A.support,monomial i (q (A.coeff i))
 refine⟨p,c,hc,?_,?_⟩
 · exact natDegree_sum_le_of_forall_le _ _ fun i hi=>
    (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
 ext i
 rw[coeff_map,coeff_C_mul]
 unfold p
 rw[finsetSum_coeff]
 by_cases hi:i∈A.support
 · rw[sum_eq_single_of_mem i hi]
   · rw[coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
   · exact fun j _ hj=>by rw[coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
 · rw[sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
   intro j hj
   rw[coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he:j=i=>hi (he ▸ hj))]
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
abbrev Three(E:Type) [Field E]:=MvPolynomial (Fin 3) E
abbrev Four(E:Type) [Field E]:=MvPolynomial (Fin 4) E
def atFirst(φ:Four E →ₐ[E] Φ):Three E →+* Φ:=
 (φ.comp (Projection.lower E)).toRingHom
theorem atFirst_eq(φ:Four E →ₐ[E] Φ):
  atFirst φ=(MvPolynomial.aeval (first φ)).toRingHom:=by
 have he:MvPolynomial.aeval (first φ)=φ.comp (Projection.lower E):=by
  ext i
  simp[first,axis,Projection.lower]
 rw[he];rfl
theorem atFirst_inj(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0):
  Function.Injective (atFirst φ):=by
 rw[atFirst_eq]
 exact independent hp hn
abbrev Front(φ:Four E →ₐ[E] Φ):=
 IntermediateField.adjoin E (Set.range (first φ))
def toFront(φ:Four E →ₐ[E] Φ):Three E →+* Front φ:=
 (MvPolynomial.aeval (R:=E) (fun i=>(⟨first φ i,
  IntermediateField.subset_adjoin E _ ⟨i,rfl⟩⟩:Front φ))).toRingHom
theorem toFront_eq(φ:Four E →ₐ[E] Φ):
  (algebraMap (Front φ) Φ).comp (toFront φ)=atFirst φ:=by
 rw[atFirst_eq]
 ext x<;>simp[toFront]<;>rfl
theorem front_fractions(φ:Four E →ₐ[E] Φ):Fractions (toFront φ):=by
 apply fractions_of_division _ (atFirst φ) (fun a=>DFunLike.congr_fun (toFront_eq φ) a)
 intro x
 rw[atFirst_eq]
 exact(IntermediateField.mem_adjoin_range_iff E (first φ) x.val).mp x.property
def lastPoly(E:Type)[Field E]:Four E ≃ₐ[E] Polynomial (Three E):=
 (MvPolynomial.renameEquiv E (finRotate 4)).trans (MvPolynomial.finSuccEquiv E 3)
theorem lastDegree(H:Four E):(lastPoly E H).natDegree=H.degreeOf 3:=by
 change (MvPolynomial.finSuccEquiv E 3 (MvPolynomial.rename (finRotate 4) H)).natDegree=_
 rw[MvPolynomial.natDegree_finSuccEquiv]
 exact MvPolynomial.degreeOf_rename_of_injective (finRotate 4).injective 3
theorem firstPolyX(E:Type)[Field E](i:Fin 3):
  lastPoly E (MvPolynomial.X i.castSucc)=Polynomial.C (MvPolynomial.X i):=by
 change MvPolynomial.finSuccEquiv E 3
  (MvPolynomial.rename (finRotate 4) (MvPolynomial.X i.castSucc))=_
 rw[MvPolynomial.rename_X,show finRotate 4 i.castSucc=i.succ from by fin_cases i<;>rfl,
  MvPolynomial.finSuccEquiv_X_succ]
theorem lastPolyX(E:Type)[Field E]:
  lastPoly E (MvPolynomial.X 3)=Polynomial.X:=by
 change MvPolynomial.finSuccEquiv E 3
  (MvPolynomial.rename (finRotate 4) (MvPolynomial.X 3))=_
 rw[MvPolynomial.rename_X,show finRotate 4 3=0 from rfl,MvPolynomial.finSuccEquiv_X_zero]
theorem last_eval(φ:Four E →ₐ[E] Φ)(H:Four E):
  Polynomial.aeval (axis φ 3) ((lastPoly E H).map (toFront φ))=φ H:=by
 rw[aeval_def,←eval_map,Polynomial.map_map,toFront_eq]
 induction H using MvPolynomial.induction_on with
 | C c=>
  have hc:lastPoly E (MvPolynomial.C c)=Polynomial.C (MvPolynomial.C c):=
   (lastPoly E).commutes c
  rw[hc,Polynomial.map_C,eval_C]
  simp[atFirst,Projection.lower]
 | add p q hp hq=>rw[map_add,Polynomial.map_add,eval_add,hp,hq,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.map_mul,eval_mul,hp,map_mul]
  apply congrArg (fun y=>φ p*y)
  by_cases hi:i=3
  · subst i;rw[lastPolyX,Polynomial.map_X,eval_X]<;>rfl
  let j:Fin 3:=⟨i.val,by omega⟩
  rw[show i=j.castSucc from Fin.ext rfl,firstPolyX,Polynomial.map_C,eval_C]
  simp[atFirst,Projection.lower]
theorem front_top(hf:Fractions φ.toRingHom):
  IntermediateField.adjoin (Front φ) ({axis φ 3}:Set Φ)= ⊤ := by
 let L:=IntermediateField.adjoin (Front φ) ({axis φ 3}:Set Φ)
 have hv (P:Four E):φ P∈L:=by
  rw[←last_eval]
  exact IntermediateField.algebra_adjoin_le_adjoin _ _
   (Polynomial.aeval_mem_adjoin_singleton _ _)
 apply top_unique
 intro x _
 obtain⟨P,Q,hq,he⟩:=hf x
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
theorem front_finite(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤2:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact atFirst_inj hp hn
 let P:=(lastPoly E H).map (toFront φ)
 have hd:P.natDegree=2:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,lastDegree,hg]
 have hP:P≠0:=by intro h;rw[h,natDegree_zero] at hd;contradiction
 have he:Polynomial.aeval (axis φ 3) P=0:=(last_eval φ H).trans ((hp H).mpr (dvd_refl H))
 have hi':IsIntegral (Front φ) (axis φ 3):=IsAlgebraic.isIntegral ⟨P,hP,he⟩
 have hm:=IntermediateField.adjoin.finrank hi'
 have hp':0<Module.finrank (Front φ) Φ:=by
  rw[←IntermediateField.finrank_top',←front_top hf]
  letI:=IntermediateField.adjoin.finiteDimensional hi'
  exact Module.finrank_pos
 refine⟨Module.finite_of_finrank_pos hp',?_⟩
 rw[front_top hf,IntermediateField.finrank_top'] at hm
 rw[hm,←hd]
 exact natDegree_le_of_dvd (minpoly.dvd _ _ he) hP
variable[Fact (Irreducible f)]
def embed3(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  Three E →+* AdjoinRoot f:=(algebraMap Φ (AdjoinRoot f)).comp (atFirst φ)
theorem embed3_injective(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (f:Polynomial Φ)[Fact (Irreducible f)]:Function.Injective (embed3 φ f):=
 (algebraMap Φ (AdjoinRoot f)).injective.comp (atFirst_inj hp hn)
theorem first_relation(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤2*f.natDegree ∧
   (P.map (embed3 φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=front_finite hp hf hn hg
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤2*f.natDegree:=by
  apply(minpoly.natDegree_le t).trans
  rw[←Module.finrank_mul_finrank (Front φ) Φ (AdjoinRoot f),
   (AdjoinRoot.powerBasis hm.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact Nat.mul_le_mul_right _ hr
 obtain⟨P,c,hc,hd,he⟩:=clear_polynomial (front_fractions φ) A
 refine⟨P,?_,hd.trans ha,?_⟩
 · intro h
   rw[h,Polynomial.map_zero] at he
   exact mul_ne_zero (C_ne_zero.mpr hc) hA he.symm
 have he':embed3 φ f=(algebraMap (Front φ) (AdjoinRoot f)).comp (toFront φ):=by
  rw[IsScalarTower.algebraMap_eq (Front φ) Φ (AdjoinRoot f),
   RingHom.comp_assoc,toFront_eq]
  rfl
 rw[he',←Polynomial.map_map,he,eval_map,←aeval_def,map_mul]
 exact mul_eq_zero_of_right _ (minpoly.aeval (Front φ) t)
theorem prime_vanishing{R S:Type} [CommRing R][IsDomain R]
  [WfDvdMonoid R][DecompositionMonoid R][CommRing S][IsDomain S]
  (σ:R →+* S)(x:R)(hx:x≠0)(hy:σ x=0):
  ∃y,Prime y∧y∣x∧σ y=0:=by
 induction x using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact absurd rfl hx
 | unit u hu=>exact absurd hy (hu.map σ).ne_zero
 | mul a i ha hi ih=>
  rw[map_mul,mul_eq_zero] at hy
  rcases hy with hy|hy
  · exact⟨i,hi.prime,dvd_mul_right _ _,hy⟩
  obtain⟨y,hp,hd,hz⟩:=ih ha hy
  exact⟨y,hp,dvd_mul_of_dvd_right hd _,hz⟩
def rootEval(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]:
  Polynomial (Three E) →+* AdjoinRoot f:=
 Polynomial.eval₂RingHom (embed3 φ f) (AdjoinRoot.root f)
theorem rootEval_apply(φ:Four E →ₐ[E] Φ)(f:Polynomial Φ)[Fact (Irreducible f)]
  (P:Polynomial (Three E)):
  rootEval φ f P=(P.map (embed3 φ f)).eval (AdjoinRoot.root f):=
 (eval_map ..).symm
theorem rootEval_iff(P:Polynomial (Three E)):
  rootEval φ f P=0↔f∣P.map (atFirst φ):=by
 rw[rootEval_apply,embed3,←Polynomial.map_map,eval_map,←aeval_def,AdjoinRoot.aeval_eq,
  AdjoinRoot.mk_eq_zero]
structure Fundamental(φ:Four E →ₐ[E] Φ) (f:Polynomial Φ) [Fact (Irreducible f)]
  (P:Polynomial (Three E)):Prop where
 prime:Prime P
 lower:f.natDegree≤P.natDegree
 upper:P.natDegree≤2*f.natDegree
 vanishes:∀Q,rootEval φ f Q=0↔P∣Q
theorem fundamental(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=2)
  (hm:f.Monic):∃P,Fundamental φ f P:=by
 obtain⟨Q,hQ,hd,hz⟩:=first_relation hp hf hn hg hm
 obtain⟨P,hP,hdv,hz'⟩:=prime_vanishing (rootEval φ f) Q hQ
  ((rootEval_apply _ _ _).trans hz)
 have hne:P.map (atFirst φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (atFirst_inj hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((rootEval_iff _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 refine⟨P,hP,hl,(natDegree_le_of_dvd hdv hQ).trans hd,fun R=>⟨?_,?_⟩⟩
 · intro hR
   apply divides_by_root hP (hnf.trans_le hl) _ (embed3_injective hp hn f) (AdjoinRoot.root f)
   · rwa[←rootEval_apply]
   rwa[←rootEval_apply]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Finset MvPolynomial
open scoped Classical
section
variable{E K:Type} [Field E][Field K][Algebra E K]
 {σ:Type}{t:K}{P:Polynomial (MvPolynomial σ E)}{ν:σ →₀ ℕ}
def carry(t:K):Polynomial (MvPolynomial σ E) →+* MvPolynomial σ K:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap E K)) (C t)
@[simp] theorem carry_C (t:K) (P:MvPolynomial σ E):
  carry t (Polynomial.C P)=MvPolynomial.map (algebraMap E K) P:=Polynomial.eval₂_C ..
@[simp] theorem carry_X (t:K):
  carry t (Polynomial.X:Polynomial (MvPolynomial σ E))=C t:=Polynomial.eval₂_X ..
private def collected(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ):Polynomial E:=
 ∑i∈P.support,Polynomial.C ((P.coeff i).coeff ν)*Polynomial.X^i
private theorem collected_coeff(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ)(i:ℕ):
  (collected P ν).coeff i=(P.coeff i).coeff ν:=by
 simp only[collected,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
 by_cases hi:i∈P.support
 · simp[hi]
 simp[hi,Polynomial.notMem_support_iff.mp hi]
private theorem carry_coeff(P:Polynomial (MvPolynomial σ E))(ν:σ →₀ ℕ)(t:K):
  (carry t P).coeff ν=Polynomial.aeval t (collected P ν):=by
 conv_lhs=>rw[P.as_sum_support_C_mul_X_pow]
 simp only[collected,map_sum,map_mul,map_pow,carry_C,carry_X,coeff_sum,
  coeff_C_mul,coeff_map,Polynomial.aeval_C,Polynomial.aeval_X]
 refine sum_congr rfl fun i _=> ?_
 rw[←C_pow,mul_comm,coeff_C_mul,coeff_map,mul_comm]
theorem carry_support(ht:Transcendental E t)(i:ℕ):
  (P.coeff i).support⊆(carry t P).support:=by
 intro ν hν
 rw[mem_support_iff,carry_coeff]
 intro h
 have he:=(transcendental_iff_injective.mp ht)
  (h.trans (map_zero (Polynomial.aeval t)).symm)
 exact(mem_support_iff.mp hν) (by rw[←collected_coeff P ν i,he,Polynomial.coeff_zero])
theorem carry_ne_zero(ht:Transcendental E t)(hP:P≠0):carry t P ≠0:=by
 intro h
 apply hP
 ext i ν
 rw[Polynomial.coeff_zero]
 change (P.coeff i).coeff ν=0
 by_contra hn
 have hv:=carry_support ht i (mem_support_iff.mpr hn)
 rw[h] at hv
 simpa using hv
theorem carry_total(ht:Transcendental E t)(i:ℕ):
  (P.coeff i).totalDegree≤(carry t P).totalDegree:=
 Finset.sup_mono (carry_support ht i)
theorem carry_degree(ht:Transcendental E t)(i:ℕ)(j:σ):
  (P.coeff i).degreeOf j≤(carry t P).degreeOf j:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup]
 exact Finset.sup_mono (carry_support ht i)
theorem carry_scalar(t:K)(p:Polynomial E):
  carry t (p.map (C:E →+* MvPolynomial σ E))=C (Polynomial.aeval t p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw[Polynomial.map_add,map_add,hp,hq,map_add,map_add]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow,carry_C,carry_X,map_C,
   map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,map_mul,C_pow]
theorem lift_carry(h:Fractions (Polynomial.aeval (R:=E) t).toRingHom) (Q:MvPolynomial σ K):
  ∃(P:Polynomial (MvPolynomial σ E)) (c:K),c≠0∧carry t P=C c*Q:=by
 obtain⟨c,hc,ha⟩:=clear_finite h (Q.support.image (fun ν=>Q.coeff ν))
 choose! u hu using ha
 let P:= ∑ν∈Q.support,(u (Q.coeff ν)).map C*Polynomial.C (monomial ν (1:E))
 refine⟨P,c,hc,?_⟩
 conv_rhs=>rw[as_sum Q]
 rw[Finset.mul_sum]
 unfold P
 rw[map_sum]
 refine sum_congr rfl fun ν hν=> ?_
 rw[map_mul,carry_scalar,carry_C,map_monomial,map_one,
  show Polynomial.aeval t (u (Q.coeff ν))=c*Q.coeff ν from
   hu _ (mem_image_of_mem (fun i=>Q.coeff i) hν)]
 rw[map_mul,mul_assoc,C_mul_monomial,mul_one]
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}
def rootValue(E:Type)[Field E]{Φ:Type} [Field Φ][Algebra E Φ](f:Polynomial Φ)
  [Fact (Irreducible f)]:RootBase E f:=
 ⟨AdjoinRoot.root f,IntermediateField.subset_adjoin E _ (Set.mem_singleton _)⟩
theorem rootValue_transcendental(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  Transcendental E (rootValue E f):=by
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective
   (root_transcendental hm hi)
 rintro ⟨p,hp,he⟩
 refine ht ⟨p,hp,?_⟩
 change Polynomial.aeval ((RootBase E f).val (rootValue E f)) p=0
 rw[Polynomial.aeval_algHom_apply,he,map_zero]
theorem rootValue_map(E:Type)[Field E]{Φ:Type} [Field Φ][Algebra E Φ](f:Polynomial Φ)
  [Fact (Irreducible f)]:
  Fractions (Polynomial.aeval (R:=E) (rootValue E f)).toRingHom:=by
 apply fractions_of_division _ (Polynomial.aeval (R:=E) (AdjoinRoot.root f)).toRingHom
 · intro a
   change (RootBase E f).val (Polynomial.aeval (rootValue E f) a)=_
   rw[←Polynomial.aeval_algHom_apply]
   rfl
 intro x
 exact(IntermediateField.mem_adjoin_simple_iff E x.val).mp x.property
variable{τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
theorem carry_eval(hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (P:Polynomial (Three E)):τ (carry (rootValue E f) P)=rootEval φ f P:=by
 have hA:τ.toRingHom.comp (MvPolynomial.map (algebraMap E (RootBase E f))) =
   embed3 φ f:=by
  ext i
  · simp only[RingHom.comp_apply,map_C,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,aeval_C]
    rw[show τ (C _)=_ from τ.commutes _,←IsScalarTower.algebraMap_apply]
    rw[embed3,atFirst_eq,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,aeval_C,←IsScalarTower.algebraMap_apply]
  · rw[RingHom.comp_apply,map_X]
    exact(hτ i).trans (by simp[embed3,atFirst_eq])
 have hC (p:Three E):τ (carry (rootValue E f) (Polynomial.C p)) =
   rootEval φ f (Polynomial.C p):=by
  rw[carry_C,rootEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
  exact DFunLike.congr_fun hA p
 have hX:τ (carry (rootValue E f) (Polynomial.X:Polynomial (Three E))) =
   rootEval φ f Polynomial.X:=by
  rw[carry_X,rootEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  exact τ.commutes _
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | monomial n x=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,hC,hX,map_mul,map_pow]
theorem carry_principal(hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (ht:Transcendental E (rootValue E f)){P:Polynomial (Three E)}
  (hP:Fundamental φ f P):
  carry (rootValue E f) P≠0 ∧
   ∀Q,τ Q=0↔carry (rootValue E f) P∣Q:=by
 refine⟨carry_ne_zero ht hP.prime.ne_zero,fun Q=>⟨?_,?_⟩⟩
 · intro hz
   obtain⟨R,c,hc,hR⟩:=lift_carry (rootValue_map E f) Q
   have hdv:P∣R:=by
    rw[←hP.vanishes,←carry_eval hτ,hR,map_mul,hz,mul_zero]
   have hv:=map_dvd (carry (rootValue E f)) hdv
   rw[hR] at hv
   exact(isUnit_iff_ne_zero.mpr hc).map C |>.dvd_mul_left.mp hv
 rintro ⟨R,rfl⟩
 rw[map_mul,carry_eval hτ,(hP.vanishes _).mpr (dvd_refl _),zero_mul]
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Finset MvPolynomial
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
theorem first_mem_base(φ:Four E →ₐ[E] Φ)(Q:Three E)
  (hq:Q.degreeOf 2=0):atFirst φ Q∈base φ 2:=by
 rw[atFirst_eq,as_sum Q,map_sum]
 refine(base φ 2).sum_mem fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(base φ 2).mul_mem ?_ ((base φ 2).prod_mem fun j hj=> ?_)
 · simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C] using
    (base φ 2).algebraMap_mem (Q.coeff ν)
 have hne:j≠2:=by
  intro h
  subst j
  exact(mem_vars_iff_degreeOf_ne_zero.mp
   ((mem_vars_iff_mem_support 2).mpr ⟨ν,hν,hj⟩)) hq
 rw[map_pow,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
 exact pow_mem (base_axis (ι:=2) (j:=j.castSucc) φ (by
  change j.castSucc≠2∧j.castSucc≠3;fin_cases j<;>first | decide | contradiction)) _
theorem vanishes_without_X(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hz:rootEval φ f P=0)(hx:∀i,(P.coeff i).degreeOf 2=0):P=0:=by
 have hm:P.map (atFirst φ)∈Polynomial.lifts (algebraMap (base φ 2) Φ):=by
  rw[Polynomial.lifts_iff_coeff_lifts]
  intro i
  rw[Polynomial.coeff_map]
  exact⟨⟨_,first_mem_base φ _ (hx i)⟩,rfl⟩
 obtain⟨Q,hQ⟩:=(Polynomial.mem_lifts _).mp hm
 have hv:Polynomial.aeval (AdjoinRoot.root f) Q=0:=by
  rw[AdjoinRoot.aeval_eq_of_algebra,hQ,AdjoinRoot.mk_eq_zero]
  exact(rootEval_iff _).mp hz
 have hg:Q=0:=transcendental_iff_injective.mp ht
  (hv.trans (map_zero (Polynomial.aeval (AdjoinRoot.root f))).symm)
 apply Polynomial.map_injective _ (atFirst_inj hp hn)
 rw[←hQ,hg,Polynomial.map_zero,Polynomial.map_zero]
theorem principal_exists(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=2)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (RootBase E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP⟩:=fundamental hp hf hn hg hm
 have ht:=rootValue_transcendental hm hi
 refine⟨carry (rootValue E f) P,carry_principal hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn (root_transcendental hm hi) ((hP.vanishes _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((carry_degree (P:=P) ht j 2).trans (by omega))
theorem first_bounds(hm:f.Monic)(hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  {F:Three (RootBase E f)}(hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)
  (hP:Fundamental φ f P)(j:ℕ):
  (P.coeff j).totalDegree≤F.totalDegree∧(P.coeff j).degreeOf 2≤F.degreeOf 2:=by
 have ht:=rootValue_transcendental hm hi
 obtain⟨hc,hv⟩:=carry_principal hτ ht hP
 have hd:=(hv F).mp ((hF.2 F).mpr (dvd_refl _))
 refine⟨(carry_total ht j).trans (totalDegree_le_of_dvd_of_isDomain hd hF.1),
  (carry_degree ht j _).trans ?_⟩
 obtain⟨Q,hQ⟩:=hd
 have hq:Q≠0:=fun h=>hF.1 (by rw[hQ,h,mul_zero])
 rw[hQ,degreeOf_mul_eq hc hq]
 exact Nat.le_add_right _ _
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
def liftDer{R:Type} [CommRing R](d:Derivation ℤ R R):
  Derivation ℤ (Polynomial R) (Polynomial R):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem liftDer_coeff{R:Type} [CommRing R](d:Derivation ℤ R R)(P:Polynomial R)(i:ℕ):
  (liftDer d P).coeff i=d (P.coeff i):=rfl
theorem liftDer_le{R:Type} [CommRing R](d:Derivation ℤ R R)(P:Polynomial R):
  (liftDer d P).natDegree≤P.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[liftDer_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero]
def along(d₀:Derivation ℤ E E):Derivation ℤ (Four E) (Four E):=
 dr d₀ 1 (after 3)
theorem along_total(d₀:Derivation ℤ E E)(Q:Four E):
  (along d₀ Q).totalDegree≤Q.totalDegree:=by
 apply total_of_cap
 exact dr_cap d₀ 1 (after 3) (c:=0) (w:=fun _=>1) (n:=Q.totalDegree)
  (WeightCap.of_total (by simp)) (after_one 3) (WeightCap.of_total le_rfl)
def expand3(P:Polynomial (Three E)):Polynomial (Four E):=
 P.map (Projection.lower E).toRingHom
def moving(d₀:Derivation ℤ E E)(P:Polynomial (Three E)):Polynomial (Four E):=
 liftDer (along d₀) (expand3 P)
def partialX(P:Polynomial (Three E)):Polynomial (Three E):=
 liftDer ((pderiv (R:=E) (σ:=Fin 3) 2).restrictScalars ℤ) P
theorem partialX_coeff(P:Polynomial (Three E))(i:ℕ):
  (partialX P).coeff i=pderiv 2 (P.coeff i):=rfl
theorem degree_partialX(Q:Three E)(hq:Q.degreeOf 2≤1):
  (pderiv 2 Q).degreeOf 2=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro ν hν
 have h:ν+Finsupp.single 2 1∈Q.support:=by
  rw[mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have:=(le_degreeOf_of_mem_support 2 h).trans hq
 simpa using this
theorem no_dependency(Q:Three E)(hq:Q.degreeOf 2≤1)(hzero:pderiv 2 Q=0):
  Q.degreeOf 2=0:=by
 apply Nat.eq_zero_of_le_zero
 rw[degreeOf_le_iff]
 intro ν hν
 by_contra! h
 have hv:ν 2=1:=le_antisymm ((le_degreeOf_of_mem_support 2 hν).trans hq) h
 let μ:=ν-Finsupp.single 2 1
 have hm:μ 2=0:=by simp[μ,hv]
 have ha:=coeff_pderiv (i:=2) Q μ
 rw[show μ+Finsupp.single 2 1=ν from Finsupp.sub_add_single_one_cancel h.ne',
  hm,Nat.cast_zero,zero_add,mul_one,hzero] at ha
 exact(mem_support_iff.mp hν) ha.symm
theorem partialX_nonzero(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:Fundamental φ f P)(hx:∀i,(P.coeff i).degreeOf 2≤1):
  rootEval φ f (partialX P)≠0:=by
 intro hz
 have hz':=vanishes_without_X hp hn ht hz (fun j=>degree_partialX _ (hx j))
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn ht ((hP.vanishes _).mpr (dvd_refl P))
 intro i
 exact no_dependency _ (hx i) (by rw[←partialX_coeff,hz',Polynomial.coeff_zero])
theorem along_flow(h:Flow φ d₀ D₀)(Q:Three E):
  φ (along d₀ (Projection.lower E Q))=D₀ (atFirst φ Q):=by
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[atFirst_eq,along]
  simp only[Projection.lower,rename_C,dr_C,one_mul,AlgHom.toRingHom_eq_coe,
   AlgHom.coe_toRingHom,aeval_C,h.start]
  exact φ.commutes _
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq,map_add,map_add]
 | mul_X P j hp=>
  have he:φ (along d₀ (Projection.lower E (MvPolynomial.X j))) =
    D₀ (atFirst φ (MvPolynomial.X j)):=by
   rw[atFirst_eq,along]
   simp only[Projection.lower,rename_X,dr_X,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,aeval_X,first]
   have hj:j.castSucc<(3:Fin 4):=by fin_cases j<;>decide
   rw[h.next _ hj,after,dif_pos hj];rfl
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
   he,hp,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  rfl
theorem expand3_map(φ:Four E →ₐ[E] Φ)(P:Polynomial (Three E)):
  (expand3 P).map φ.toRingHom=P.map (atFirst φ):=by
 rw[expand3,Polynomial.map_map]
 rfl
theorem moving_map(h:Flow φ d₀ D₀)(P:Polynomial (Three E)):
  (moving d₀ P).map φ.toRingHom=coeffDer D₀ (P.map (atFirst φ)):=by
 ext j
 rw[Polynomial.coeff_map,coeffDer_coeff,moving,liftDer_coeff,expand3,
  Polynomial.coeff_map,Polynomial.coeff_map]
 exact along_flow h _
theorem divides_moving(hn:φ (pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hs:coeffDer δ f=0)(hP:Fundamental φ f P):
  f∣(moving d₀ P).map φ.toRingHom:=by
 obtain⟨D₀,h,hkill⟩:=has_flow hd hn
 have hs':coeffDer D₀ f=0:=by
  ext j
  rw[coeffDer_coeff,Polynomial.coeff_zero]
  apply hkill
  rw[←coeffDer_coeff,hs,Polynomial.coeff_zero]
 have hz:=(rootEval_iff _).mp ((hP.vanishes P).mpr (dvd_refl _))
 obtain⟨Q,hQ⟩:=hz
 rw[moving_map h,hQ,Derivation.leibniz,hs',smul_zero,add_zero,smul_eq_mul]
 exact dvd_mul_right _ _
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem section_lower(c:E)(Q:Three E):
  Projection.sectionAt c (Projection.lower E Q)=Q:=by
 have h:(Projection.sectionAt c).comp (Projection.lower E)=AlgHom.id E (Three E):=by
  ext i
  fin_cases i<;>simp[Projection.lower,Projection.sectionAt,Fin.castSucc]
 exact DFunLike.congr_fun h Q
theorem along_section(d₀:Derivation ℤ E E)(Q:Three E):
  Projection.sectionAt 1 (along d₀ (Projection.lower E Q)) =
   Projection.sectionAt 0 (along d₀ (Projection.lower E Q))+pderiv 2 Q:=by
 induction Q using MvPolynomial.induction_on with
 | C c=>simp[Projection.lower,Projection.sectionAt,along,dr_C]
 | add P Q hp hq=>
  rw[map_add,map_add,map_add,hp,hq,map_add,map_add]
  ring
 | mul_X P i hp=>
  have he:Projection.sectionAt 1 (along d₀ (Projection.lower E (MvPolynomial.X i))) =
    Projection.sectionAt 0 (along d₀ (Projection.lower E (MvPolynomial.X i))) +
     pderiv 2 (MvPolynomial.X i):=by
   fin_cases i<;>simp[Projection.lower,Projection.sectionAt,along,dr_X,after,
    Fin.castSucc,pderiv_X,Pi.single_apply]
  rw[map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   map_add,map_mul,map_mul,hp,he,section_lower,section_lower,
   map_add,map_mul,map_mul,section_lower,section_lower,pderiv_mul]
  ring
theorem expand3_section(c:E)(P:Polynomial (Three E)):
  (expand3 P).map (Projection.sectionAt c).toRingHom=P:=by
 ext i:2
 rw[Polynomial.coeff_map,expand3,Polynomial.coeff_map]
 exact section_lower c (P.coeff i)
theorem section_separates(d₀:Derivation ℤ E E)(hP:Fundamental φ f P)
  (h:rootEval φ f (partialX P)≠0):
  ∃c:E, ¬P∣(moving d₀ P).map (Projection.sectionAt c).toRingHom:=by
 by_contra! ha
 apply h
 rw[hP.vanishes]
 have he:partialX P =
   (moving d₀ P).map (Projection.sectionAt 1).toRingHom -
   (moving d₀ P).map (Projection.sectionAt 0).toRingHom:=by
  ext i:2
  rw[partialX_coeff,Polynomial.coeff_sub,Polynomial.coeff_map,Polynomial.coeff_map,
   moving,liftDer_coeff,expand3,Polynomial.coeff_map]
  exact(eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (along_section d₀ (P.coeff i)).symm))
 rw[he]
 exact dvd_sub (ha 1) (ha 0)
theorem degree_lower{F:MvPolynomial (Fin 3) (RootBase E f)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)(hg:H.degreeOf 3=2)
  (hm:f.Monic)(hs:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:F.degreeOf 2=1):
  H.totalDegree≤4*F.totalDegree:=by
 obtain⟨P,hP⟩:=fundamental hp hf hn hg hm
 have hb:=first_bounds hm hi hτ hF hP
 have ht:=root_transcendental hm hi
 have hz:=partialX_nonzero hp hn ht hP (fun j=>(hb j).2.trans_eq hx)
 obtain⟨c,hc⟩:=section_separates d₀ hP hz
 have ha:∀j,((expand3 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[expand3,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((moving d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[moving,liftDer_coeff]
  exact(along_total _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(expand3 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine elimination_bound hp hf hH hm hn' he ((liftDer_le _ _).trans he)
  ha hmoving (Projection.sectionAt c).toRingHom ?_ ?_ ?_ hP.lower hP.upper ?_
   (divides_moving hn hd hs hP)
 · rw[expand3_section];exact hP.prime
 · rwa[expand3_section]
 · rw[expand3_section]
 rw[expand3_map,←rootEval_iff,hP.vanishes]
end Aster71.Plane.BM18
end
end

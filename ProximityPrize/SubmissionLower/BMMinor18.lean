import ProximityPrize.SubmissionLower.BMRoot18
import Mathlib.LinearAlgebra.Matrix.Nonsingular
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane.bcB
open Matrix Finset Polynomial
open scoped Classical
private abbrev bdH(E:Type)[Field E]:=MvPolynomial (Fin 4) E
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]{d m n:ℕ}
 {φ:bdH E →ₐ[E] Φ}{H:bdH E}{f:Polynomial Φ}
private theorem bdI(M:Matrix (Fin m) (Fin m) (bdH E))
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
 have hsign:(((Equiv.Perm.sign σ:ℤ):bdH E)) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):E):=by simp
 rw[hsign]
 refine(MvPolynomial.totalDegree_mul ..).trans ?_
 rw[MvPolynomial.totalDegree_C,zero_add]
 simpa using aux univ σ
private theorem bdK(hn:n≤m):
  ((univ:Finset (Fin m)).filter (fun j=>j.val<n)).card=n:=by
 let g:Fin n ↪ Fin m:=Fin.castLEEmb hn
 have h:((univ:Finset (Fin m)).filter (fun j=>j.val<n))=univ.map g:=by
  ext i
  simp only[mem_filter,mem_univ,true_and,mem_map]
  exact⟨fun hi=>⟨⟨i.val,hi⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩=>by rw[←hj];exact j.isLt⟩
 rw[h,card_map,card_fin]
private theorem bdJ{M:Matrix (Fin m) (Fin m) (bdH E)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hn:n≤m)(L:Matrix (Fin m) (Fin m) Φ)
  (hL:L.IsLowerTriangular)(hdiag:∀i,L i i=1)
  (hz:∀i j:Fin m,j.val<n→((M.map φ)*L) i j=0):
  H^n∣M.det:=by
 obtain⟨t,ht,h⟩:=hf.finite_set
  (univ.image (fun x:Fin m×Fin m=>L x.1 x.2))
 have he:∀i j, ∃a,φ a=t*L i j:=fun i j=>h _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
 choose a ha using he
 let A:Matrix (Fin m) (Fin m) (bdH E):=Matrix.of a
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
   rw[←Finset.prod_filter,Finset.prod_const,bdK hn]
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
private theorem bdM(p:Polynomial Φ)(hp:p.natDegree<m)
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
theorem bdL{M:Matrix (Fin m) (Fin m) (MvPolynomial (Fin 4) E)}
  (hp:aab.principal φ H)(hf:Fractions φ.toRingHom)(hH:H≠0)
  (hm:f.Monic)(hn:f.natDegree≤ m)
  (hd:∀i j,(M i j).totalDegree≤d)(amJ:M.det≠0)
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
  refine Eq.trans (Finset.sum_congr rfl fun k _=> ?_) (bdM p hp' hg hm j.val)
  rw[Matrix.map_apply,←hc]
  simp only[L,Matrix.of_apply,if_pos hj]
 have hpow:=bdJ hp hf hH hn L hL hdiag hzero
 have dh (n:ℕ):(H^n).totalDegree=n*H.totalDegree:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ,MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hH) hH,
    ih,add_mul,one_mul]
 rw[←dh]
 exact(MvPolynomial.totalDegree_le_of_dvd_of_isDomain hpow amJ).trans (bdI M hd)
end aaa.Plane.bcB
end

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2200000
noncomputable section
namespace Koala29.Bivariate
open Polynomial Finset
open scoped Classical
variable{K:Type} [Field K]

private def flip:Fin 2 ≃ Fin 2:=Equiv.swap 0 1

private def layers(K:Type)[Field K]:MvPolynomial (Fin 2) K ≃+* K[X][X]:=
 ((MvPolynomial.renameEquiv K flip).toRingEquiv.trans
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv).trans
   (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

private theorem layer_eq(g:MvPolynomial (Fin 2) K):
  layers K g=(MvPolynomial.finSuccEquiv K 1 (MvPolynomial.rename flip g)).map
   (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom:=rfl

private theorem vertical(g:MvPolynomial (Fin 2) K):
  (layers K g).natDegree≤g.degreeOf 1:=by
 rw[layer_eq]
 apply natDegree_map_le.trans
 rw[MvPolynomial.natDegree_finSuccEquiv]
 simpa[flip] using
  (MvPolynomial.degreeOf_rename_of_injective (p:=g) flip.injective 1).le

private theorem horizontal(g:MvPolynomial (Fin 2) K)(i:ℕ):
  ((layers K g).coeff i).natDegree≤g.degreeOf 0:=by
 rw[layer_eq,coeff_map]
 let f:=MvPolynomial.finSuccEquiv K 1 (MvPolynomial.rename flip g)
 change (MvPolynomial.uniqueAlgEquiv K (Fin 1) (f.coeff i)).natDegree≤_
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 rw[MvPolynomial.coeff_uniqueAlgEquiv]
 by_contra hh
 have h:n≤(f.coeff i).degreeOf 0:=by
  have hi:=MvPolynomial.le_degreeOf_of_mem_support (0:Fin 1)
   (MvPolynomial.mem_support_iff.mpr hh)
  change Finsupp.single (0:Fin 1) n 0≤_ at hi
  rwa[Finsupp.single_eq_same] at hi
 have hb:=h.trans (MvPolynomial.degreeOf_coeff_finSuccEquiv (MvPolynomial.rename flip g) 0 i)
 have he:(MvPolynomial.rename flip g).degreeOf (Fin.succ (0:Fin 1))=g.degreeOf 0:=by
  simpa[flip] using MvPolynomial.degreeOf_rename_of_injective (p:=g) flip.injective 0
 exact hn.not_ge (hb.trans he.le)

private def test(z y:K):K[X][X] →+* K:=
 eval₂RingHom (evalRingHom z) y

private theorem test_C(z y:K)(p:K[X]):test z y (C p)=eval z p:=by simp[test]

private theorem test_layers(z y:K)(f:MvPolynomial (Fin 2) K):
  test z y (layers K f)=MvPolynomial.eval ![z,y] f:=by
 suffices he:(test z y).comp (layers K).toRingHom=MvPolynomial.eval ![z,y] from
  DFunLike.congr_fun he f
 apply MvPolynomial.ringHom_ext
 · intro r
   change test z y (layers K (MvPolynomial.C r))=_
   simp[layer_eq,MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.finSuccEquiv_apply,test]
 · intro i
   change test z y (layers K (MvPolynomial.X i))=_
   fin_cases i<;>simp[layer_eq,flip,MvPolynomial.uniqueAlgEquiv_apply,
    MvPolynomial.finSuccEquiv_apply,test]
   rw[show(1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ]
   simp[MvPolynomial.uniqueAlgEquiv_apply]

private theorem cost(g F:MvPolynomial (Fin 2) K):
  (resultant (layers K g) (layers K F)).natDegree ≤
   g.degreeOf 0*F.degreeOf 1+g.degreeOf 1*F.degreeOf 0:=by
 rw[Nat.mul_comm (g.degreeOf 0),Nat.add_comm,resultant,Matrix.det_apply]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 apply(natDegree_smul_le _ _).trans
 apply(natDegree_prod_le _ _).trans
 rw[Fin.sum_univ_add]
 apply Nat.add_le_add
 · apply(Finset.sum_le_card_nsmul _ _ (F.degreeOf 0) ?_).trans
   · simp only[card_univ,Fintype.card_fin,smul_eq_mul]
     exact Nat.mul_le_mul_right _ (vertical g)
   intro i _
   simp only[sylvester,Matrix.of_apply,Fin.addCases_left]
   split
   · exact horizontal _ _
   · simp
 · apply(Finset.sum_le_card_nsmul _ _ (g.degreeOf 0) ?_).trans
   · simp only[card_univ,Fintype.card_fin,smul_eq_mul]
     exact Nat.mul_le_mul_right _ (vertical F)
   intro i _
   simp only[sylvester,Matrix.of_apply,Fin.addCases_right]
   split
   · exact horizontal _ _
   · simp

private theorem determinant_ne{R M N ι:Type*} [CommRing R][IsDomain R][AddCommGroup M]
  [Module R M][AddCommGroup N][Module R N][Fintype ι][DecidableEq ι]
  (b:Module.Basis ι R M)(c:Module.Basis ι R N)
  (f:M →ₗ[R] N)(hf:∀x,f x=0→x=0):
  (f.toMatrix b c).det≠0:=by
 intro h
 obtain⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
 apply b.equivFun.symm.map_ne_zero_iff.mpr hv
 apply hf
 rw[←c.equivFun.injective.eq_iff]
 simp_all[funext_iff,Matrix.mulVec,dotProduct,LinearMap.toMatrix_apply,mul_comm]

private theorem resultant_ne{F G:K[X][X]}(hF:Prime F)(hG:¬F∣G):
  resultant F G≠0:=by
 rw[resultant, ←toMatrix_sylvesterMap' F G le_rfl le_rfl]
 apply determinant_ne
 intro w hw
 have he:F*w.2.val+G*w.1.val=0:=congrArg Subtype.val hw
 have hdiv:F∣G*w.1.val:=by
  rw[eq_neg_of_add_eq_zero_right he]
  exact dvd_neg.mpr (dvd_mul_right F w.2.val)
 have h1:w.1.val=0:=by
  by_contra hn
  have hd:=natDegree_le_of_dvd ((hF.dvd_or_dvd hdiv).resolve_left hG) hn
  exact(natDegree_lt_iff_degree_lt hn |>.mpr (mem_degreeLT.mp w.1.property)).not_ge hd
 rw[h1,mul_zero,add_zero] at he
 exact Prod.ext (Subtype.ext h1) (Subtype.ext ((mul_eq_zero.mp he).resolve_left hF.ne_zero))


private theorem vanishing{F G:K[X][X]}(hp:Prime F)(hn:¬ F∣G)(z y:K)
  (hf:test z y F=0)(hg:test z y G=0):(resultant F G).eval z=0:=by
 by_cases he:F.natDegree≠0∨G.natDegree≠0
 · obtain⟨p,q,_,_,h⟩:=exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl he
   have hh:=congrArg (test z y) h
   rwa[map_add,map_mul,map_mul,hf,hg,zero_mul,zero_mul,add_zero,test_C,eq_comm] at hh
 push Not at he
 have divides (a:K[X][X]) (h:a.natDegree=0) (ha:test z y a=0):
   C (X-C z)∣a:=by
  have e:=eq_C_of_natDegree_eq_zero h
  rw[e,test_C] at ha
  rw[e]
  exact map_dvd C (dvd_iff_isRoot.mpr ha)
 have hq:Prime (C (X-C z):K[X][X]):=
  Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_X_sub_C z))
 exact(hn ((hq.irreducible.dvd_symm hp.irreducible (divides F he.1 hf)).trans
  (divides G he.2 hg))).elim

theorem bezout{g F:MvPolynomial (Fin 2) K}{Γ:Finset K}{x:K→K}
  (hg:Irreducible g)(hf:¬ g∣F)
  (hs:∀z∈Γ,MvPolynomial.eval ![z,x z] g=0∧MvPolynomial.eval ![z,x z] F=0):
  Γ.card≤g.degreeOf 0*F.degreeOf 1+g.degreeOf 1*F.degreeOf 0:=by
 have hp:Prime (layers K g):=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp ((MulEquiv.irreducible_iff (layers K)).mpr hg)
 have hn:¬ layers K g∣layers K F:=by
  intro h
  exact hf (by simpa using map_dvd (layers K).symm h)
 apply le_trans _ (cost g F)
 apply Polynomial.card_le_degree_of_subset_roots
 intro z hz
 rw[Polynomial.mem_roots (resultant_ne hp hn)]
 exact vanishing hp hn z (x z) ((test_layers _ _ _).trans (hs z hz).1)
  ((test_layers _ _ _).trans (hs z hz).2)
set_option maxHeartbeats 3000000
open Polynomial Finset
variable{p:ℕ}{U V d₁:K[X][X]}{d:K[X]}{c:K}

private theorem high_div(hp:0<(U.map (evalRingHom c)).natDegree)
  (h:C (X-C c)^p∣C d-U*V):(X-C c)^p∣d:=by
 induction p generalizing d V with
 | zero=>simp
 | succ p ih=>
  let W:=X-C c
  have hdiv:C W∣C d-U*V:=(dvd_pow_self (C W) (Nat.succ_ne_zero p)).trans h
  have hz:=(C_dvd_iff_dvd_coeff _ _).mp hdiv
  have h0:(C d-U*V).map (evalRingHom c)=0:=by
   ext i
   rw[coeff_map,coeff_zero]
   exact dvd_iff_isRoot.mp (hz i)
  have hbase:(U.map (evalRingHom c))*(V.map (evalRingHom c))=C (eval c d):=by
   symm;simpa[sub_eq_zero] using h0
  have hu:U.map (evalRingHom c)≠0:=by
   intro he
   rw[he,natDegree_zero] at hp
   exact hp.false
  have hv:V.map (evalRingHom c)=0:=by
   by_contra hh
   have hdn:=congrArg natDegree hbase
   rw[natDegree_mul hu hh,natDegree_C] at hdn
   omega
  rw[hv,mul_zero] at hbase
  have hd:W∣d:=dvd_iff_isRoot.mpr (C_injective (by
   rw[map_zero]
   exact hbase.symm))
  have hvd:C W∣V:=by
   apply(C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   have he:=congrArg (fun R=>R.coeff i) hv
   rw[coeff_map,coeff_zero] at he
   exact dvd_iff_isRoot.mpr he
  obtain⟨v,rfl⟩:=hvd
  obtain⟨r,rfl⟩:=hd
  have hn:C W≠0:=C_ne_zero.mpr (X_sub_C_ne_zero c)
  change (C W)^(p+1)∣C (W*r)-U*(C W*v) at h
  rw[pow_succ',map_mul,mul_left_comm U,←mul_sub] at h
  have he:=ih ((mul_dvd_mul_iff_left hn).mp h)
  rw[pow_succ']
  exact mul_dvd_mul_left W he

private theorem forced(hp:0<(U.map (evalRingHom c)).natDegree)
  (hU:Prime U)(hn:(resultant U V).natDegree<p)
  (h:C (X-C c)^p∣V-U*d₁):U∣V:=by
 by_contra hh
 have hpos:0<U.natDegree:=hp.trans_le natDegree_map_le
 obtain⟨r,s,_,_,he⟩:=exists_mul_add_mul_eq_C_resultant U V le_rfl le_rfl (.inl hpos.ne')
 have hdiv:C (X-C c)^p∣C (resultant U V)-U*(r+d₁*s):=by
  rw[←he,mul_add,←mul_assoc,add_sub_add_left_eq_sub,←sub_mul]
  exact h.mul_right _
 have hd:=natDegree_le_of_dvd (high_div hp hdiv) (resultant_ne hU hh)
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at hd
 exact hn.not_ge hd

local notation "Pair" => MvPolynomial (Fin 2) K
local notation "sampleP" => MvPolynomial.eval
local notation "idx" => (MvPolynomial.X 0 : Pair)
local notation "constP" => (MvPolynomial.C : K →+* Pair)



variable{Γ:Finset K}{x:K→K}{F E:MvPolynomial (Fin 2) K}{H:K→MvPolynomial (Fin 2) K}
private def zeros(Γ:Finset K)(x:K→K)(g:Pair):=(Finset.filter (fun z=>sampleP ![z,x z] g=0) Γ)
local notation "hor" => MvPolynomial.degreeOf 0
local notation "ver" => MvPolynomial.degreeOf 1



end Koala29.Bivariate

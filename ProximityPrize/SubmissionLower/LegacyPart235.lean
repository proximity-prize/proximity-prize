-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart234
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionMarkedInfinitySeeds
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Algebra Polynomial fA0 Module lBX UniqueFactorizationMonoid
open scoped Polynomial TensorProduct
variable{k:Type} [Field k][DecidableEq k]
theorem mPN (P:(Polynomial (Polynomial k))) : Squarefree (mOK P) := by
  let S := mOJ P
  have eq : mOK P=S.val.prod := by
    calc mOK P = ∏ i∈S,i := Finset.prod_coe_sort S id
         _ = S.val.prod := by simp only [Finset.prod,Multiset.map_id']
  have nz : mOK P≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>(mOI P i).ne_zero
  apply (squarefree_iff_nodup_normalizedFactors nz).mpr
  rw [eq,normalizedFactors_prod_eq _ (fun x hx=>irreducible_of_normalized_factor x
    (Multiset.mem_toFinset.mp (show x∈S from hx)))]
  have norm : S.val.map normalize=S.val := by
    calc S.val.map normalize = S.val.map id :=
           Multiset.map_congr rfl fun x hx=>normalize_normalized_factor x
             (Multiset.mem_toFinset.mp (show x∈S from hx))
         _ = S.val := Multiset.map_id' _
  rw [norm]
  exact S.nodup
theorem mPM(P:(Polynomial (Polynomial k)))(nz:P≠0):mOK P∣P:=by
 apply Dvd.dvd.trans _ (mOP P nz).dvd
 apply Finset.prod_dvd_prod_of_dvd
 intro i _
 exact dvd_pow_self _ (mON P i).ne'
private theorem mPS{A B:Type*} [Semiring A][Semiring B][Nontrivial B]
  (j:A→+*B)(p:(Polynomial A))(keep:j p.trailingCoeff≠0):
  p.map j≠0∧(p.map j).natTrailingDegree=p.natTrailingDegree:=by
 have c:(p.map j).coeff p.natTrailingDegree≠0:=by
  rw[coeff_map]
  exact keep
 have n:p.map j≠0:=by intro h;rw[h,coeff_zero] at c;exact c rfl
 refine⟨n,le_antisymm (natTrailingDegree_le_of_ne_zero c) ?_⟩
 by_contra! lt
 have h:p.coeff (p.map j).natTrailingDegree=0:=coeff_eq_zero_of_lt_natTrailingDegree lt
 exact(coeff_natTrailingDegree_ne_zero.mpr n) (by rw[coeff_map,h,map_zero])
theorem mPL(δ:Plane k)(nz:δ≠0):
  let avoid:=(Bivariate.swap δ).trailingCoeff
  avoid≠0∧avoid.natDegree≤δ.natDegree ∧
   ∀z:k,avoid.eval z≠0 →
    ((mOK (Bivariate.swap δ)).map (evalRingHom z))≠0 ∧
    ((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity 0≤1:=by
 let P:=Bivariate.swap δ
 have np:P≠0:=(map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
 have degree:P.trailingCoeff.natDegree≤δ.natDegree:=by
  have h:=fDl.mEh P P.natTrailingDegree
  change P.trailingCoeff.natDegree≤(Bivariate.swap (Bivariate.swap δ)).natDegree at h
  rwa[Bivariate.swap_swap_apply] at h
 refine⟨coeff_natTrailingDegree_ne_zero.mpr np,degree,?_⟩
 intro z keep
 let B:=mOK P
 let j:=evalRingHom z
 obtain⟨Q,eq⟩:=mPM P np
 have keepB:j B.trailingCoeff≠0:=by
  intro zero
  change j P.trailingCoeff≠0 at keep
  apply keep
  rw[eq,trailingCoeff_mul,map_mul,zero,zero_mul]
 obtain⟨good,tr⟩:=mPS j B keepB
 refine⟨good,?_⟩
 rw[rootMultiplicity_eq_natTrailingDegree',tr]
 by_contra! aaS
 have div:(Polynomial.X:(Polynomial (Polynomial k)))^2∣B:=
  X_pow_dvd_iff.mpr fun i hi=>coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le aaS)
 exact(irreducible_X.not_isUnit) ((mPN P) _ (by simpa only[pow_two] using div))
end
end fAU.fDk
end Merged_R6960CollisionMarkedInfinitySeeds
section Merged_R6960CollisionMarkedInfinityIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Algebra Polynomial fA0 Module lBX UniqueFactorizationMonoid
open scoped Polynomial TensorProduct fAU.fDk
variable{k:Type} [Field k][DecidableEq k]
variable{E:Type} [Field E][Algebra (Plane k) E]
 [Algebra (FractionRing (Plane k)) E][IsScalarTower (Plane k) (FractionRing (Plane k)) E]
 [FiniteDimensional (FractionRing (Plane k)) E][Algebra.IsSeparable (FractionRing (Plane k)) E]
local instance mPR (z:k):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (fDX E z)
theorem mPK(p:ℕ)[CharP k p][CharP (FractionRing (Polynomial k)) p]
  (small:finrank (FractionRing (Plane k)) E<p)
  (δ:Plane k)(nz:δ≠0)
  (principal:lDh (A:=Plane k) (E:=E) (FractionRing (Plane k))=Ideal.span {δ})
  (z:k)[IsReduced (mOn (E:=E) z)]
  (keep:(Bivariate.swap δ).trailingCoeff.eval z≠0):
  ∃d:(Polynomial k),d.eval 0≠0 ∧
   ∀v:mOn (E:=E) z,IsIntegral (Polynomial k) v →
    ∃u:Fiber E z,(1 ⊗ₜ[(Polynomial k)] u:mOn (E:=E) z)=algebraMap (Polynomial k) (mOn (E:=E) z) d*v:=by
 obtain⟨_,_,test⟩:=mPL δ nz
 obtain⟨_,small0⟩:=test z keep
 obtain⟨_,d,dn,_,support,clear⟩:=mOX p small z δ nz principal
 refine⟨d,?_,clear⟩
 intro zero
 have bad:=support 0 ((mem_roots dn).mpr zero)
 omega
end
end fAU.fDk
end Merged_R6960CollisionMarkedInfinityIndex
section Merged_R6960CollisionMarkedAxisIndex
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra lBX Module
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E]
 [Algebra.IsSeparable fAK E]
local instance mPP (z:L):CommRing (ajz E true z):=
 @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
local instance mPQ [Algebra (Plane L) E] (z:L):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
theorem mPI(b:Bool):
  let:Algebra (FractionRing (Plane L)) E:=mOt b
  FiniteDimensional (FractionRing (Plane L)) E:=by
 let:Algebra (FractionRing (Plane L)) E:=mOt b
 exact Module.Finite.of_basis (mOu (E:=E) b (Module.finBasis fAK E)).val
theorem mPJ(b:Bool):
  let:Algebra (FractionRing (Plane L)) E:=mOt b
  finrank (FractionRing (Plane L)) E=finrank fAK E:=by
 let:Algebra (FractionRing (Plane L)) E:=mOt b
 exact(finrank_eq_card_basis (mOu (E:=E) b (Module.finBasis fAK E)).val).trans
  (Fintype.card_fin _)
def mPH(b:Bool):Ideal (Plane L):=
 let:Algebra (Plane L) E:=mOz b
 let:Algebra (FractionRing (Plane L)) E:=mOt b
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mOC b
 let:FiniteDimensional (FractionRing (Plane L)) E:=mPI b
 let:Algebra.IsSeparable (FractionRing (Plane L)) E:=mOv b
 lDh (A:=Plane L) (E:=E) (FractionRing (Plane L))
omit [Algebra.IsSeparable fAK E] in
private theorem mPT(b:Bool)(z:L)(nz:z≠0)[IsReduced (mOl (E:=E) z)]:
  let:Algebra (Plane L) E:=mOz b
  IsReduced (mOn (E:=E) z):=by
 let:Algebra (Plane L) E:=mOz b
 let g:=(mOw (E:=E) b z nz).val
 constructor
 intro x hx
 apply g.injective
 rw[map_zero]
 exact IsReduced.eq_zero _ (hx.map g.toRingHom)
omit [Algebra.IsSeparable fAK E] in
private theorem mPO(b:Bool)(z:L)(nz:z≠0)
  (d:(Polynomial L))(η:mOl (E:=E) z) (idem:η^2=η)
  (clear:let:Algebra (Plane L) E:=mOz b
   ∀x:mOn (E:=E) z,IsIntegral (Polynomial L) x →
    ∃u:Fiber E z,(1 ⊗ₜ[(Polynomial L)] u:mOn (E:=E) z)=
     algebraMap (Polynomial L) (mOn (E:=E) z) d*x):
  ∃v∈fBj E true z b,
   mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z b d)*η:=by
 let:Algebra (Plane L) E:=mOz b
 let V:=mOn (E:=E) z
 let G:=mOw (E:=E) b z nz
 let g:=G.val
 let x:V:=g.symm η
 have idemx:x^2=x:=
  (map_pow g.symm η 2).symm.trans (congrArg g.symm idem)
 obtain⟨u,hu⟩:=clear x (mO0 (A:=(Polynomial L)) x idemx)
 let φ:=mOq (E:=E) b z nz
 refine⟨φ.val u,(φ.property.2.2 _).mp ⟨u,rfl⟩,?_⟩
 have m:=congrArg g hu
 rw[G.property.1,map_mul,mOx] at m
 change mOE (E:=E) z (φ.val u)=mOE (E:=E) z (fB7 E true z b d)*g (g.symm η) at m
 rw[RingEquiv.apply_symm_apply] at m
 exact m
theorem mPF(p:ℕ)[CharP L p][CharP (FractionRing (Polynomial L)) p]
  (small:finrank fAK E<p)(z:L)(nz:z≠0)[IsReduced (mOl (E:=E) z)]
  (δ:Plane L)(nonzero:δ≠0)(principal:mPH (E:=E) false=Ideal.span {δ})
  [DecidableEq L]:
  (mOK (Bivariate.swap δ)).map (evalRingHom z)≠0 ∧
  ∃d:(Polynomial L),d≠0∧d^2∣δ.eval (C z) ∧
   (∀x∈d.roots,2≤((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x) ∧
   ∀η:mOl (E:=E) z,η^2=η →
    ∃v∈fBj E true z false,
     mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z false d)*η:=by
 let:Algebra (Plane L) E:=mOz false
 let:Algebra (FractionRing (Plane L)) E:=mOt false
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mOC false
 let:FiniteDimensional (FractionRing (Plane L)) E:=mPI false
 let:Algebra.IsSeparable (FractionRing (Plane L)) E:=mOv false
 let:IsReduced (mOn (E:=E) z):=mPT false z nz
 have degree:finrank (FractionRing (Plane L)) E<p:=
  (mPJ (E:=E) false).symm ▸ small
 obtain⟨good,d,dn,dvd,support,clear⟩:=mOX p degree z δ nonzero principal
 exact⟨good,d,dn,dvd,support,fun η idem=>mPO false z nz d η idem clear⟩
theorem mPG(p:ℕ)[CharP L p][CharP (FractionRing (Polynomial L)) p]
  (small:finrank fAK E<p)(z:L)(nz:z≠0)[IsReduced (mOl (E:=E) z)]
  (δ:Plane L)(nonzero:δ≠0)(principal:mPH (E:=E) true=Ideal.span {δ})
  [DecidableEq L](good:(Bivariate.swap δ).trailingCoeff.eval z≠0):
  ∃d:(Polynomial L),d.eval 0≠0 ∧
   ∀η:mOl (E:=E) z,η^2=η →
    ∃v∈fBj E true z true,
     mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z true d)*η:=by
 let:Algebra (Plane L) E:=mOz true
 let:Algebra (FractionRing (Plane L)) E:=mOt true
 let:SMul (Plane L) (FractionRing (Plane L)):=
  (inferInstance:Algebra (Plane L) (FractionRing (Plane L))).toSMul
 let:IsScalarTower (Plane L) (FractionRing (Plane L)) E:=mOC true
 let:FiniteDimensional (FractionRing (Plane L)) E:=mPI true
 let:Algebra.IsSeparable (FractionRing (Plane L)) E:=mOv true
 let:IsReduced (mOn (E:=E) z):=mPT true z nz
 have degree:finrank (FractionRing (Plane L)) E<p:=
  (mPJ (E:=E) true).symm ▸ small
 obtain⟨d,d0,clear⟩:=mPK p degree δ nonzero principal z good
 exact⟨d,d0,fun η idem=>mPO true z nz d η idem clear⟩
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisIndex
end

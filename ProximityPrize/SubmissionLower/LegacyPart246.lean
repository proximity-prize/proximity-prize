-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart111
import ProximityPrize.SubmissionLower.LegacyPart138
import ProximityPrize.SubmissionLower.LegacyPart240
import ProximityPrize.SubmissionLower.LegacyPart245
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
/- The quotient multiplication and global Hilbert function step in
   VolumeStep73 (LegacyPart002) are adapted from Jet4_Bezout5D. -/
/- Chart lemmas for the expanded horizontal degree interval.
Adapted from the inherited chart proofs in Z6969Pack0422. -/
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
section
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace fAU.fAY
noncomputable section
open a6C (L)
open Polynomial
open fAW (fAK Scalar)
open fAZ (constants)
open fA2 (Curve ordinate view)
open scoped Polynomial fAU.fAW
set_option backward.isDefEq.respectTransparency.types false
variable{E:Type*} [Field E][Algebra fAK E]
theorem mUc
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0):
  Algebra.IsSeparable fAK E:=by
 classical
 let:FiniteDimensional fAK E:=basis.finite
 let:Algebra (Polynomial Scalar) E:=((algebraMap fAK E).comp (algebraMap (Polynomial Scalar) fAK)).toAlgebra
 let:IsScalarTower (Polynomial Scalar) fAK E:=
  IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=fAK) (A:=E) fun _=>rfl
 have root_in_tower:aeval basis.gen (mJL.toSeed (view f))=0:=by
  rw[aeval_map_algebraMap] at root
  exact root
 have small:Module.finrank fAK E<K1.p:=by
  rw[fAU.fAW.fCb f ir lo basis root_in_tower]
  exact hi.trans (by decide+kernel)
 constructor
 intro x
 have integ:IsIntegral fAK x:=Algebra.IsIntegral.isIntegral x
 let:CharP fAK K1.p:=charP_of_injective_ringHom constants.injective K1.p
 exact(separable_iff_derivative_ne_zero (minpoly.irreducible integ)).mpr
  (fDl.mEn K1.p _ (minpoly.natDegree_pos integ)
   ((minpoly.natDegree_le x).trans_lt small))
end
end fAU.fAY
section Z6969Source0422
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fAY
noncomputable section
open Polynomial Algebra
open a6C (L)
open fAW (fAK Scalar)
open fAN (Chart)
open fAZ (fBf constants)
open fA2 (Curve ordinate view)
open scoped Polynomial fAU.fAW fAU.fAY
variable{E:Type*} [Field E][Algebra fAK E]
theorem mUb
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0):
  ∃probes:Chart→Finset E, ∀s (x:E),IsIntegral (fBf s) x↔
   ∀d∈probes s,Algebra.trace fAK E (d*x)∈fBf s:=by
 classical
 let:FiniteDimensional fAK E:=basis.finite
 have:Algebra.IsSeparable fAK E:=mUc f ir lo hi basis root
 have test (s:Chart):∃probes:Finset E, ∀x:E,IsIntegral (fBf s) x↔
   ∀d∈probes,Algebra.trace fAK E (d*x)∈fBf s:=by
  obtain⟨probes,h⟩:=mJA.mLV (fBf s) fAK E
  refine⟨probes,?_⟩
  intro x
  rw[h]
  have mem (t:fAK):t∈(1:Submodule (fBf s) fAK)↔t∈fBf s:=by
   rw[Submodule.mem_one]
   exact⟨fun ⟨v,eq⟩=>eq ▸ v.property,fun inside=>⟨⟨t,inside⟩,rfl⟩⟩
  simp only[mem,mul_comm x]
 choose probes ok using test
 exact⟨probes,ok⟩
end
end fAU.fAY
end
section Merged_R6960ChartGlobalTests
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mJy
open fAW fAZ fAN fAM Algebra
open scoped fAU.fAY
open Polynomial
open a6C (L)
open fA2 (Curve ordinate view)
variable{E:Type*} [Field E][Algebra fAK E]
theorem mUm(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(b:PowerBasis fAK E)
  (root:aeval b.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0):
  ∃n D:ℕ, ∃P:E →ₗ[fAK] (Fin n→fAK), ∀s (x:E),
   IsIntegral (fBf s) x↔ ∀j,P x j/frame D D s∈fBf s:=by
 classical
 let:FiniteDimensional fAK E:=b.finite
 have:Algebra.IsSeparable fAK E:=fAY.mUc f ir lo hi b root
 obtain⟨T,lAZ⟩:=fAY.mUb f ir lo hi b root
 let J:=(s:Chart) × ↥(T s)
 let ell (j:J):=traceForm fAK E j.2.val
 have regular (j:J) (x:E) (h:IsIntegral (fBf j.1) x):ell j x∈fBf j.1:=
  (lAZ j.1 x).mp h j.2 j.2.property
 have existsBound (a:Chart×J):∃N:ℕ, ∀x:E,IsIntegral (fBf a.1) x →
   boundary a.1 a.2.1^N*ell a.2 x∈fBf a.1:=by
  let:=IsIntegralClosure.finite (fBf a.1) fAK E (integralClosure (fBf a.1) E)
  exact mN8 a.2.1 a.1 (ell a.2) (regular a.2)
 choose bound fEu using existsBound
 let D:=Finset.univ.sup bound
 let reindex:=(Fintype.equivFin J).symm
 let P:=LinearMap.pi (fun j:Fin (Fintype.card J)=>
  frame D D (reindex j).1•ell (reindex j))
 refine⟨Fintype.card J,D,P,fun s x=>⟨?_,?_⟩⟩
 · intro int i
   let j:=reindex i
   have le:bound (s,j)≤D:=Finset.le_sup (f:=bound) (Finset.mem_univ _)
   change frame D D j.1*ell j x/frame D D s∈fBf s
   rw[mul_div_right_comm,mLy,←Nat.sub_add_cancel le,pow_add,mul_assoc]
   exact(fBf s).mul_mem ((fBf s).pow_mem (mKa s j.1) _) (fEu (s,j) x int)
 · intro hx
   apply(lAZ s x).mpr
   intro d hd
   let j:J:=⟨s,⟨d,hd⟩⟩
   obtain⟨i,eq⟩:= reindex.surjective j
   have val:=hx i
   change frame D D (reindex i).1*ell (reindex i) x/frame D D s∈fBf s at val
   rw[eq] at val
   simpa only[j,mul_div_right_comm,div_self (mLx D D s),one_mul,ell,traceForm_apply] using val
end fAU.mJy
end
end Merged_R6960ChartGlobalTests
section Merged_R6960RetainedChartGluing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.mT7
open fAN (Chart)
open fAW fAZ mJI mJy
open fA2 (Curve ordinate view height)
open Polynomial
open a6C (L)
open fAU.fAZ (mLn mLO)
private theorem mUe(a b D:ℕ)(s:Chart):
  frame (a+D) (b+D) s=frame a b s*frame D D s:=by
 simp only[frame,pow_add];ring
variable{E:Type*} [Field E][Algebra fAK E]
theorem mUf(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0):
  ∃H:ℕ, ∀a b,H<a→H<b →
   ∀u:Chart→E,Compatible a b u→ ∃c,mJB a b u c:=by
 classical
 obtain⟨n,D,P,lAZ⟩:=mUm f ir lo hi basis root
 let deq:DecidableEq fAK:=Classical.decEq _
 let:DecidableEq (RatFunc Scalar):=deq
 obtain⟨k,image⟩:=@mJz.mLf Scalar (Fin n) _ _ deq (LinearMap.range P)
 refine⟨k+D,fun a b ha hb u compatible=> ?_⟩
 let i:=a-D
 let j:=b-D
 have ia:i+D=a:=Nat.sub_add_cancel (by omega)
 have jb:j+D=b:=Nat.sub_add_cancel (by omega)
 have ik:k< i:=by dsimp[i];omega
 have msH:0<j:=by dsimp[j];omega
 have bo1 (s):frame a b s=frame i j s*frame D D s:=by
  simpa only[ia,jb] using mUe i j D s
 have transport (r:Fin n):mJM i j (fun s=>P (u s) r):=by
  intro s t
  let proj:= (LinearMap.proj r).comp P
  let test:= (frame D D s)⁻¹•proj
  have regular (x:E) (hx:IsIntegral (fBf s) x):test x∈fBf s:=by
   simpa only[test,proj,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    smul_eq_mul,div_eq_mul_inv,mul_comm] using (lAZ s x).mp hx r
  have m:=mMA s t test regular _ (compatible s t)
  change test (algebraMap fAK E (frame a b s)*(u s-u t))∈_ at m
  rw[←Algebra.smul_def,map_smul,smul_eq_mul] at m
  change frame a b s*((frame D D s)⁻¹*P (u s-u t) r)∈_ at m
  rw[bo1,mul_assoc,←mul_assoc (frame D D s),mul_inv_cancel₀ (mLx _ _ _),one_mul,
   map_sub,Pi.sub_apply] at m
  exact m
 choose c sol using fun r=>mNy i j (by omega) msH _ (transport r)
 have inField:c∈LinearMap.range P:=by
  apply image i ik c (P (u (false,false))) (P (u (true,false))) ⟨_,rfl⟩ ⟨_,rfl⟩
  · intro r
    have h:=fAU.fAZ.mLn (sol r (false,false))
    simpa[frame] using (algebraMap (Polynomial Scalar) fAK).range.neg_mem h
  · intro r
    have h:=@fAU.fAZ.mLO deq _ (sol r (true,false))
    obtain⟨v,eq⟩:=h
    have val:(v:fAK)=RatFunc.X^i*(P (u (true,false)) r-c r):=by simpa[frame] using eq
    have vin: -(v:fAK)∈ @mJG Scalar _ deq:=
     (@mJG Scalar _ deq).toSubring.neg_mem v.property
    rw[val] at vin
    simpa only[←mul_neg,neg_sub] using vin
 obtain⟨v,pv⟩:=inField
 refine⟨v,fun s=>(lAZ s _).mpr (fun r=> ?_)⟩
 rw[←Algebra.smul_def,map_smul,map_sub,pv,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,bo1,
  mul_right_comm,mul_div_cancel_right₀ _ (mLx D D s)]
 exact sol r s
end fAU.mT7
end
end Merged_R6960RetainedChartGluing
section Merged_R6960RetainedGoodCrossing
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fA3
open Module Algebra Matrix Polynomial
open scoped TensorProduct BigOperators Polynomial
open a6C (L)
open fAW (fAK Scalar)
open fAZ (fBf)
open fAY (fB0)
open scoped fAU.fAY
open fA2 (Curve ordinate view)
open fAU.fAW (fCb)
private theorem mUd(P:(Polynomial L))(pn:P≠0):
  ∃a:L,a≠0∧P.eval a≠0:=by
 classical
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
 exact⟨a,fun z=>ha (z ▸ Finset.mem_insert_self ..),
  fun v=>ha (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((mem_roots pn).mpr v)))⟩
theorem mT9{E:Type} [Field E][Algebra fAK E]
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0):
  let A:=fBf (false,false)
  let eqv:= (fB0 (false,false)).symm.toRingHom
  ∃x z:L,x≠0∧z≠0∧ ∀(k:Type) [Field k] (φ:A →+* k),
   ((RingHom.ker φ)≤RingHom.ker (((evalRingHom x).comp (mapRingHom (evalRingHom z))).comp eqv)) →
   letI:=φ.toAlgebra
   Nonempty (Basis (Fin (f.degreeOf ordinate)) k (k ⊗[A] Order A E)) ∧
    IsReduced (k ⊗[A] Order A E):=by
 classical
 let A:=fBf (false,false)
 let:FiniteDimensional fAK E:=basis.finite
 have:Algebra.IsSeparable fAK E:=fAY.mUc f ir lo hi basis root
 let:Algebra (Polynomial Scalar) E:=((algebraMap fAK E).comp (algebraMap (Polynomial Scalar) fAK)).toAlgebra
 let:IsScalarTower (Polynomial Scalar) fAK E:=IsScalarTower.of_algebraMap_eq
  (R:=(Polynomial Scalar)) (S:=fAK) (A:=E) fun _=>rfl
 have deg:finrank fAK E=f.degreeOf ordinate:=fAU.fAW.fCb f ir lo basis
  (by rw[aeval_map_algebraMap] at root;exact root)
 obtain⟨g,nz,openSet⟩:=fBF A fAK E
 let P:=(fB0 (false,false)).symm g
 have pn:P≠0:=(map_ne_zero_iff _ (fB0 (false,false)).symm.injective).mpr nz
 obtain⟨z,zn,goodZ⟩:=mUd P.leadingCoeff (leadingCoeff_ne_zero.mpr pn)
 let Q:=P.map (evalRingHom z)
 have qn:Q≠0:=by
  intro zero
  have van:=congrArg (fun h:(Polynomial L)=>h.coeff P.natDegree) zero
  exact goodZ (by simpa only[Q,coeff_map,coeff_natDegree,coeff_zero,coe_evalRingHom] using van)
 obtain⟨x,xn,goodX⟩:=mUd Q qn
 refine⟨x,z,xn,zn,fun k _ φ le=> ?_⟩
 have pass:φ g≠0:=by
  intro zero
  have bad:=le (RingHom.mem_ker.mpr zero)
  exact goodX bad
 simpa only[deg] using openSet k φ pass
end fAU.fA3
end
end Merged_R6960RetainedGoodCrossing
section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fA7
noncomputable section
open a6C (L)
open fAW (fAK)
open fAZ fAY fAM fA6
open Polynomial Module Algebra
open fA2 (Curve ordinate view)
open scoped fAU.fA7 Polynomial TensorProduct
variable(E:Type)[Field E][Algebra fAK E]
theorem mT8(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial fAW.Scalar) fAK))=0):
  ∃x z:L,x≠0∧z≠0∧Nonempty (Basis (Fin (f.degreeOf ordinate)) L (fAO E x z)) ∧
   IsReduced (fAO E x z):=by
 obtain⟨x,z,nx,nz,good⟩:=fA3.mT9 f ir lo hi basis root
 letI:=(point x z).toRingHom.toAlgebra
 obtain⟨⟨B⟩,reduced⟩:=good L (point x z).toRingHom le_rfl
 let e:=fCD E x z nx nz
 refine⟨x,z,nx,nz,⟨B.map e.symm.toLinearEquiv⟩,?_⟩
 constructor
 intro a ha
 exact e.injective ((ha.map e.toRingHom).eq_zero.trans (map_zero e).symm)
end
end fAU.fA7
end
end Z6969Source0422
section Merged_R6960CollisionMarkedHorizontalHorner
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (Scalar fAK)
open fA2 (Curve ordinate parameter view mOd mOe)
open fA7 (fAO fBj transition)
open fDn (mNV)
open Polynomial Module fAR
open scoped Polynomial fAU.fAW fAU.fA7
open fAU.fDn (mNX)
open fAU.fAY (mML)
open fAU.fAW (fCb)
variable{E:Type} [Field E] [original:Algebra fAK E]
@[instance_reducible] private def mUg:Algebra fAK E:=
 ((algebraMap fAK E).comp mNV.toRingHom).toAlgebra
private theorem mUi(P:fDl.fDq)(y:E)
  (root:aeval y ((mJL.toSeed P).map (algebraMap (Polynomial Scalar) fAK))=0):
  let:Algebra fAK E:=mUg (E:=E)
  aeval y ((mJL.toSeed (fDH P)).map (algebraMap (Polynomial Scalar) fAK))=0:=by
 let k:=algebraMap fAK E
 let j:=algebraMap (Polynomial Scalar) fAK
 let c:=Polynomial.mapRingHom (algebraMap (Polynomial L) Scalar)
 let a:=mUg (E:=E)
 let:Algebra fAK E:=a
 have coordinate:(((k.comp mNV.toRingHom).comp j).comp c).comp Bivariate.swap.toRingHom =
   (k.comp j).comp c:=by
  apply RingHom.ext
  intro p
  have pmap (q:fA1.Plane L):
    fAY.fB1 (false,false) q=j (c q):=
   DFunLike.congr_fun fAU.fAY.mML q
  change k (mNV (j (c (Bivariate.swap p))))=k (j (c p))
  rw[←pmap,fAU.fDn.mNX,Bivariate.swap_swap_apply,pmap]
 change (((P.map Bivariate.swap.toRingHom).map c).map j).eval₂ (k.comp mNV.toRingHom) y=0
 rw[eval₂_map,eval₂_map,eval₂_map,coordinate]
 change ((P.map c).map j).eval₂ k y=0 at root
 rwa[eval₂_map,eval₂_map] at root
private theorem mUh(b:PowerBasis fAK E):
  let y:=b.gen
  let n:=b.dim
  let:Algebra fAK E:=mUg (E:=E)
  (minpoly fAK y).natDegree=n:=by
 let y:=b.gen
 let n:=b.dim
 have oldInt:Algebra.IsIntegral fAK E:=by
  let:FiniteDimensional fAK E:=b.finite
  infer_instance
 let mp:=minpoly fAK y
 have md:mp.natDegree=n:=b.natDegree_minpoly
 let a:=mUg (E:=E)
 let:Algebra fAK E:=a
 have co:a.algebraMap.comp mNV.symm.toRingHom =
   (RingEquiv.refl E).toRingHom.comp original.algebraMap:=by
  apply RingHom.ext
  intro x
  change original.algebraMap (mNV (mNV.symm x))=original.algebraMap x
  rw[mNV.apply_symm_apply]
 have eq:mp.map mNV.symm.toRingHom=minpoly fAK y:=
  @minpoly.map_eq_of_equiv_equiv fAK _ fAK E E _ _ _ _ _ _
   original a oldInt mNV.symm (RingEquiv.refl E) co y
 change (minpoly fAK y).natDegree=n
 rw[←eq]
 exact(natDegree_map_eq_of_injective (f:=mNV.symm.toRingHom) mNV.symm.injective mp).trans md
private theorem mUj
  (Q:(Polynomial (Polynomial Scalar)))(v:ℕ)(pos:0<Q.natDegree)
  (width:∀i,(Q.coeff i).natDegree≤v)(y:E)
  (root:aeval y (Q.map (algebraMap (Polynomial Scalar) fAK))=0)
  (mindeg:(minpoly fAK y).natDegree=Q.natDegree){n:ℕ}
  (size:n=Q.natDegree)
  (af:let:Algebra (Laurent Scalar) E:=mRr.mSA
     Basis (Fin n) (Polynomial Scalar) (lCn (k:=Scalar) (E:=E) false))
  (ai:let:Algebra (Laurent Scalar) E:=mRr.mSA
     Basis (Fin n) (Polynomial Scalar) (lCn (k:=Scalar) (E:=E) true))
  (t:ℕ)
  (det:let:Algebra (Laurent Scalar) E:=mRr.mSA
      (lDm af ai).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)):
  t≤(Q.natDegree-1)*v:=by
 subst n
 let:Algebra (Laurent Scalar) E:=mRr.mSA
 obtain⟨d,dd,cap⟩:=mRr.mRu Q v pos width y root mindeg af ai
 rw[det] at dd
 have de:d=-(t:ℤ):=(WithBot.coe_injective dd).symm
 rw[de,neg_neg,←Int.natCast_mul] at cap
 exact_mod_cast cap
theorem mUa
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (b:PowerBasis fAK E)
  (root:aeval b.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (x z:L)(nx:x≠0)(nz:z≠0)
  [IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  (p:ℕ)[CharP L p](small:finrank L (fAO E x z)<p)
  {m:ℕ}(xf:Basis (Fin m) (Polynomial L) (fBj E false x false))
  (xi:Basis (Fin m) (Polynomial L) (fBj E false x true))
  (t:ℕ)(dt:(transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ)):
  t≤(f.degreeOf ordinate-1)*f.degreeOf parameter:=by
 let:FiniteDimensional fAK E:=b.finite
 let:Algebra.IsSeparable fAK E:=fAY.mUc f ir lo hi b root
 let:Algebra (Polynomial Scalar) E:=((algebraMap fAK E).comp (algebraMap (Polynomial Scalar) fAK)).toAlgebra
 let:IsScalarTower (Polynomial Scalar) fAK E:=
  IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=fAK) (A:=E) fun _=>rfl
 have root':aeval b.gen (mJL.toSeed (view f))=0:=by
  rw[aeval_map_algebraMap] at root
  exact root
 have rank:=fAU.fAW.fCb f ir lo b root'
 have dim:b.dim=f.degreeOf ordinate:=b.finrank.symm.trans rank
 let Q:=mJL.toSeed (fDH (view f))
 have deg:Q.natDegree=f.degreeOf ordinate:=
  (mJL.toSeed_degree _).trans ((fDI _).trans (mOd f))
 have pos:0<Q.natDegree:=by rw[deg];omega
 have width (i:ℕ):(Q.coeff i).natDegree≤f.degreeOf parameter:=by
  change ((((fDH (view f)).map (mapRingHom (mJL.incl L))).coeff i)).natDegree≤_
  rw[coeff_map]
  change (((fDH (view f)).coeff i).map (mJL.incl L)).natDegree≤_
  apply natDegree_map_le.trans
  have h:=(fDl.mEg (view f) i).2
  rw[mOe] at h
  change (Bivariate.swap ((view f).coeff i)).natDegree≤f.degreeOf parameter at h
  rw[fDH,coeff_map]
  change (Bivariate.swap ((view f).coeff i)).natDegree≤f.degreeOf parameter
  exact h
 have fr:=mR3 (E:=E) false x z nx nz p small xf xi t dt
 rw[mR1] at fr
 have hroot:=mUi (view f) b.gen root
 let y:=b.gen
 have md:=mUh b
 let:Algebra fAK E:=mUg (E:=E)
 let:Algebra (Laurent Scalar) E:=mRr.mSA
 obtain⟨af,ai,da⟩:=fr
 have mindeg:(minpoly fAK y).natDegree=Q.natDegree:=md.trans (dim.trans deg.symm)
 have cap:=mUj Q (f.degreeOf parameter) pos width y
  hroot mindeg (rank.trans deg.symm) af ai t da
 rwa[deg] at cap
end
end fAU.fDk
end Merged_R6960CollisionMarkedHorizontalHorner
end
noncomputable section
namespace fAU.lB0
open Polynomial Finset K1 a6C lNM
set_option maxHeartbeats 2000000
def embed:K[X] →ₐ[K] FX where
 toRingHom:=(algebraMap (Polynomial L) FX).comp (mapRingHom (algebraMap K L))
 commutes' z:=by
  change algebraMap (Polynomial L) FX ((C z).map (algebraMap K L))=_
  rw[map_C]
  rfl
theorem embed_injective:Function.Injective embed:=
 (IsFractionRing.injective (Polynomial L) FX).comp
  (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
theorem mUo(Q:Seeds)(z:K):
  (kXv p Q).eval (algebraMap K FX z)=lFz z Q:=by
 let t:=dLt z
 have h:(Polynomial.evalRingHom t).comp (kXv (F:=FX) p).toRingHom =
   MvPolynomial.eval ![t,t^p]:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[kXv]
  · intro i
    fin_cases i<;>simp[kXv]
 exact RingHom.congr_fun h Q
private theorem fsO{R:Type} [CommRing R](P:R[X])(h:P.natDegree≤1):
  P=C (P.coeff 0)+C (P.coeff 1)*(Polynomial.X:R[X]):=by
 simpa[Finset.sum_range_succ] using
  (P.as_sum_range_C_mul_X_pow' (n:=2) (by omega))
private theorem mUn{G:Jet}(jg:jetDegree G≤1):
  G.coeff 1=C ((G.coeff 1).coeff 0):=by
 apply eq_C_of_natDegree_eq_zero
 apply Nat.eq_zero_of_le_zero
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro r hr
 by_contra nz
 have h:=(jetDegree_le _ _).mp jg 1 r nz
 omega
theorem mUl{G:Jet}(jg:jetDegree G≤1)(ng:G.natDegree=1)
  {P:K[X]}{z:K}(zero:gbv G z P=0):
  equation embed (kXv p ((G.coeff 1).coeff 0))
   (kXv p ((G.coeff 0).coeff 1))
   (kXv p ((G.coeff 0).coeff 0)) z P 1=0:=by
 have c0:(G.coeff 0).natDegree≤1:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  by_contra nz
  have h:=(jetDegree_le _ _).mp jg 0 r nz
  omega
 unfold gbv at zero
 have hG:=fsO (R:=Equation) G ng.le
 rw[hG,eval₂_add,eval₂_C,eval₂_mul,eval₂_C,eval₂_X] at zero
 change (G.coeff 0).eval₂ (lFz z) (atX P) +
  (G.coeff 1).eval₂ (lFz z) (atX P)*atX P.derivative=0 at zero
 have hc:=fsO (R:=Seeds) (G.coeff 0) c0
 rw[hc,mUn jg,eval₂_add,eval₂_C,eval₂_C,
  eval₂_mul,eval₂_C,eval₂_X] at zero
 simp only[equation,mUo,map_one,mul_one]
 change lFz z ((G.coeff 1).coeff 0)*atX P.derivative +
  lFz z ((G.coeff 0).coeff 1)*atX P+lFz z ((G.coeff 0).coeff 0)=0
 linear_combination zero
def kdS(a d u:ℕ):=max (u+p*u) (lEe 262144 a d (u+p*u))
theorem mUk{a d u:ℕ}(da:d<a)(an:a≤262144)(up:u<p)
  {w:I→K}{s:K→K[X]}{T:Finset K}
  (fam:mEc.Word a d w s T)(label:K→K)(inj:Function.Injective label)
  {G:Jet}(jg:jetDegree G≤1)(ng:G.natDegree=1)(sg:a8L G≤u)
  (zero:∀γ∈T,gbv G (label γ) (s γ)=0):
  T.card≤kdS a d u:=by
 classical
 let view (r i:ℕ):=kXv p ((G.coeff r).coeff i)
 have width (r i:ℕ):(view r i).natDegree≤u+p*u:=
  kXx p u u _ ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans
   ((lPv _ _).mp sg r i)) ((MvPolynomial.degreeOf_le_totalDegree _ 1).trans
    ((lPv _ _).mp sg r i))
 have size:Fintype.card I=262144:=Fintype.card_fin _
 by_cases exists_ref:∃z:K,(view 1 0).eval (algebraMap K FX z)≠0
 · obtain⟨z,hz⟩:=exists_ref
   choose! S sz hit using fam.akt
   have small:d<p:=da.trans_le an |>.trans (by decide)
   have main:=count embed (view 1 0) (view 0 1) (view 0 0) z node w d
    embed_injective ProximityPrize.Benchmark.IRSProfile.domain.injective small hz da
    (by rw[size];exact an) (width 1 0) (width 0 1) (width 0 0)
    T label inj.injOn s fam.distinct S sz hit fam.degree
    (fun γ h=>mUl jg ng (zero γ h))
   rw[size] at main
   exact main.trans (le_max_right _ _)
 · push Not at exists_ref
   have nz:(G.coeff 1).coeff 0≠0:=by
    intro h
    have eq:G.coeff 1=0:=(mUn jg).trans (by rw[h,map_zero])
    have aGe:G.leadingCoeff=0:=by rw[leadingCoeff,ng,eq]
    simp[leadingCoeff_eq_zero.mp aGe] at ng
   have good:view 1 0≠0:=kXz p (by decide) _ nz
    ((MvPolynomial.degreeOf_le_totalDegree _ 0).trans_lt (((lPv _ _).mp sg 1 0).trans_lt up))
   have distinct:Function.Injective (fun γ=>algebraMap K FX (label γ)):=
    (algebraMap K FX).injective.comp inj
   exact(lEk T distinct.injOn good (fun _ _=>exists_ref _)).trans
    ((width 1 0).trans (le_max_left _ _))
end fAU.lB0
end

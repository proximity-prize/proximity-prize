import ProximityPrize.SubmissionLower.LegacyPart246
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178276 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangePure71 -/
namespace fAU.fA2
set_option autoImplicit true
noncomputable section
open Polynomial Finset
open K1 (K I node)
open a6C (L a7X)
open fDl (fDq mEQ mEg)
open mEc (Word)
open scoped Polynomial
open fDl (mEB mEC mED lEk)
private abbrev embed:=algebraMap K L
private theorem u1A(P:fDq)(i:I)(j:ℕ):
  ((fCy P i).coeff j).natDegree≤(mEQ P).natDegree:=by
 rw[fCy,coeff_map,coe_evalRingHom]
 exact(fDl.mEC ..).trans (mEg P j).2
private theorem u1I{P:fDq}{z:L}{S:(Polynomial K)}
  (aqL:fDo P z (a7X S))(i:I):
  ((fCy P i).map (evalRingHom z)).eval (embed (S.eval (node i)))=0:=by
 let x:=embed (node i)
 have commute:(specialize P z).map (evalRingHom x)=(fCy P i).map (evalRingHom z):=by
  apply Polynomial.ext
  intro n
  simp only[specialize,fCy,x,coeff_map,coe_mapRingHom,coe_evalRingHom]
  exact(fDl.mEB (P.coeff n) (embed (node i)) z).symm
 have value:(a7X S).eval x=embed (S.eval (node i)):=by
  rw[a7X,show x=embed (node i) from rfl,Polynomial.eval_map_apply]
 have h:=congrArg (Polynomial.eval x) aqL.root
 have eq:=Polynomial.eval_map_apply (f:=evalRingHom x)
  (p:=specialize P z) (x:=a7X S)
 rw[commute,coe_evalRingHom,value] at eq
 exact eq.trans (h.trans eval_zero)
theorem u1F{w s T}(W:Word 178276 142443 w s T)
  (z:K→ L)(inj:Set.InjOn z (T:Set K))(P:fDq)(irr:Irreducible P)
  (pos:0<P.natDegree)(pure:mJJ w P)
  (marks:∀γ∈T,fDo P (z γ) (a7X (s γ))):
  T.card≤20*(mEQ P).natDegree+1:=by
 classical
 apply mEa.mEw W Dp (Or.inl Dp)
 intro i
 let Q:=fCy P i
 let a:=Q.leadingCoeff
 let g:=Q.eval (C (embed (w i)))
 have cn (j:ℕ):(Q.coeff j).natDegree≤(mEQ P).natDegree:=u1A P i j
 have fits:g.natDegree≤(mEQ P).natDegree:=by
  dsimp only[g]
  rw[eval_eq_sum,Polynomial.sum_def]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  rw[←C_pow]
  exact(natDegree_mul_C_le ..).trans (cn j)
 by_cases nonzero:g≠0
 · left
   apply(fDl.lEk (inj.mono (filter_subset _ _)) g nonzero _).trans fits
   intro γ hγ
   obtain⟨active,hit⟩:=mem_filter.mp hγ
   have hz:=u1I (marks γ active) i
   have eq:=Polynomial.eval_map_apply (f:=evalRingHom (z γ))
    (p:=Q) (x:=C (embed (w i)))
   rw[coe_evalRingHom,eval_C] at eq
   rw[hit] at hz
   exact eq.symm.trans hz
 · right
   have qn:Q≠0:=fDl.mED P irr pos _
   have an:a≠0:=leadingCoeff_ne_zero.mpr qn
   apply(fDl.lEk (inj.mono (filter_subset _ _)) a an _).trans
    (by simpa only[a,coeff_natDegree] using cn Q.natDegree)
   intro γ hγ
   obtain⟨active,am5⟩:=mem_filter.mp hγ
   have hz:=u1I (marks γ active) i
   have aAS:=pure i (not_ne_iff.mp nonzero)
   change Q=C a*(Polynomial.X-C (C (embed (w i))))^P.natDegree at aAS
   change (Q.map (evalRingHom (z γ))).eval (embed ((s γ).eval (node i)))=0 at hz
   rw[aAS,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
    eval_C,coe_evalRingHom,eval_C] at hz
   exact(mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr (embed.injective.ne am5)))
end
end fAU.fA2
/- RangeFactorPrice71 -/
section
def fAU.u1t(e d:ℕ):ℕ:=
 if 12≤e then fAU.mTH.mTQ e d
 else fAU.mT6.mTQ e d
section Z6969Source0430
set_option autoImplicit true
section Merged_R6960MonicChartActual
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
namespace fAU.fAW
noncomputable section
open Polynomial
open a6C (L)
open fA2 (Curve ordinate view mOd height mJS)
open scoped Polynomial Differential
open fAU.fA2 (mKX)
theorem u1q{E:Type*} [Field E][DecidableEq (RatFunc Scalar)]
  [Algebra (RatFunc Scalar) E][Algebra (Polynomial Scalar) E]
  [IsScalarTower (Polynomial Scalar) (RatFunc Scalar) E]
  [Algebra (mJG Scalar) E][IsScalarTower (mJG Scalar) (RatFunc Scalar) E]
  [Algebra.IsSeparable (RatFunc Scalar) E][FiniteDimensional (RatFunc Scalar) E]
  [Differential (Polynomial Scalar)][Differential (mJG Scalar)][Differential E]
  [DifferentialAlgebra (Polynomial Scalar) E][DifferentialAlgebra (mJG Scalar) E]
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (b:PowerBasis (RatFunc Scalar) E)(root:aeval b.gen (mJL.toSeed (view f))=0)
  (x y z:E)(fx:IsIntegral (Polynomial Scalar) x)(iy:IsIntegral (mJG Scalar) y)
  (lEi:y=(algebraMap (RatFunc Scalar) E RatFunc.X)^K1.p*x+z^K1.p):
  x′=0:=by
 let seed:L→+*Scalar:=(algebraMap (Polynomial L) Scalar).comp C
 letI:Infinite Scalar:=Infinite.of_injective seed seed.injective
 letI:CharP Scalar K1.p:=charP_of_injective_ringHom seed.injective K1.p
 let inE:Scalar→+*E:=(algebraMap (RatFunc Scalar) E).comp RatFunc.C
 letI:CharP E K1.p:=charP_of_injective_ringHom inE.injective K1.p
 let P:=mJL.toSeed (view f)
 let e:=f.degreeOf ordinate
 let H:=fAU.u1t e 142443
 have deg:P.natDegree=e:=(mJL.toSeed_degree _).trans (mOd _)
 have e2:2≤P.natDegree:=by omega
 have ep:0<P.natDegree:=by omega
 have pir:Irreducible P:=mJL.toSeed_irreducible
  ((MulEquiv.irreducible_iff view).mpr ir) (by rw[mOd];omega)
 have tame:(P.natDegree:Scalar)≠0:=by
  intro zero
  have dvd:=(CharP.cast_eq_zero_iff Scalar K1.p P.natDegree).mp zero
  exact ep.ne' (Nat.eq_zero_of_dvd_of_lt dvd (deg.symm ▸ hi.trans Dp))
 have ahu (j:ℕ):(P.coeff j).natDegree=((view f).coeff j).natDegree:=by
  unfold P mJL.toSeed
  simp only[coe_mapRingHom,coeff_map,natDegree_map_eq_of_injective (mJL.incl_injective L)]
 have weights (j:ℕ) (jle:j≤P.natDegree):
   (P.coeff j).natDegree+142443*j≤H:=by
  rw[ahu]
  by_cases zero:(view f).coeff j=0
  · rw[zero,natDegree_zero,zero_add,mul_comm 142443]
    unfold H fAU.u1t
    split
    · unfold fAU.mTH.mTQ
      exact Nat.mul_le_mul_right _ (by omega)
    · unfold fAU.mT6.mTQ
      exact Nat.mul_le_mul_right _ (by omega)
  exact(mJS f 142443 j zero).trans bounded
 have Hfit:142443*P.natDegree≤H:=
  (Nat.le_add_left ..).trans (weights _ le_rfl)
 have resBound:(mMG P).natDegree≤mNf P.natDegree H 142443:=by
  have h:=fAU.fA2.mKX P P.natDegree
   H 142443 ep weights
  have eq:=mNg (e:=P.natDegree) (d:=142443) (H:=H) ep Hfit
  exact Nat.le_of_add_le_add_right (h.trans_eq eq.symm)
 have agE:2*mNf P.natDegree H 142443<K1.p:=by
  rw[deg]
  exact(by decide+kernel:∀j:Fin 74,
   2*mNf j.val (fAU.u1t j.val 142443) 142443<K1.p) ⟨e,hi⟩
 have tameA:(P.natDegree:(Polynomial Scalar))≠0:=by
  simpa only[map_natCast] using
   (map_ne_zero_iff (Polynomial.C:Scalar→+*(Polynomial Scalar)) Polynomial.C_injective).mpr tame
 have dp:=dPy P ep tameA
 have der:P.derivative≠0:=by intro zero;rw[zero,natDegree_zero] at dp;omega
 have resNZ:mMG P≠0:=Polynomial.resultant_derivative_ne_zero_of_irreducible P pir der
 have prim:=pir.isPrimitive ep.ne'
 let ι:=algebraMap (Polynomial Scalar) (RatFunc Scalar)
 let Q:=P.map ι
 have iq:Irreducible Q:=prim.irreducible_iff_irreducible_map_fraction_map.mp pir
 have rq:aeval b.gen Q=0:=by rw[aeval_map_algebraMap];exact root
 have dvd:minpoly (RatFunc Scalar) b.gen∣Q:=minpoly.dvd _ _ rq
 have associated:=(minpoly.irreducible b.isIntegral_gen).associated_of_dvd iq dvd
 have size:Q.natDegree=(minpoly (RatFunc Scalar) b.gen).natDegree:=
  le_antisymm (natDegree_le_of_dvd associated.symm.dvd (minpoly.ne_zero b.isIntegral_gen))
   (natDegree_le_of_dvd dvd iq.ne_zero)
 have dimension:P.natDegree=b.dim:=
  (natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial Scalar) (RatFunc Scalar)) P).symm.trans
   (size.trans b.natDegree_minpoly)
 exact mKH b P H 142443 K1.p prim e2 dimension tame weights
  resBound agE resNZ root x y z fx iy lEi
end
end fAU.fAW
end Merged_R6960MonicChartActual
section Merged_R6960MonicChartFrobenius
set_option maxRecDepth 18000
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fAW
noncomputable section
open Polynomial
open a6C (L)
open fA1 (Plane)
open fA2 (Curve ordinate view mOd height)
open scoped Polynomial fAU.fAW
variable{E:Type*} [Field E]
  [Algebra fAK E][Algebra (Polynomial Scalar) E][IsScalarTower (Polynomial Scalar) fAK E]
variable[DecidableEq fAK][Algebra (mJG Scalar) E][IsScalarTower (mJG Scalar) fAK E]
private theorem u1C[FiniteDimensional fAK E][Algebra.IsSeparable fAK E]
  (d:Derivation ℤ fAK fAK)(D:Derivation ℤ E E)
  (share:∀a,D (algebraMap fAK E a)=algebraMap fAK E (d a))
  (on_scalars:∀a:Scalar,∃b:Scalar,d (RatFunc.C a)=RatFunc.C b)
  (on_X:d RatFunc.X=1∨d RatFunc.X=0)
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (b:PowerBasis fAK E)(root:aeval b.gen (mJL.toSeed (view f))=0)
  (x y z:E)(fx:IsIntegral (Polynomial Scalar) x)(iy:IsIntegral (mJG Scalar) y)
  (lEi:y=(algebraMap fAK E RatFunc.X)^K1.p*x+z^K1.p):D x=0:=by
 obtain⟨df,hf⟩:=mLm d on_scalars on_X
 obtain⟨di,hi'⟩:=mLM d on_scalars on_X
 let:Differential E:=⟨D⟩
 let:Differential (Polynomial Scalar):=⟨df⟩
 let:Differential (mJG Scalar):=⟨di⟩
 let:DifferentialAlgebra (Polynomial Scalar) E:=⟨fun a=>by
  change D (algebraMap (Polynomial Scalar) E a)=algebraMap (Polynomial Scalar) E (df a)
  rw[IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK E,share,hf]
  exact(IsScalarTower.algebraMap_apply (Polynomial Scalar) fAK E (df a)).symm⟩
 let:DifferentialAlgebra (mJG Scalar) E:=⟨fun a=>by
  change D (algebraMap (mJG Scalar) E a)=algebraMap (mJG Scalar) E (di a)
  rw[IsScalarTower.algebraMap_apply (mJG Scalar) fAK E,share,hi']
  exact(IsScalarTower.algebraMap_apply (mJG Scalar) fAK E (di a)).symm⟩
 exact u1q f ir lo hi bounded b root x y z fx iy lEi
theorem u1p
  (f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (b:PowerBasis fAK E)(root:aeval b.gen (mJL.toSeed (view f))=0)
  (x y z:E)(fx:IsIntegral (Polynomial Scalar) x)(iy:IsIntegral (mJG Scalar) y)
  (lEi:y=(algebraMap fAK E RatFunc.X)^K1.p*x+z^K1.p):
  ∃w:E,w^K1.p=x:=by
 let:IsFractionRing (Plane L) fAK:=mMN
 let:FiniteDimensional fAK E:=b.finite
 let incl:L→+*fAK:=RatFunc.C.comp ((algebraMap (Polynomial L) Scalar).comp C)
 let:Fact K1.p.Prime:=⟨KoalaBear.is_prime⟩
 let:CharP E K1.p:=charP_of_injective_ringHom ((algebraMap fAK E).comp incl).injective K1.p
 have small:Module.finrank fAK E<K1.p:=by
  rw[fCb f ir lo b root]
  exact hi.trans (by decide+kernel)
 have:Algebra.IsSeparable fAK E:=by
  constructor
  intro a
  have integ:IsIntegral fAK a:=Algebra.IsIntegral.isIntegral a
  let:CharP fAK K1.p:=charP_of_injective_ringHom incl.injective K1.p
  exact(separable_iff_derivative_ne_zero (minpoly.irreducible integ)).mpr
   (fDl.mEn K1.p _ (minpoly.natDegree_pos integ)
    ((minpoly.natDegree_le a).trans_lt small))
 have:Algebra.FormallyEtale fAK E:=Algebra.FormallyEtale.of_isSeparable fAK E
 obtain⟨dx,dz,hx,hz,xx,zx,xs,zs⟩:=mJ5
 obtain⟨Dx,ex⟩:=mJx.extend (B:=E) dx
 obtain⟨Dz,ez⟩:=mJx.extend (B:=E) dz
 exact fA1.mNn K1.p dx dz Dx Dz hx hz ex ez small x
  (u1C dx Dx ex xs (Or.inl xx) f ir lo hi bounded b root x y z fx iy lEi)
  (u1C dz Dz ez zs (Or.inr zx) f ir lo hi bounded b root x y z fx iy lEi)
end
end fAU.fAW
end Merged_R6960MonicChartFrobenius
section Merged_R6960MonicFourChartDescent
set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fAZ
noncomputable section
open Polynomial
open a6C (L)
open fAW (fAK Scalar mJG)
open fAN (Chart)
open fA2 (Curve ordinate view height)
open scoped Polynomial
variable{E:Type*} [Field E][Algebra fAK E]
theorem u1w(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (a b:ℕ)(ha:0<a)(u:Chart→E)(c:E)
  (h:mJB (a*K1.p) (b*K1.p) (fun s=>u s^K1.p) c):
  ∃d:E,d^K1.p=c∧mJB a b u d:=by
 classical
 let:Algebra (Polynomial Scalar) E:=((algebraMap fAK E).comp (algebraMap (Polynomial Scalar) fAK)).toAlgebra
 let:IsScalarTower (Polynomial Scalar) fAK E:=
  IsScalarTower.of_algebraMap_eq (R:=(Polynomial Scalar)) (S:=fAK) (A:=E) fun _=>rfl
 let:Algebra (mJG Scalar) E:=
  ((algebraMap fAK E).comp (algebraMap (mJG Scalar) fAK)).toAlgebra
 let:IsScalarTower (mJG Scalar) fAK E:=
  IsScalarTower.of_algebraMap_eq (R:=mJG Scalar) (S:=fAK) (A:=E) fun _=>rfl
 let p:=K1.p
 let:Fact p.Prime:=⟨KoalaBear.is_prime⟩
 let:CharP E p:=charP_of_injective_ringHom ((algebraMap fAK E).comp constants).injective p
 let Fr:=frobenius E p
 have subpow (r s:E):(r-s)^p=r^p-s^p:=map_sub Fr r s
 let Xval:=algebraMap fAK E RatFunc.X
 have Xnz:Xval≠0:=
  (map_ne_zero_iff _ (algebraMap fAK E).injective).mpr RatFunc.X_ne_zero
 let x:=u (false,false)^p-c
 let y:=Xval^p*(u (true,false)^p-c)
 have finite:IsIntegral (Polynomial Scalar) x:=by
  apply mLY (false,false) (IsFractionRing.injective _ _) mLn
  simpa only[frame,Bool.false_eq_true,ite_false,one_pow,one_mul,map_one] using h (false,false)
 have infinity_high:IsIntegral (mJG Scalar) (Xval^(a*p)*(u (true,false)^p-c)):=by
  apply mLY (true,false)
   (ValuationSubring.algebraMap_injective _ fAK) mLO
  simpa only[frame,ite_true,Bool.false_eq_true,ite_false,one_pow,mul_one,map_pow] using h (true,false)
 have inv_coord:IsIntegral (mJG Scalar) (Xval⁻¹):=by
  let t:=fAW.mLR Scalar (Polynomial.X (R:=Scalar))
  have integral:IsIntegral (mJG Scalar) (algebraMap (mJG Scalar) E t):=isIntegral_algebraMap
  rw[IsScalarTower.algebraMap_apply (mJG Scalar) fAK E] at integral
  change IsIntegral (mJG Scalar) (algebraMap fAK E ((t:mJG Scalar):fAK)) at integral
  rwa[fAW.mMd,map_inv₀] at integral
 have cancel:(Xval⁻¹)^((a-1)*p)*Xval^(a*p)=Xval^p:=by
  have split:(a-1)*p+p=a*p:=calc
   _=(a-1)*p+1*p:=by rw[Nat.one_mul]
   _=a*p:=by rw[←Nat.add_mul,Nat.sub_add_cancel ha]
  rw[←split,pow_add,←mul_assoc,←mul_pow,inv_mul_cancel₀ Xnz,one_pow,one_mul]
 have infinity:IsIntegral (mJG Scalar) y:=by
  have m:=(inv_coord.pow ((a-1)*p)).mul infinity_high
  rwa[←mul_assoc,cancel] at m
 have lEi:y=Xval^p*x+(Xval*(u (true,false)-u (false,false)))^p:=by
  rw[mul_pow,subpow]
  dsimp only[x,y]
  ring
 have root_in_tower:aeval basis.gen (mJL.toSeed (view f))=0:=by
  rw[aeval_map_algebraMap] at root
  exact root
 obtain⟨w,hw⟩:=fAW.u1p f ir lo hi bounded basis root_in_tower
  x y (Xval*(u (true,false)-u (false,false))) finite infinity lEi
 let d:=u (false,false)-w
 have dp:d^p=c:=by
  rw[show d=u (false,false)-w from rfl,subpow,hw]
  dsimp only[x]
  ring
 refine⟨d,dp,?_⟩
 intro s
 apply IsIntegral.of_pow KoalaBear.is_prime.pos (n:=p)
 rw[mul_pow,subpow,dp,←map_pow,←mLz]
 exact h s
theorem u1v(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (a b:ℕ)(ha:0<a)(u:Chart→E)(n:ℕ)(c:E)
  (h:mJB (a*K1.p^n) (b*K1.p^n) (fun s=>u s^(K1.p^n)) c):
  ∃d:E,d^(K1.p^n)=c∧mJB a b u d:=by
 induction n generalizing c with
 | zero=>exact⟨c,by simp,by simpa using h⟩
 | succ n ih=>
  have next:mJB ((a*K1.p^n)*K1.p) ((b*K1.p^n)*K1.p)
    (fun s=>(u s^(K1.p^n))^K1.p) c:=by
   rw[pow_succ K1.p n,←Nat.mul_assoc,←Nat.mul_assoc] at h
   have powers:(fun s:Chart=>u s^(K1.p^n*K1.p)) =
     (fun s=>(u s^(K1.p^n))^K1.p):=funext fun s=>pow_mul (u s) _ _
   rwa[powers] at h
  obtain⟨v,hv,hv'⟩:=u1w f ir lo hi bounded basis root (a*K1.p^n) (b*K1.p^n)
   (Nat.mul_pos ha (pow_pos KoalaBear.is_prime.pos _)) (fun s=>u s^(K1.p^n)) c next
  obtain⟨d,hd,hd'⟩:=ih v hv'
  exact⟨d,by rw[pow_succ K1.p n,pow_mul,hd,hv],hd'⟩
end
end fAU.fAZ
end Merged_R6960MonicFourChartDescent
end Z6969Source0430
section Z6969Source0431
set_option autoImplicit true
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
variable{E:Type*} [Field E][Algebra fAK E]
theorem u1u(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (a b:ℕ)(ha:0<a)(hb:0<b)(u:Chart→E)(compatible:Compatible a b u):
  ∃c:E,mJB a b u c:=by
 obtain⟨H,high⟩:=mUf f ir lo (by omega) basis root
 have aaS:H<K1.p^H:=Nat.lt_pow_self KoalaBear.is_prime.one_lt
 have above {d:ℕ} (pos:0<d):H<d*K1.p^H:=
  aaS.trans_le (Nat.le_mul_of_pos_left _ pos)
 obtain⟨c,hc⟩:=high _ _ (above ha) (above hb) _ (mKJ a b u compatible H)
 obtain⟨d,_,hd⟩:=u1v f ir lo hi bounded basis root a b ha u H c hc
 exact⟨d,hd⟩
theorem u1J(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (a b:ℕ)(ha:0<a)(hb:0<b)(g:Chart→Chart→E)
  (add:∀s t r,g s t+g t r=g s r)
  (regular:∀s t,IsIntegral (fAX.fBZ s t)
   (algebraMap fAK E (frame a b s)*g s t)):
  ∃w:Chart→E,(∀s,IsIntegral (fBf s) (algebraMap fAK E (frame a b s)*w s)) ∧
   ∀s t,g s t=w s-w t:=by
 let u (s:Chart):=g s (false,false)
 have diff (s t):u s-u t=g s t:=sub_eq_of_eq_add (add s t (false,false)).symm
 obtain⟨c,hc⟩:=u1u f ir lo hi bounded basis root a b ha hb u
  (fun s t=>by rw[diff];exact regular s t)
 exact⟨fun s=>u s-c,hc,fun s t=>by rw[←diff];ring⟩
end fAU.mT7
end
end Merged_R6960RetainedChartGluing
section Merged_R6960RetainedLineRestriction
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fA4
open fAZ fAN fAW mT7
open mJy (mLx)
open fAX (fBZ)
open fAY (fB1 fB4)
open fA2 (Curve ordinate view height)
open Polynomial
open a6C (L)
private theorem u1z(x z:L):lines x z≠0:=by
 let m:=fB1 (false,false)
 have a:(Polynomial.X (R:=(Polynomial L)))-C (C x)≠0:=X_sub_C_ne_zero _
 have b:(C (Polynomial.X (R:=L)):(Polynomial (Polynomial L)))-C (C z)≠0:=by
  rw[←map_sub];exact C_ne_zero.mpr (X_sub_C_ne_zero _)
 have good:=(map_ne_zero_iff m (fB4 _)).mpr (mul_ne_zero a b)
 simpa only[m,map_mul,map_sub,fAY.fB3,fAY.fB5,
  fAY.fB2,fBh,Bool.false_eq_true,ite_false,lines] using good
variable{E:Type*} [Field E][Algebra fAK E]
theorem u1L(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (x z:L)(g:Chart→Chart→E)(add:∀s t r,g s t+g t r=g s r)
  (v:Chart→E)(localV:∀s,IsIntegral (fBf s) (v s))
  (restricted:∀s t, ∃r:E,IsIntegral (fBZ s t) r ∧
   g s t-(v s-v t)=algebraMap fAK E (lines x z/frame 1 1 s)*r):
  ∃w:Chart→E,(∀s,IsIntegral (fBf s) (w s))∧ ∀s t,g s t=w s-w t:=by
 let ι:=algebraMap fAK E
 let P:=ι (lines x z)
 have pn:P≠0:=(map_ne_zero_iff ι ι.injective).mpr (u1z x z)
 let h (s t:Chart):=(g s t-(v s-v t))/P
 have coc (s t r):h s t+h t r=h s r:=by
  dsimp[h]
  rw[←add_div]
  congr 1
  linear_combination add s t r
 have twist (s t):IsIntegral (fBZ s t) (ι (frame 1 1 s)*h s t):=by
  obtain⟨r,hr,eq⟩:=restricted s t
  have nz:=(map_ne_zero_iff ι ι.injective).mpr (mLx 1 1 s)
  have recover:ι (frame 1 1 s)*h s t=r:=by
   dsimp only[h];rw[eq,map_div₀]
   change ι (frame 1 1 s)*(P/ι (frame 1 1 s)*r/P)=r
   field_simp
  rwa[recover]
 obtain⟨w,localW,diff⟩:=u1J f ir lo hi bounded basis root 1 1 Dp Dp h coc twist
 refine⟨fun s=>v s+P*w s,fun s=>(localV s).add ?_,fun s t=>?_⟩
 · have integral:IsIntegral (fBf s) (ι (lines x z/frame 1 1 s)):=
    isIntegral_algebraMap (x:=(⟨_,mMb x z s⟩:fBf s))
   have eq:ι (lines x z/frame 1 1 s)*(ι (frame 1 1 s)*w s)=P*w s:=by
    rw[map_div₀,←mul_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff ι ι.injective).mpr (mLx _ _ _))]
   exact eq ▸ integral.mul (localW s)
 · have eq:=(div_eq_iff pn).mp (diff s t)
   linear_combination eq
end fAU.fA4
end
end Merged_R6960RetainedLineRestriction
section Merged_R6960RetainedPairedResidues
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace fAU.fA6
open fAW (fAK)
open a6C (L)
open fAZ fAN fAX fAM Polynomial
open fA2 (Curve ordinate view height)
open scoped Polynomial
variable{E:Type*} [Field E][Algebra fAK E]
local notation "ι" => algebraMap fAK E
private theorem u1r(s:Chart)(x:L):algebraMap (fBf s) E (fCp s x) =
  ι (divisor false x)/ι (localFrame s false):=by
 change ι ((fCp s x):fAK)=_
 rw[fCq,map_div₀]
private theorem u1s(s:Chart)(z:L):algebraMap (fBf s) E (fCr s z) =
  ι (divisor true z)/ι (localFrame s true):=by
 change ι ((fCr s z):fAK)=_
 rw[fCs,map_div₀]
private theorem glue(s:Chart)(x z:L)(nx:x≠0)(nz:z≠0)(u v:E)
  (hu:IsIntegral (fBf s) u)(hv:IsIntegral (fBf s) v)(h:fAV x z u v):
  ∃y:E,IsIntegral (fBf s) y∧Congruent false x u y∧Congruent true z v y:=by
 obtain⟨a,b,ia,ib,eq⟩:=h
 have fn (j:Bool):(ι (localFrame s j):E)≠0:=
  (map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s j)
 have m:=fC4 s x z nx nz u v hu hv ⟨ι (localFrame s false)*a,ι (localFrame s true)*b,
  (fBD s false).1.mul ia,(fBD s true).1.mul ib,by
   rw[u1r,u1s,eq];field_simp [fn]⟩
 obtain⟨y,a',b',hy,ia',ib',dx,dz⟩:=m
 refine⟨y,hy,⟨ι ((localFrame s false)⁻¹)*a',
  (fBD s false).2.mul (fBV (fBg s) ia'),?_⟩,Congruent.symm
   ⟨ι ((localFrame s true)⁻¹)*b',(fBD s true).2.mul (fBV (fBg s) ib'),?_⟩⟩
 · rw[dx,u1r,map_inv₀,div_eq_mul_inv,mul_assoc]
 · rw[dz,u1s,map_inv₀,div_eq_mul_inv,mul_assoc]
private theorem u1D[FiniteDimensional fAK E]
  (s t:Chart)(x z:L)(nx:x≠0)(nz:z≠0)(v:E)
  (reg:IsIntegral (fBZ s t) v)(vx:Congruent false x v 0)(vz:Congruent true z v 0):
  ∃r:E,IsIntegral (fBZ s t) r ∧
   v=ι (fA4.lines x z/frame 1 1 s)*r:=by
 obtain⟨a,ia,ea⟩:=vx;obtain⟨b,ib,eb⟩:=vz
 rw[sub_zero] at ea eb
 let Xv:=ι (divisor false x)
 let Zv:=ι (divisor true z)
 let P:=ι (localFrame s false)
 let Q:=ι (localFrame s true)
 have mne (p:fAK) (pn:p≠0):(ι p:E)≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr pn
 have xn:Xv≠0:=mne _ (fBw false x)
 have zn:Zv≠0:=mne _ (fBw true z)
 have pn:P≠0:=mne _ (fBO s false)
 have qn:Q≠0:=mne _ (fBO s true)
 let r:=P*Q*v/(Xv*Zv)
 have xeq:algebraMap (fBf s) E (fCp s x)*r=Q*b:=by
  rw[u1r];change Xv/P*(P*Q*v/(Xv*Zv))=Q*b
  change v=Zv*b at eb
  rw[eb];field_simp
 have zeq:algebraMap (fBf s) E (fCr s z)*r=P*a:=by
  rw[u1s];change Zv/Q*(P*Q*v/(Xv*Zv))=P*a
  change v=Xv*a at ea
  rw[ea];field_simp
 have both:algebraMap (fBf s) E (fCp s x*fCr s z)*r=v:=by
  rw[map_mul,u1r,u1s];change Xv/P*(Zv/Q)*(P*Q*v/(Xv*Zv))=v
  field_simp
 refine⟨r,mKb s t x z nx nz r (both ▸ reg)
  (xeq ▸ (fBD s true).1.mul ib) (zeq ▸ (fBD s false).1.mul ia),?_⟩
 have e:frame 1 1 s=localFrame s false*localFrame s true:=by simp[frame,localFrame,fBc,coordinate]
 rw[e,map_div₀,map_mul]
 rw[fA4.lines,map_mul]
 change v=(Xv*Zv)/(P*Q)*(P*Q*v/(Xv*Zv))
 field_simp
private theorem u1y (j : Bool) (c:L) (nc:c≠0) (u:Chart→E) (v:Bool→E)
    (reg : ∀ s t, IsIntegral (fBZ s t) (u s-u t)) (data : fAQ j c u v) (s:Chart) :
    ∃ w:E,IsIntegral (fBf s) w ∧ Congruent j c (u s-(u (false,false)-v false)) w := by
  let bit:=fBc s (!j)
  let t:=reference j bit
  have parallel : fBc s (!j)=fBc t (!j) := by cases j <;> simp [bit,t,reference,fBc]
  have r := (reg s t).add (fBV (fEe s t) (data.1 bit))
  obtain ⟨w,hw,cw⟩:=fBN j c nc s t parallel (u s-u t+v bit) r
  refine ⟨w,hw,Congruent.trans ?_ cw⟩
  have shared : Congruent j c (u (false,false)-u t) (v false-v bit) := by
    cases h:bit with
    | false => have t0:t=(false,false) := by cases j <;> simp [t,h,reference]
               rw [t0,sub_self,sub_self]; exact Congruent.refl j c 0
    | true => simpa only [t,h] using data.2
  obtain ⟨d,id,eq⟩:=shared.symm
  exact ⟨d,id,by rw [←eq]; abel⟩
theorem u1K(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial fAW.Scalar) fAK))=0)
  (x z:L)(nx:x≠0)(nz:z≠0)(u:Chart→E)
  (reg:∀s t,IsIntegral (fBZ s t) (u s-u t))(v w:Bool→E)
  (dv:fAQ false x u v)(dw:fAQ true z u w)(joined:fAV x z (v false) (w false)):
  ∃c:E,mJB 0 0 u c:=by
 let:FiniteDimensional fAK E:=basis.finite
 choose a ia ca using u1y false x nx u v reg dv
 choose b ib cb using u1y true z nz u w reg dw
 obtain⟨h₁,h₂,ih₁,ih₂,joint⟩:=joined
 have m (s:Chart):fAV x z (a s) (b s):=by
  obtain⟨p,ip,ep⟩:=ca s
  obtain⟨q,iq,eq⟩:=cb s
  refine⟨h₁-p,h₂+q,ih₁.sub ip,ih₂.add iq,?_⟩
  rw[mul_sub,mul_add]
  linear_combination joint-ep+eq
 choose l il ax az using fun s=>glue s x z nx nz (a s) (b s) (ia s) (ib s) (m s)
 have residual (s t:Chart) (j:Bool) (d:L) (y:E) (lift:∀i,Congruent j d (u i-y) (l i)):
   Congruent j d ((u s-u t)-(l s-l t)) 0:=by
  obtain⟨r,hr,eq⟩:=(lift s).sub (lift t)
  refine⟨r,hr,?_⟩
  rw[sub_zero,←eq];abel
 have restriction (s t:Chart):=u1D s t x z nx nz ((u s-u t)-(l s-l t))
  ((reg s t).sub ((fBV (fBK _ (edge s t)) (il s)).sub (fBV (fEe s t) (il t))))
  (residual s t _ _ _ (fun i=>(ca i).trans (ax i))) (residual s t _ _ _ (fun i=>(cb i).trans (az i)))
 obtain⟨p,ip,eq⟩:=fA4.u1L f ir lo hi bounded basis root x z
  (fun s t=>u s-u t) (fun _ _ _=>by abel) l il restriction
 refine⟨u (false,false)-p (false,false),fun s=>?_⟩
 have id:u s-(u (false,false)-p (false,false))=p s:=by linear_combination eq s (false,false)
 simpa[id,frame] using ip s
end fAU.fA6
end
end Merged_R6960RetainedPairedResidues
section Merged_R6960RetainedSurfaceClass
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fA7
open fAN (Chart)
open a6C (L)
open fAW (fAK)
open fAZ fAX fA6 fAM
open Module Submodule LinearMap Polynomial
open scoped Polynomial fAU.fAX
variable(E:Type)[Field E][Algebra fAK E]
open scoped fAU.fA7
private theorem aS0 (x z:L) (u:fB8 E) : fB9 E x z u=0 ↔
    ∃ v:Bool→Tor E, ∃ w:Bool→Tor E,
      (∀ b,IsIntegral (fBf (reference false b)) (v b:E)) ∧
      (∀ b,IsIntegral (fBf (reference true b)) (w b:E)) ∧
      red E false x (u.1 (false,false)-u.1 (reference false true))=red E false x (v false-v true) ∧
      red E true z (u.1 (false,false)-u.1 (reference true true))=red E true z (w false-w true) ∧
      (Ideal.Quotient.mk (fBd E false x⊔fBd E true z)) (v false) =
        Ideal.Quotient.mk _ (w false) := by
  rw [show fB9 E x z u=0 ↔ _ from Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,eq,edge⟩
    obtain ⟨v0,iv0,h0⟩:=a.property
    obtain ⟨v1,iv1,h1⟩:=b.property
    obtain ⟨w0,iw0,g0⟩:=c.property
    obtain ⟨w1,iw1,g1⟩:=d.property
    let v (i:Bool):Tor E:=if i then v1 else v0
    let w (i:Bool):Tor E:=if i then w1 else w0
    refine ⟨v,w,(fun i=>by cases i <;> first | exact iv0 | exact iv1),
      (fun i=>by cases i <;> first | exact iw0 | exact iw1),?_,?_,?_⟩
    · change _=red E false x (v0-v1)
      rw [map_sub (red E false x) v0 v1,h0,h1]
      have e:= (congrArg Prod.fst edge).symm
      change red E false x (u.1 (false,false)-u.1 (reference false true))=a.1+ -b.1 at e
      simpa only [sub_eq_add_neg] using e
    · change _=red E true z (w0-w1)
      rw [map_sub (red E true z) w0 w1,g0,g1]
      have e:= (congrArg Prod.snd edge).symm
      change red E true z (u.1 (false,false)-u.1 (reference true true))=c.1+ -d.1 at e
      simpa only [sub_eq_add_neg] using e
    · change fBu E x z a.1+ -(fBv E x z c.1)=0 at eq
      rw [←h0,←g0] at eq
      change (Ideal.Quotient.mk _ v0)+ -(Ideal.Quotient.mk _ w0)=0 at eq
      rw [←sub_eq_add_neg] at eq
      exact sub_eq_zero.mp eq
  · rintro ⟨v,w,iv,iw,ex,ez,node⟩
    let a (i:Bool): fBj E false x i:=⟨_,⟨v i,iv i,rfl⟩⟩
    let b (i:Bool): fBj E true z i:=⟨_,⟨w i,iw i,rfl⟩⟩
    refine ⟨((a false,a true),(b false,b true)),?_,?_⟩
    · change Ideal.Quotient.mk _ (v false)+ -Ideal.Quotient.mk _ (w false)=0
      rw [node,add_neg_cancel]
    · apply Prod.ext
      · change red E false x (v false)+ -(red E false x (v true))=_
        rw [←sub_eq_add_neg,←map_sub]; exact ex.symm
      · change red E true z (w false)+ -(red E true z (w true))=_
        rw [←sub_eq_add_neg,←map_sub]; exact ez.symm
private theorem matched_of_eq(x z:L)(a b:Tor E)
  (eq:Ideal.Quotient.mk (fBd E false x⊔fBd E true z) a=Ideal.Quotient.mk _ b):
  fAV x z (a:E) (b:E):=by
 obtain⟨u,hu,v,hv,l⟩:=Submodule.mem_sup.mp (Ideal.Quotient.eq.mp eq)
 obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp hu
 obtain⟨t,rfl⟩:=Ideal.mem_span_singleton.mp hv
 exact⟨r,t,r.property,t.property,congrArg Subtype.val l.symm⟩
open fA2 (Curve ordinate view height)
theorem u1H(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)
  (hi:f.degreeOf ordinate<74)(bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial fAW.Scalar) fAK))=0)
  (x z:L)(nx:x≠0)(nz:z≠0):
  (fB9 E x z).ker=coboundaries E:=by
  ext u
  change fB9 E x z u=0↔ ∃c:E,∀s,IsIntegral (fBf s) ((u.1 s:E)-c)
  rw[aS0]
  constructor
  · rintro ⟨v,w,iv,iw,ex,ez,node⟩
    have r:=u1K f ir lo hi bounded basis root x z nx nz
     (fun s=>(u.1 s:E)) u.property (fun b=>(v b:E)) (fun b=>(w b:E))
     ⟨iv,fBq E false x _ _ ex⟩ ⟨iw,fBq E true z _ _ ez⟩
     (matched_of_eq E x z _ _ node)
    obtain⟨c,hc⟩:=r
    exact⟨c,fun s=>by simpa[frame] using hc s⟩
  · rintro ⟨c,hc⟩
    have ic:IsIntegral fCk c:=by
     have ii:=(u.1 (false,false)).property.sub (fBV (fBg (false,false)) (hc (false,false)))
     simpa only[sub_sub_cancel] using ii
    let ct:Tor E:=⟨c,ic⟩
    let v (j b:Bool):Tor E:=u.1 (reference j b)-ct
    have start (j:Bool):reference j false=(false,false):=by cases j<;>rfl
    refine⟨v false,v true,(fun b=>hc _),(fun b=>hc _),?_,?_,?_⟩
    · apply congrArg (red E false x);simp only[v,start];abel
    · apply congrArg (red E true z);simp only[v,start];abel
    · rfl
end fAU.fA7
end
end Merged_R6960RetainedSurfaceClass
end Z6969Source0431
section Z6969Source0432
set_option autoImplicit true
section Merged_R6960RetainedTwistedBudget
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fD7
open a6C (L)
open fAN (Chart)
open fAW (fAK)
open fAZ fAX fA6 fAM fA7
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial fAU.fA7
open fAU.fA7 (fBl fBq)
variable(E:Type)[Field E][Algebra fAK E]
local notation "ι" => algebraMap fAK E
open fA2 (Curve ordinate view height)
theorem u1x(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)(basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial fAW.Scalar) fAK))=0)
  (x z:L)(nx:x≠0)(nz:z≠0)[FiniteDimensional L (aHA E x z)]{b:ℕ}
  (size:finrank L (aHA E x z)≤b):ajS E 0 b:=by
 have aDZ:fEf E 0=fB8 E:=by
  ext u;change (∀s t,Over s t 0 _ )↔_
  simp only[Over,pow_zero,one_mul];rfl
 let e:=LinearEquiv.ofEq _ _ aDZ
 let f₀:=(fB9 E x z).comp e.toLinearMap
 apply fD6.fEj f₀ _ _ size
 ext u
 change e u∈(fB9 E x z).ker↔ ∃c:E,∀s,Regular s 0 ((u.1 s:E)-c)
 rw[u1H E f ir lo hi bounded basis root x z nx nz]
 simp only[Regular,pow_zero,one_mul];rfl
theorem u1o(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)(basis:PowerBasis fAK E)
  (root:aeval basis.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial fAW.Scalar) fAK))=0):
  ∃(x z:L) (nx:x≠0) (nz:z≠0) (m n s t:ℕ),
   ∃(xf:Basis (Fin m) (Polynomial L) (fBj E false x false)) (xi:Basis (Fin m) (Polynomial L) (fBj E false x true))
    (zf:Basis (Fin n) (Polynomial L) (fBj E true z false))(zi:Basis (Fin n) (Polynomial L) (fBj E true z true)),
    (transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ) ∧
    (transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ) ∧
    Nonempty (Basis (Fin (f.degreeOf ordinate)) L (fAO E x z))∧IsReduced (fAO E x z) ∧
    ∀i:ℕ,ajS E i (s+(i+1)*t):=by
 have:FiniteDimensional fAK E:=basis.finite
 have:Algebra.IsSeparable fAK E:=fAY.mUc f ir lo (by omega) basis root
 obtain⟨x,z,nx,nz,⟨B⟩,red⟩:=mT8 E f ir lo (by omega) basis root
 have:FiniteDimensional L (fAO E x z):=Module.Finite.of_basis B
 obtain⟨m,⟨xf⟩,⟨xi⟩⟩:=fC7 E false x nx
 obtain⟨n,⟨zf⟩,⟨zi⟩⟩:=fC7 E true z nz
 obtain⟨finite,s,t,dt,ds,base⟩:=fDc E x z nx nz xf xi zf zi
 obtain⟨fg,fo,d,ed,index⟩:=fC6 E false x nx xf xi
 have de:d= -(t:ℤ):=WithBot.coe_injective (ed.symm.trans dt)
 have:FiniteDimensional L (fAS E false (fCx false x z)):=fg
 have kdP:=fCX E false x z nx nz xf
 have eRank:=LinearMap.finrank_le_finrank_of_injective kdP
 change finrank L (fAS E false x)≤finrank L (fAO E x z) at eRank
 have mrank:=fDa E false x z nx nz xf
 have line:finrank L (fAT E false x)≤t:=by omega
 refine⟨x,z,nx,nz,m,n,s,t,xf,xi,zf,zi,dt,ds,⟨B⟩,red,fun i=>?_⟩
 induction i with
 | zero=>simpa only[zero_add,one_mul] using u1x E f ir lo hi bounded basis root x z nx nz base
 | succ i ih=>
  simpa only[Nat.succ_eq_add_one,Nat.add_mul,one_mul,Nat.add_assoc] using asC E i x nx ih line
end fAU.fD7
end
end Merged_R6960RetainedTwistedBudget
section Merged_R6960MarkedVerticalProfile
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13532
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fA2 (Curve ordinate view mOd height)
open fA6 fA7 fDk Polynomial fAR Algebra Module Submodule mRr
open scoped Polynomial BigOperators fAU.fDn fAU.mRr fAU.fA7
local instance u1E:DecidableEq fAK:=Classical.decEq _
variable{E:Type} [Field E][Algebra fAK E][FiniteDimensional fAK E][Algebra.IsSeparable fAK E]
theorem u1M(f:Curve (Polynomial L))(ir:Irreducible f)(lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)(nonlin:¬mJL.mJE (view f))
  (b:PowerBasis fAK E)(dim:b.dim=(view f).natDegree)
  (root:aeval b.gen ((mJL.toSeed (view f)).map (algebraMap (Polynomial Scalar) fAK))=0)
  (x z:L)(nx:x≠0)(nz:z≠0)[IsReduced (fAO E x z)][FiniteDimensional L (fAO E x z)]
  (small:finrank L (fAO E x z)<K1.p){n:ℕ}
  (zf:Basis (Fin n) (Polynomial L) (fBj E true z false))(zi:Basis (Fin n) (Polynomial L) (fBj E true z true))
  (s:ℕ)(measure:(transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ)):
  0<s∧2*s<K1.p∧ ∀(U:Finset L)(m:ℕ)(v:Fin m→E),(∀j,aga E (s-1) U (v j)) →
   finrank Scalar (span Scalar (Set.range v))+s≤(view f).natDegree*s:=by
 classical
 let Q:=mJL.toSeed (view f)
 have e0:Q.natDegree=(view f).natDegree:=mJL.toSeed_degree _
 have e1:(view f).natDegree=f.degreeOf ordinate:=mOd f
 have rank:finrank fAK E=(view f).natDegree:=b.finrank.trans dim
 have gen:=mR3 (E:=E) true x z nx nz K1.p small zf zi s measure
 dsimp only at gen
 rw[mR2] at gen
 obtain⟨F,I,det⟩:=gen
 have positive:0<s:=by
  by_contra! h
  have zd:s=0:=by omega
  rw[zd,Nat.cast_zero,neg_zero,WithBot.coe_zero] at det
  obtain⟨w,ind,integ⟩:=mRG F I det
  have pos:0<finrank fAK E:=Module.finrank_pos
  letI:Nonempty (Fin (finrank fAK E)):=⟨⟨0,pos⟩⟩
  exact nonlin (mRt (view f) ((MulEquiv.irreducible_iff view).mpr ir)
   (by omega) b root w ind (Fintype.card_fin _) integ)
 have width (j:ℕ):(Q.coeff j).natDegree≤fAU.u1t (f.degreeOf ordinate) 142443:=by
  have d:(Q.coeff j).natDegree=((view f).coeff j).natDegree:=by
   simp only[Q,mJL.toSeed,Polynomial.coe_mapRingHom,coeff_map,natDegree_map_eq_of_injective (mJL.incl_injective L)]
  rw[d]
  by_cases z:(view f).coeff j=0
  · rw[z,natDegree_zero];omega
  · exact(Nat.le_add_right _ _).trans ((fA2.mJS f 142443 j z).trans bounded)
 have hr (n':ℕ) (eq:n'=Q.natDegree)
   (F':Basis (Fin n') (Polynomial Scalar) (lCn (k:=Scalar) (E:=E) false))
   (I':Basis (Fin n') (Polynomial Scalar) (lCn (k:=Scalar) (E:=E) true))
   (dd:(lDm F' I').det.degree=((-(s:ℤ):ℤ):WithBot ℤ)):
   s≤(Q.natDegree-1)*fAU.u1t (f.degreeOf ordinate) 142443:=by
  subst n'
  obtain⟨d,dg,db⟩:=mRu Q _ (by omega) width b.gen root
   (b.natDegree_minpoly.trans (dim.trans e0.symm)) F' I'
  have eq:d= -(s:ℤ):=WithBot.coe_injective (dg.symm.trans dd)
  rw[eq,neg_neg] at db
  exact_mod_cast db
 have cap:=hr _ (rank.trans e0.symm) F I det
 have tame:2*s<K1.p:=by
  have h:2*((f.degreeOf ordinate-1)*fAU.u1t (f.degreeOf ordinate) 142443)<K1.p:=by
   exact(by decide+kernel:∀j:Fin 74,2*((j.val-1)*fAU.u1t j.val 142443)<K1.p) ⟨_,hi⟩
  rw[e0,e1] at cap;omega
 refine⟨positive,tame,fun U m v regular=>?_⟩
 have bound:=mRw F I s positive det U m v regular
 rwa[Fintype.card_fin,rank] at bound
end fAU.fDn
end
end Merged_R6960MarkedVerticalProfile
section Merged_R6960MarkedProtocol
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 13532
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open K1 (K)
open a6C (L a7X)
open fAW (Scalar fAK)
open fA2 (Curve ordinate parameter view mOd height fDo)
open fD7 fA7 fDk Polynomial Module Algebra Finset
open scoped Polynomial fAU.fDn fAU.fA7
theorem u1B(T:Finset K)(label:K→ L)(inj:Function.Injective label)
  (word:K→ Polynomial L)(f:Curve (Polynomial L))(ir:Irreducible f)
  (lo:3≤f.degreeOf ordinate)(hi:f.degreeOf ordinate<74)(seed:0<f.degreeOf parameter)
  (bounded:height 142443 f≤fAU.u1t (f.degreeOf ordinate) 142443)
  (nonlin:¬mJL.mJE (view f))
  (marks:∀γ∈T,fDo (view f) (label γ) (word γ)):
  T.card≤rate (f.degreeOf ordinate)*f.degreeOf parameter+(f.degreeOf ordinate-1)*f.degreeOf ordinate:=by
 classical
 let P:=view f
 let Q:(Polynomial fAK):=(mJL.toSeed P).map (algebraMap (Polynomial Scalar) fAK)
 have pi:Irreducible P:=(MulEquiv.irreducible_iff view).mpr ir
 have degP:P.natDegree=f.degreeOf ordinate:=mOd f
 have seedI:=mJL.toSeed_irreducible pi (by omega:0<P.natDegree)
 have degS: (mJL.toSeed P).natDegree=P.natDegree:=mJL.toSeed_degree P
 have qi:Irreducible Q:=(seedI.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp seedI
 letI:Fact (Irreducible Q):=⟨qi⟩
 let E:=AdjoinRoot Q
 let b:PowerBasis fAK E:=AdjoinRoot.powerBasis qi.ne_zero
 have root:aeval b.gen Q=0:=(AdjoinRoot.aeval_eq Q).trans (AdjoinRoot.mk_self)
 have dim:b.dim=P.natDegree:=(natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial Scalar) fAK)
  (mJL.toSeed P)).trans degS
 have:FiniteDimensional fAK E:=b.finite
 have:Algebra.IsSeparable fAK E:=fAY.mUc f ir lo (by omega) b root
 letI:CharP Scalar K1.p:=charP_of_injective_ringHom inner.injective K1.p
 obtain⟨x,z,nx,nz,m,n,s,t,xf,xi,zf,zi,dt,ds,⟨B⟩,reduced,agK⟩:=
  u1o E f ir lo hi bounded b root
 have:FiniteDimensional L (fAO E x z):=Module.Finite.of_basis B
 have small:finrank L (fAO E x z)<K1.p:=by
  rw[finrank_eq_card_basis B,Fintype.card_fin];exact hi.trans Dp
 obtain⟨positive,tame,vrank⟩:=u1M f ir lo hi bounded nonlin b dim root x z nx nz small zf zi s ds
 have alZ:=mUa f ir lo (by omega) b root x z nx nz K1.p small xf xi t dt
 obtain⟨δf,δi,nf,ni,df,di,xc,zc,tail⟩:=
  mRv x z nx nz K1.p small xf xi zf zi s t ds dt
 let S:=T.image label
 let wt (z:L):(Polynomial L):=word (Function.invFun label z)
 have aqL (z:L) (mem:z∈S):fDo P z (wt z):=by
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp mem
  change fDo P _ (word (Function.invFun label (label a)))
  rw[Function.leftInverse_invFun inj];exact marks a ha
 have pn:fDH P≠0:=by intro zero;have eq:=fDI P;rw[zero,natDegree_zero] at eq;omega
 have bound:=mRx (E:=E) K1.p P pn (by omega) (degP ▸ hi.trans (by decide:74<K1.p))
  (f.degreeOf parameter) seed b dim (mSx P b.gen root) s t positive tame
  (degP.symm ▸ alZ) (by simpa only[Nat.sub_add_cancel positive] using agK (s-1))
  δf δi nf ni df di xc zc tail S wt aqL vrank
 rwa[show S.card=T.card from card_image_of_injective _ inj,degP] at bound
end fAU.fDn
end
end Merged_R6960MarkedProtocol
end Z6969Source0432
section Z6969Source0433
set_option autoImplicit true
namespace uY8.u1n
open Polynomial Finset
open K1 (K I p)
open a6C (L a7X)
open fAU
open mEc (Word)
open fA2 (Curve ordinate parameter view mOd mOe
 fDo mMq mKM specialize height mLe fCI
 fRe bfC mJT u1F)
open mJL (mJE)
open fDl (fDq mEQ mEP mEE)
open scoped Polynomial
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
abbrev lGs:ℕ:=178276
abbrev u1O:ℕ:=142443
abbrev rate:=fDn.rate
theorem u1G:Monotone rate:=by
 intro e n le
 unfold rate fDn.rate
 exact Nat.sub_le_sub_right (Nat.add_le_add
  (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 9 le) _) (Nat.sub_le_sub_right le 1))
  (Nat.mul_le_mul_left 2 le)) 1
private theorem u1N:mEa.mEe lGs u1O 20:=
 Or.inl (by decide+kernel)
private theorem u1P{U:Finset K}(s:K→K[X])(label:K→ L)(Q:fDq)
  (H:∀γ∈U,fDo Q (label γ) (a7X (s γ))):
  ∀γ∈U,mEE (label γ) ((s γ).map (algebraMap K L)) Q=0:=by
 intro γ hγ
 change Q.eval₂ (mapRingHom (evalRingHom (label γ))) (a7X (s γ))=0
 rw[←eval_map]
 exact(H γ hγ).root
theorem factor{w:I→K}{s:K→K[X]}{T:Finset K}
  (words:Word lGs u1O w s T)(label:K→ L)(kdP:Function.Injective label)
  {Q:fDq}(ir:Irreducible Q)(n:ℕ)(lo:3≤n)(hi:n<74)
  (degree:Q.natDegree≤n)(aqL:∀γ∈T,fDo Q (label γ) (a7X (s γ))):
  T.card≤rate n*(mEQ Q).natDegree+(n-1)*Q.natDegree:=by
 classical
 rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
 · simp[empty]
 let q:=view.symm Q
 let e:=Q.natDegree
 let v:=(mEQ Q).natDegree
 have qp:Irreducible q:=(MulEquiv.irreducible_iff view.symm).mpr ir
 have y:q.degreeOf ordinate=e:=by rw[←mOd,RingEquiv.apply_symm_apply]
 have z:q.degreeOf parameter=v:=by rw[←mOe,RingEquiv.apply_symm_apply]
 have pos:0<e:=mMq (aqL γ hγ)
 have tRate:24≤rate n:=(by decide:24≤rate 3).trans (u1G lo)
 have ajQ:20≤rate n:=(by decide:20≤24).trans tRate
 have budget:e≤(n-1)*e:=Nat.le_mul_of_pos_left _ (by omega)
 have inj:Set.InjOn label (T:Set K):=kdP.injOn
 by_cases hv:v=0
 · have Sinj:Set.InjOn (fun x=>a7X (s x)) (T:Set K):=
    (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn words.distinct
   exact(mKM Q T label (fun x=>a7X (s x)) Sinj hv aqL).trans
    (budget.trans (Nat.le_add_left ..))
 have roots:=u1P s label Q aqL
 by_cases linear:e=1
 · have count:=fDl.mEs words (algebraMap K L) label inj
    Dp u1N Q ir linear roots
   exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ajQ) (pos.trans_le budget))
 have el:2≤e:=by omega
 by_cases aTs:fAU.u1t e u1O<height u1O q
 · let param (j:T):=label j.val
   let root (j:T):=a7X (s j.val)
   have deg (j:T):(root j).natDegree≤u1O:=by
    simpa only[root,a7X,natDegree_map_eq_of_injective (algebraMap K L).injective]
     using words.degree j.val j.property
   have rootsF (j:T):fCI (param j) (root j) q=0:=by
    rw[mLe,RingEquiv.apply_symm_apply]
    exact(aqL j.val j.property).root
   by_cases high:12≤e
   · rw[fAU.u1t,if_pos high] at aTs
     obtain⟨G,_,nondiv,box,_,rootsG⟩:=
      fAU.mTH.escape param root u1O Dp deg q qp.ne_zero el y z rootsF aTs
     have⟨gy,gz⟩:=(bfC _ _ _).mp box
     have agx:=fAU.mTH.mTU T label (fun j=>a7X (s j))
      inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
      (fun j hj=>rootsG ⟨j,hj⟩)
     have af6:43*e≤rate n:=by
      have ratio:43*e≤rate e:=
       (by decide+kernel:∀i:Fin 74,12≤ i.val→43*i.val≤rate i.val)
         ⟨_,degree.trans_lt hi⟩ high
      exact ratio.trans (u1G degree)
     exact(agx.trans (Nat.mul_le_mul_right _ af6)).trans (Nat.le_add_right ..)
   · rw[fAU.u1t,if_neg high] at aTs
     obtain⟨G,_,nondiv,box,_,rootsG⟩:=
      fAU.mT6.escape param root u1O Dp deg q qp.ne_zero el y z rootsF aTs
     have⟨gy,gz⟩:=(bfC _ _ _).mp box
     have agx:=fAU.mT6.mTU T label (fun j=>a7X (s j))
      inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
      (fun j hj=>rootsG ⟨j,hj⟩)
     have af6:21*e≤rate n:=by
      by_cases two:e=2
      · rw[two];exact(by decide:21*2≤rate 3).trans (u1G lo)
      have three:3≤e:=by omega
      have ratio:21*e≤rate e:=
       (by decide+kernel:∀i:Fin 74,3≤ i.val→21*i.val≤rate i.val)
         ⟨_,degree.trans_lt hi⟩ three
      exact ratio.trans (u1G degree)
     exact(agx.trans (Nat.mul_le_mul_right _ af6)).trans (Nat.le_add_right ..)
 · have wt:=Nat.le_of_not_gt aTs
   by_cases two:e=2
   · have D:2*(mEP Q).natDegree<p:=by
      have a:=mJT q u1O
      rw[RingEquiv.apply_symm_apply] at a
      exact(Nat.mul_le_mul_left 2 (a.trans wt)).trans_lt (by rw[two];decide)
     have count:=fDl.mEm words (algebraMap K L) label inj
      Dp u1N Q ir two D roots
     have add:2≤(n-1)*e:=el.trans budget
     exact count.trans (Nat.add_le_add
      (Nat.mul_le_mul_right _ (show max 8 20≤rate n from ajQ)) add)
   have three:3≤q.degreeOf ordinate:=by rw[y];omega
   have mark' (j:K) (hj:j∈T):fDo (view q) (label j) (a7X (s j)):=by
    simpa only[q,RingEquiv.apply_symm_apply] using aqL j hj
   have charge:T.card≤rate (q.degreeOf ordinate)*(q.degreeOf parameter)+
     (q.degreeOf ordinate-1)*q.degreeOf ordinate:=by
    by_cases pure:mJE (view q)
    · have irr:Irreducible (view q):=(MulEquiv.irreducible_iff view).mpr qp
      have pos':0<(view q).natDegree:=by rw[mOd];omega
      have nodes:=mJL.mM3 w (view q) irr pos' pure
      have bound:=u1F words label inj (view q) irr pos' nodes mark'
      rw[mOe] at bound
      exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((by decide:20≤rate 3).trans (u1G three)))
       (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
    · exact fDn.u1B T label kdP (fun j=>a7X (s j)) q qp three
       (y.symm ▸ degree.trans_lt hi) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
   rw[y,z] at charge
   exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (u1G degree))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))
theorem agx{w:I→K}{s:K→K[X]}{T:Finset K}
  (words:Word lGs u1O w s T)(label:K→ L)(kdP:Function.Injective label)
  (P:fDq)(pn:P≠0)(n B:ℕ)(lo:3≤n)(hi:n<74)
  (degree:P.natDegree≤n)(bound:(mEQ P).natDegree≤B)
  (marks:∀γ∈T,fDo P (label γ) (a7X (s γ))):
  T.card≤rate n*B+(n-1)*P.natDegree:=by
 have aTj:=fRe P T label (fun j=>a7X (s j)) (rate n) (n-1) pn marks (by
  intro Q ir dvd U sub aqL
  have W:Word lGs u1O w s U:=
   ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.akt j (sub hj)⟩
  exact factor W label kdP ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) aqL)
 exact aTj.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)
end uY8.u1n
end Z6969Source0433
end

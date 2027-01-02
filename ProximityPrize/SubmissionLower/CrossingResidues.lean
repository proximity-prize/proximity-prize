import ProximityPrize.SubmissionLower.CrossingCharts
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section ZMerged_R6960RetainedCrossingComparison
section Merged_R6960RetainedFibreQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fCt
open Algebra
open scoped TensorProduct
variable{k A S:Type*} [Field k][CommRing A][CommRing S]
 [Algebra k A][Algebra A S][Algebra k S][IsScalarTower k A S]
def fCz(φ:A →ₐ[k] k):
  letI:=φ.toRingHom.toAlgebra
  (S ⧸ (RingHom.ker φ.toRingHom).map (algebraMap A S)) ≃ₐ[k] (k ⊗[A] S):=by
 letI:=φ.toRingHom.toAlgebra
 let I:=RingHom.ker φ.toRingHom
 have sur:Function.Surjective φ.toRingHom:=fun x=>⟨algebraMap k A x,φ.commutes x⟩
 let e:(A ⧸ I) ≃ₐ[A] k:=
  { __:=φ.toRingHom.quotientKerEquivOfSurjective sur
    commutes':=fun x=>φ.toRingHom.quotientKerEquivOfSurjective_apply_mk sur x }
 let tensor:=Algebra.TensorProduct.congr e (AlgEquiv.refl (R:=A) (A₁:=S))
 let result:=(Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toRingEquiv.trans tensor.toRingEquiv
 refine { __:=result,commutes':=fun c=>?_ }
 change result ((Ideal.Quotient.mk _) (algebraMap k S c))=_
 change tensor (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I (Ideal.Quotient.mk _ (algebraMap k S c)))=_
 rw[Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
 change e 1 ⊗ₜ[A] (algebraMap k S c)=_
 rw[map_one]
 rw[IsScalarTower.algebraMap_apply k A S]
 change (1:k) ⊗ₜ[A] (algebraMap A S (algebraMap k A c))=c ⊗ₜ[A] (1:S)
 rw[Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
 change (φ (algebraMap k A c)*1) ⊗ₜ[A] (1:S)=_
 rw[φ.commutes,mul_one]
 rfl
end fAU.fCt
end
end Merged_R6960RetainedFibreQuotient
section Merged_R6960RetainedCrossingComparison
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace fAU.fA7
open a6C (L)
open fAN (Chart)
open fAW (fAK)
open fAZ fAY fAM fA6
open Polynomial Module Algebra
open scoped fAU.fA7 Polynomial TensorProduct
abbrev Base:=fBf (false,false)
abbrev fCM(E:Type) [Field E] [Algebra fAK E]:=integralClosure Base E
def fCA:L →+* Base:=constants.codRestrict Base (fBm (false,false))
scoped instance dHO : Algebra L Base := fCA.toAlgebra
def fCK(E:Type)[Field E][Algebra fAK E]:L→+*fCM E:=
 (algebraMap Base (fCM E)).comp fCA
scoped instance fCJ (E : Type) [Field E] [Algebra fAK E] : Algebra L (fCM E) :=
 (fCK E).toAlgebra
scoped instance fCN (E : Type) [Field E] [Algebra fAK E] :
  IsScalarTower L Base (fCM E):=IsScalarTower.of_algebraMap_eq (R:=L) (S:=Base) (A:=fCM E) fun _=>rfl
def point(x z:L):Base→ₐ[L]L:=
 { toRingHom:=((evalRingHom x).comp (mapRingHom (evalRingHom z))).comp (fB0 (false,false)).symm.toRingHom
   commutes':=fun a=>by
    have eq:algebraMap L Base a=fB0 (false,false) (C (C a)):=Subtype.ext (fB3 ..).symm
    rw[eq];simp }
def fCO(x:L):Base:=fB0 (false,false) (Polynomial.X-C (C x))
def fCQ(z:L):Base:=fB0 (false,false) (C (Polynomial.X-C z))
theorem fCP(x:L):(fCO x:fAK)=divisor false x:=by
 change fB1 _ _=_
 simp[divisor,coordinate,fBh]
theorem fCR(z:L):(fCQ z:fAK)=divisor true z:=by
 change fB1 _ _=_
 simp[divisor,coordinate,fBh]
theorem fDd(x z:L):RingHom.ker (point x z).toRingHom =
  Ideal.span ({fCO x}:Set Base)⊔Ideal.span {fCQ z}:=by
 let e:=fB0 (false,false)
 have pol (p:fA1.Plane L):point x z (e p)=(p.eval (C x)).eval z:=by
  change eval x ((e.symm (e p)).map (evalRingHom z))=(p.eval (C x)).eval z
  rw[e.symm_apply_apply]
  simpa using (Polynomial.eval_map_apply (evalRingHom z) (p:=p) (x:=C x))
 ext a
 obtain⟨p,rfl⟩:=e.surjective a
 rw[RingHom.mem_ker]
 change point x z (e p)=0↔_
 rw[pol,←Polynomial.mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero,
  Ideal.mem_span_pair]
 constructor
 · rintro ⟨b,c,eq⟩
   rw[←eq,map_add,map_mul,map_mul]
   exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (dvd_mul_left (fCO x) (e c)),
    _,Ideal.mem_span_singleton.mpr (dvd_mul_left (fCQ z) (e b)),add_comm ..⟩
 · intro h
   obtain⟨b,bx,c,cz,eq⟩:=Submodule.mem_sup.mp h
   obtain⟨b',rfl⟩:=Ideal.mem_span_singleton.mp bx
   obtain⟨c',rfl⟩:=Ideal.mem_span_singleton.mp cz
   refine⟨e.symm c',e.symm b',e.injective ?_⟩
   simp only[map_add,map_mul,e.apply_symm_apply]
   rw[←eq];change c'*fCQ z+b'*fCO x=fCO x*b'+fCQ z*c'
   ring
variable(E:Type)[Field E][Algebra fAK E]
def fCW:fCM E→ₐ[L]Tor E where
 toFun y:=⟨y,fBV (fBg (false,false)) y.property⟩
 map_one':=rfl
 map_zero':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
 commutes' _:=rfl
def toCross(x z:L):fCM E→ₐ[L]fAO E x z:=
 (Ideal.Quotient.mkₐ L (fBd E false x⊔fBd E true z)).comp (fCW E)
private theorem aDU(x z:L)(v:Tor E):
  ∃n:ℕ, ∃y:fCM E,toCross E x z y =
   (algebraMap L (fAO E x z) (x*z))^n*Ideal.Quotient.mk _ v:=by
 let J:=fBd E false x⊔fBd E true z
 let π:=Ideal.Quotient.mk J
 let Xp:Tor E:=⟨algebraMap fAK E RatFunc.X,isIntegral_algebraMap (x:=(⟨_,fCl false false⟩:fCk))⟩
 let Zp:Tor E:=⟨algebraMap fAK E fCc,isIntegral_algebraMap (x:=(⟨_,fCl true false⟩:fCk))⟩
 have xx:π Xp=algebraMap L _ x:=by
  apply Ideal.Quotient.eq.mpr
  have eq:Xp-algebraMap L (Tor E) x=cut E false x:=by
   apply Subtype.ext;exact(map_sub (algebraMap fAK E) _ _).symm
  rw[eq];exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
 have zz:π Zp=algebraMap L _ z:=by
  apply Ideal.Quotient.eq.mpr
  have eq:Zp-algebraMap L (Tor E) z=cut E true z:=by
   apply Subtype.ext;exact(map_sub (algebraMap fAK E) _ _).symm
  rw[eq];exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
 obtain⟨n,h⟩:=fBp (false,false) v.val v.property
 let y:fCM E:=⟨_,h⟩
 have val:fCW E y=(Xp*Zp)^n*v:=by
  apply Subtype.ext
  change (algebraMap fAK E (boundary _ _))^n*v.val=(_*_)^n*v.val
  simp[boundary,opposite,fBh,map_mul,Xp,Zp]
 refine⟨n,y,?_⟩
 change π (fCW E y)=_
 rw[val,map_mul,map_pow,map_mul,xx,zz,map_mul]
set_option synthInstance.maxHeartbeats 200000 in
theorem fCC(x z:L)(nx:x≠0)(nz:z≠0):Function.Surjective (toCross E x z):=by
 intro w
 obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective w
 obtain⟨n,y,eq⟩:=aDU E x z v
 refine⟨(x*z)⁻¹^n•y,?_⟩
 rw[map_smul,eq,←map_pow,←Algebra.smul_def,smul_smul,←mul_pow,inv_mul_cancel₀ (mul_ne_zero nx nz),one_pow,one_smul]
theorem toCross_kernel(x z:L)(nx:x≠0)(nz:z≠0):
  RingHom.ker (toCross E x z).toRingHom=(RingHom.ker (point x z).toRingHom).map
   (algebraMap Base (fCM E)):=by
 let S:=fCM E
 let Xp:=algebraMap Base S (fCO x)
 let Zp:=algebraMap Base S (fCQ z)
 have xeq:fCW E Xp=cut E false x:=Subtype.ext (congrArg (algebraMap fAK E) (fCP x))
 have zeq:fCW E Zp=cut E true z:=Subtype.ext (congrArg (algebraMap fAK E) (fCR z))
 have xf:(fCp (false,false) x:fAK)=divisor false x:=by simp[fCq,localFrame,fBc]
 have zf:(fCr (false,false) z:fAK)=divisor true z:=by simp[fCs,localFrame,fBc]
 rw[fDd,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
 change RingHom.ker _=Ideal.span ({Xp}:Set S) ⊔Ideal.span {Zp}
 apply le_antisymm
 · intro y hy
   have zero:fCW E y∈fBd E false x⊔fBd E true z:=
    Ideal.Quotient.eq_zero_iff_mem.mp hy
   obtain⟨_,h₁,_,h₂,eq⟩:=Submodule.mem_sup.mp zero
   obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp h₁
   obtain⟨b,rfl⟩:=Ideal.mem_span_singleton.mp h₂
   have coeffX:algebraMap Base E (fCp (false,false) x)=algebraMap fAK E (divisor false x):=
    congrArg (algebraMap fAK E) xf
   have coeffZ:algebraMap Base E (fCr (false,false) z)=algebraMap fAK E (divisor true z):=
    congrArg (algebraMap fAK E) zf
   obtain⟨w,a',b',_,ia,ib,la,lb⟩:=fC4 (false,false) x z nx nz (y:E) (0:E)
    y.property isIntegral_zero ⟨a,b,a.property,b.property,by
     rw[sub_zero,coeffX,coeffZ];exact congrArg Subtype.val eq.symm⟩
   refine Submodule.mem_sup.mpr ⟨Xp*⟨a',ia⟩,Ideal.mem_span_singleton.mpr (dvd_mul_right ..),
    Zp*⟨b',ib⟩,Ideal.mem_span_singleton.mpr (dvd_mul_right ..),Subtype.ext ?_⟩
   rw[sub_zero,coeffZ] at lb;rw[coeffX] at la
   change algebraMap fAK E (fCO x:fAK)*a'+algebraMap fAK E (fCQ z:fAK)*b'=y
   rw[fCP,fCR,←la,←lb,sub_add_cancel]
 · apply sup_le
   · apply Ideal.span_le.mpr;rintro _ ⟨⟩
     change Ideal.Quotient.mk _ (fCW E Xp)=0
     rw[xeq];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
   · apply Ideal.span_le.mpr;rintro _ ⟨⟩
     change Ideal.Quotient.mk _ (fCW E Zp)=0
     rw[zeq];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
def fCD(x z:L)(nx:x≠0)(nz:z≠0):
  letI:=(point x z).toRingHom.toAlgebra
  fAO E x z ≃ₐ[L] (L ⊗[Base] fCM E):=by
 letI:=(point x z).toRingHom.toAlgebra
 let e:=Ideal.quotientKerAlgEquivOfSurjective (fCC E x z nx nz)
 let transport:=Ideal.quotientEquivAlgOfEq L (toCross_kernel E x z nx nz)
 exact e.symm.trans (transport.trans (fCt.fCz (S:=fCM E) (point x z)))
open fA2 (Curve ordinate view)
end fAU.fA7
end
end Merged_R6960RetainedCrossingComparison
end ZMerged_R6960RetainedCrossingComparison
section Merged_R6960RetainedGlobalEvaluation
section Merged_R6960RetainedLineEvaluation
noncomputable section
namespace fAU.fCu
open Polynomial Algebra Module
open scoped Polynomial
open fAU.fCw (fCY)
variable{k S:Type*} [Field k][CommRing S][Algebra k S][Algebra (Polynomial k) S]
omit [Algebra k S] in
private theorem fCZ[Module.Free (Polynomial k) S]{u:S}(id:u^2=u)(ne:u≠0)
  (a:k):¬algebraMap (Polynomial k) S (Polynomial.X-C a)∣u:=by
 classical
 rintro ⟨w,eq⟩
 let b:=Module.Free.chooseBasis (Polynomial k) S
 obtain⟨i,hi⟩:∃i,b.repr u i≠0:=by
  by_contra! no
  apply ne
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  simpa using no j
 let N:=(b.repr u i).natDegree
 have power (n:ℕ):u^(n+1)=u:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,ih,←pow_two,id]
 have divides:(Polynomial.X-C a)^(N+1)∣b.repr u i:=by
  refine⟨b.repr (w^(N+1)) i,?_⟩
  have rel:u=(Polynomial.X-C a)^(N+1)•w^(N+1):=by
   calc u=u^(N+1):=(power N).symm
      _=(algebraMap (Polynomial k) S (Polynomial.X-C a)*w)^(N+1):=congrArg (·^(N+1)) eq
      _=_:=by rw[mul_pow,←map_pow,Algebra.smul_def]
  exact congrArg (fun p=>p i) ((congrArg b.repr rel).trans (b.repr.map_smul ..))
 have bound:=natDegree_le_of_dvd divides hi
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at bound
 omega
theorem fCF[IsReduced S][Module.Free (Polynomial k) S]
  (a:k)(u:S)(alg:IsIntegral k u)(acv:algebraMap (Polynomial k) S (Polynomial.X-C a)∣u):u=0:=by
 classical
 by_contra ne
 let B:=Algebra.adjoin k ({u}:Set S)
 let:Module.Finite k B:=Algebra.finite_adjoin_simple_of_isIntegral alg
 let:IsArtinianRing B:=isArtinian_of_tower k inferInstance
 let x:B:= ⟨u,Algebra.self_mem_adjoin_singleton k u⟩
 have nn:¬IsNilpotent x:=by
  intro nil
  exact ne (nil.map B.val.toRingHom).eq_zero
 obtain⟨r,id,nz⟩:=fAU.fCw.fCY x nn
 have idem:(u*(r:S))^2=u*(r:S):=congrArg Subtype.val id
 have nonzero:u*(r:S)≠0:=fun eq=>nz (Subtype.ext eq)
 exact fCZ idem nonzero a (acv.trans (dvd_mul_right ..))
omit [Algebra k S] in
theorem fDf[Module.Free (Polynomial k) S]{D:Type*} [CommRing D][IsReduced D]
  (a:k)(fCy:S→+*D)
  (kernel:∀u,fCy u=0→algebraMap (Polynomial k) S (Polynomial.X-C a)∣u):IsReduced S:=by
 classical
 constructor
 intro u nil
 let p:(Polynomial k):=Polynomial.X-C a
 have pn:p≠0:=X_sub_C_ne_zero _
 have div (n:ℕ):∃w:S,IsNilpotent w∧u=p^n•w:=by
  induction n with
  | zero=>exact⟨u,nil,by simp⟩
  | succ n ih=>
   obtain⟨w,nw,eq⟩:=ih
   obtain⟨v,rel⟩:=kernel w (nw.map fCy).eq_zero
   obtain⟨m,hm⟩:=nw
   have van:p^m•v^m=0:=by
    rw[rel,mul_pow] at hm
    rw[Algebra.smul_def,map_pow];exact hm
   refine⟨v,⟨m,(smul_eq_zero_iff_right (pow_ne_zero _ pn)).mp van⟩,?_⟩
   rw[eq,rel,pow_succ,mul_smul,Algebra.smul_def p v]
 let b:=Module.Free.chooseBasis (Polynomial k) S
 apply b.repr.injective
 apply Finsupp.ext
 intro i
 by_contra ne
 have nz:b.repr u i≠0:=by simpa using ne
 let n:=(b.repr u i).natDegree
 obtain⟨v,_,eq⟩:=div (n+1)
 have aaS:p^(n+1)∣b.repr u i:=
  ⟨b.repr v i,congrArg (fun q=>q i) ((congrArg b.repr eq).trans (b.repr.map_smul ..))⟩
 have bad:=natDegree_le_of_dvd aaS nz
 rw[natDegree_pow,show p.natDegree=1 from natDegree_X_sub_C _,mul_one] at bad
 omega
end fAU.fCu
end
end Merged_R6960RetainedLineEvaluation
section Merged_R6960RetainedAxisPoint
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fA7
open a6C (L)
open fAW (fAK)
open fAZ fAN fA6 fAY
open Module Submodule Algebra Polynomial
open scoped fAU.fA7 Polynomial
open fAU.fA7 (toCross toCross_kernel fCP fCR)
open fAU.fA7 (fBl)
variable(E:Type)[Field E][Algebra fAK E]
def fCx(j:Bool)(x z:L):=if j then z else x
def fC8(j:Bool)(x z:L):ajz E j (fCx j x z) →ₗ[L] fAO E x z:=
 match j with | false=>fBu E x z | true=>fBv E x z
theorem aCG(j:Bool)(x z:L)(v:Tor E):
  fC8 E j x z (red E j (fCx j x z) v)=Ideal.Quotient.mk _ v:=by cases j<;>rfl
theorem fDb(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0):
  Function.Surjective ((fC8 E j x z).comp (fBj E j (fCx j x z) false).subtype):=by
 intro w
 obtain⟨u,hu⟩:=fCC E x z nx nz w
 have s:reference j false=(false,false):=by cases j<;>rfl
 refine⟨⟨red E j (fCx j x z) (fCW E u),⟨fCW E u,?_,rfl⟩⟩,?_⟩
 · change IsIntegral (fBf (reference j false)) u.val
   rw[s];exact u.property
 · exact(aCG E j x z (fCW E u)).trans hu
theorem fCE(j:Bool)(c:L):
  a6O E j false (Polynomial.X-C c)=cut E (!j) c:=by
 apply Subtype.ext
 rw[map_sub]
 change ((a6O E j false Polynomial.X):E)-((a6O E j false (C c)):E)=_
 rw[show a6O E j false Polynomial.X=
  (⟨algebraMap fAK E (coordinate (!j)),isIntegral_algebraMap (x:=(⟨_,fCl (!j) false⟩:fCk))⟩:Tor E)
  from eval₂_X _ _,show a6O E j false (C c)=algebraMap L (Tor E) c from eval₂_C _ _]
 exact(map_sub (algebraMap fAK E) _ _).symm
private theorem fCB(x z:L)(nx:x≠0)(nz:z≠0)(u:fCM E)
  (zero:fAU.fA7.toCross E x z u=0):
  ∃a b:fCM E,fCW E u=cut E false x*fCW E a+cut E true z*fCW E b:=by
 have mem:u∈RingHom.ker (fAU.fA7.toCross E x z).toRingHom:=RingHom.mem_ker.mpr zero
 rw[fAU.fA7.toCross_kernel E x z nx nz,fDd,Ideal.map_sup,
  Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at mem
 obtain⟨_,hu,_,hv,eq⟩:=Submodule.mem_sup.mp mem
 obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hu
 obtain⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hv
 have fx:fCW E (algebraMap Base (fCM E) (fCO x))=cut E false x:=
  Subtype.ext (congrArg (algebraMap fAK E) (fAU.fA7.fCP x))
 have fz:fCW E (algebraMap Base (fCM E) (fCQ z))=cut E true z:=
  Subtype.ext (congrArg (algebraMap fAK E) (fAU.fA7.fCR z))
 exact⟨a,b,by rw[←eq,map_add,map_mul,map_mul,fx,fz]⟩
theorem fC3(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)
  (u:fBj E j (fCx j x z) false):
  fC8 E j x z u=0↔ ∃v:fBj E j (fCx j x z) false,
   (u:ajz E j (fCx j x z))=fB7 E j (fCx j x z) false (Polynomial.X-C (fCx (!j) x z))*v.val:=by
 let R:=fBd E j (fCx j x z)
 let π:=Ideal.Quotient.mk R
 have fixed:π (cut E j (fCx j x z))=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
 have variableCut:fB7 E j (fCx j x z) false (Polynomial.X-C (fCx (!j) x z)) =
   π (cut E (!j) (fCx (!j) x z)):=congrArg π (fCE E j _)
 have origin:reference j false=(false,false):=by cases j<;>rfl
 have image (y:fCM E):π (fCW E y)∈fBj E j (fCx j x z) false:=by
  refine⟨fCW E y,?_,rfl⟩
  change IsIntegral (fBf (reference j false)) y.val;rw[origin];exact y.property
 constructor
 · intro hz
   obtain⟨w,hw,ew⟩:=u.property
   change IsIntegral (fBf (reference j false)) (w:E) at hw
   rw[origin] at hw
   let W:fCM E:=⟨w,hw⟩
   have fw:fCW E W=w:=rfl
   rw[←ew,aCG] at hz
   have zero:fAU.fA7.toCross E x z W=0:=hz
   obtain⟨a,b,eq⟩:=fCB E x z nx nz W zero
   have ed:=congrArg π eq
   rw[map_add,map_mul,map_mul,fw] at ed
   change π w=u.val at ew
   rw[ew] at ed
   cases j
   · refine⟨⟨_,image b⟩,?_⟩
     change π (cut E false x)=0 at fixed
     rw[fixed,zero_mul,zero_add] at ed
     rw[variableCut];exact ed
   · refine⟨⟨_,image a⟩,?_⟩
     change π (cut E true z)=0 at fixed
     rw[fixed,zero_mul,add_zero] at ed
     rw[variableCut];exact ed
 · rintro ⟨v,hv⟩
   obtain⟨w,_,ew⟩:=v.property
   rw[hv,variableCut,←ew]
   change fC8 E j x z (π (cut E (!j) (fCx (!j) x z))*π w)=0
   rw[←map_mul]
   change fC8 E j x z (red E j (fCx j x z) _)=0
   rw[aCG E j x z,map_mul]
   have bk3:cut E (!j) (fCx (!j) x z)∈fBd E false x⊔fBd E true z:=by
    cases j
    · exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
   rw[Ideal.Quotient.eq_zero_iff_mem.mpr bk3,zero_mul]
end fAU.fA7
end
end Merged_R6960RetainedAxisPoint
section Merged_R6960RetainedNativeEuler
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace fAU.fA7
open a6C (L)
open fAW (fAK)
open fA6 Module Submodule LinearMap fAR Polynomial
open scoped fAU.fA7 Polynomial
variable(E:Type)[Field E][Algebra fAK E]
theorem fC7[FiniteDimensional fAK E][Algebra.IsSeparable fAK E]
  (j:Bool)(c:L)(nc:c≠0):
  ∃n:ℕ,Nonempty (Basis (Fin n) (Polynomial L) (fBj E j c false)) ∧
   Nonempty (Basis (Fin n) (Polynomial L) (fBj E j c true)):=by
 have fin (b:Bool):Module.Finite (Polynomial L) (fBj E j c b):=fBn E j c b
 have free (b:Bool):Module.Free (Polynomial L) (fBj E j c b):=fBo E j c b
 let bf:=Module.finBasis (Polynomial L) (fBj E j c false)
 let bi:=Module.finBasis (Polynomial L) (fBj E j c true)
 let U:=fC5 false bf (fBR E j c false) (fBS E j c nc false)
 let V:=fC5 true bi (fBR E j c true) (fBS E j c nc true)
 have auP:finrank (Polynomial L) (fBj E j c true)=finrank (Polynomial L) (fBj E j c false):=by
  simpa only[Fintype.card_fin] using (finrank_eq_card_basis V).symm.trans (finrank_eq_card_basis U)
 exact⟨_,⟨bf⟩,⟨Module.finBasisOfFinrankEq (Polynomial L) _ auP⟩⟩
theorem fC6(j:Bool)(c:L)(nc:c≠0){n:ℕ}
  (bf:Basis (Fin n) (Polynomial L) (fBj E j c false))
  (bi:Basis (Fin n) (Polynomial L) (fBj E j c true)):
  let G:=fCS bf bi (fBR E j c false) (fBR E j c true)
   (fBS E j c nc false) (fBS E j c nc true)
  FiniteDimensional L (fAS E j c)∧FiniteDimensional L (fAT E j c) ∧
   ∃d:ℤ,G.det.degree=(d:WithBot ℤ) ∧
    (finrank L (fAS E j c):ℤ)-(finrank L (fAT E j c):ℤ)=n+d:=by
 let U:=fBj E j c false
 let V:=fBj E j c true
 let ff:=fBR E j c false
 let fi:=fBR E j c true
 let lf:=fBS E j c nc false
 let li:=fBS E j c nc true
 let G:=fCS bf bi ff fi lf li
 let aAq:=fBM E j c
 let e:ajz E j c≃ₗ[L](Fin n→Laurent L):=(fC5 false bf ff lf).equivFun.restrictScalars L
 have h0:(U⊓V).map e.toLinearMap=fCL L (Fin n)⊓fDi G:=by
  ext w;obtain⟨v,rfl⟩:=e.surjective w
  rw[Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change (v∈U∧v∈V)↔_
  apply Iff.trans _ (fCV bf bi ff fi lf li v).symm
  exact and_congr ⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨x,eq⟩=>eq ▸ x.property⟩
   ⟨fun h=>⟨⟨v,h⟩,rfl⟩,fun ⟨x,eq⟩=>eq ▸ x.property⟩
 have h1:(U⊔V).map e.toLinearMap=fCL L (Fin n)⊔fDi G:=by
  ext w;obtain⟨v,rfl⟩:=e.surjective w
  rw[Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,Submodule.mem_sup]
  apply Iff.trans _ (fCU bf bi ff fi lf li v).symm
  exact⟨fun ⟨u,hu,w,hw,s⟩=>⟨⟨u,hu⟩,⟨w,hw⟩,s⟩,fun ⟨u,w,s⟩=>⟨u,u.property,w,w.property,s⟩⟩
 let E0:fAS E j c≃ₗ[L]H0 G:=(e.submoduleMap (U⊓V)).trans (LinearEquiv.ofEq _ _ h0)
 let E1:fAT E j c≃ₗ[L]H1 G:=Submodule.Quotient.equiv _ _ e h1
 have good:IsUnit G:=fCT (M:=ajz E j c) bf bi ff fi lf li
 obtain⟨f0,f1,d,ed,index⟩:=fCG G good
 refine⟨FiniteDimensional.of_injective E0.toLinearMap E0.injective,
  FiniteDimensional.of_injective E1.toLinearMap E1.injective,d,ed,?_⟩
 rw[E0.finrank_eq,E1.finrank_eq]
 simpa only[Fintype.card_fin] using index
end fAU.fA7
end
end Merged_R6960RetainedNativeEuler
section Merged_R6960RetainedGlobalEvaluation
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
namespace fAU.fA7
open a6C (L)
open fAW (fAK)
open fAZ fAN fA6
open Module Submodule LinearMap Algebra Polynomial fAR
open scoped fAU.fA7 Polynomial
open fAU.fA7 (fBl)
variable(E:Type)[Field E][Algebra fAK E]
def fC0(j:Bool)(c:L)(b:Bool):Subalgebra L (ajz E j c) where
 carrier:=(fBj E j c b:Set _)
 zero_mem':=(fBj E j c b).zero_mem
 add_mem':=(fBj E j c b).add_mem
 one_mem':=by
  change (1:ajz E j c)∈fBj E j c b
  exact⟨1,isIntegral_one,map_one (Ideal.Quotient.mk _)⟩
 mul_mem':=by
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  exact⟨u*v,IsIntegral.mul hu hv,map_mul (Ideal.Quotient.mk _) _ _⟩
 algebraMap_mem' r:=by
  change algebraMap L (ajz E j c) r∈fBj E j c b
  exact⟨algebraMap L (Tor E) r,
   isIntegral_algebraMap (A:=E) (x:=(⟨_,fBm _ r⟩:fBf (reference j b))),rfl⟩
def fC1(j:Bool)(c:L)(b:Bool):(Polynomial L)→+*fC0 E j c b:=
 (fB7 E j c b).codRestrict (fC0 E j c b) (fun p=>by
  letI:Module (Polynomial L) (ajz E j c):=Module.compHom _ (fB7 E j c b)
  have h:1∈fB6 E j c b:=(fC0 E j c b).one_mem
  have v:=(fB6 E j c b).smul_mem p h
  change fB7 E j c b p*1∈_ at v
  rw[mul_one] at v
  exact v)
scoped instance fC2 (j:Bool) (c:L) (b:Bool) :
  Algebra (Polynomial L) (fC0 E j c b):=
 RingHom.toAlgebra' (R:=(Polynomial L)) (S:=fC0 E j c b) (fC1 E j c b)
  (fun r x=>mul_comm (fC1 E j c b r) x)
private def ringBasis(j:Bool)(c:L)(b:Bool){n:ℕ}
  (B:Basis (Fin n) (Polynomial L) (fBj E j c b)):Basis (Fin n) (Polynomial L) (fC0 E j c b):=
 let e:fBj E j c b≃ₗ[(Polynomial L)]fC0 E j c b:=
  { toFun:=fun v=>⟨v,v.property⟩
    invFun:=fun v=>⟨v,v.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
 B.map e
def fC9(j:Bool)(x z:L):ajz E j (fCx j x z) →ₐ[L] fAO E x z:=
 match j with
 | false=>Ideal.Quotient.factorₐ L (show fBd E false x≤_⊔fBd E true z from le_sup_left)
 | true=>Ideal.Quotient.factorₐ L (show fBd E true z≤fBd E false x⊔_ from le_sup_right)
theorem fCH(j:Bool)(x z:L)(u:fBj E j (fCx j x z) false):
  fC9 E j x z u.val=fC8 E j x z u.val:=by cases j<;>rfl
theorem fDj(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)
  (u:fC0 E j (fCx j x z) false)(h:fC9 E j x z u.val=0):
  algebraMap (Polynomial L) (fC0 E j (fCx j x z) false) (Polynomial.X-C (fCx (!j) x z))∣u:=by
 let w:fBj E j (fCx j x z) false:=⟨u.val,u.property⟩
 obtain⟨v,eq⟩:=(fC3 E j x z nx nz w).mp ((fCH E j x z w) ▸ h)
 exact⟨⟨v.val,v.property⟩,Subtype.ext eq⟩
theorem fCX(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0)[IsReduced (fAO E x z)]
  [FiniteDimensional L (fAS E j (fCx j x z))]{n:ℕ}
  (bf:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) false)):
  Function.Injective ((fC8 E j x z).comp (fBj E j (fCx j x z) false⊓
   fBj E j (fCx j x z) true).subtype):=by
 let c:=fCx j x z
 let R:=fC0 E j c false
 let U:=fC0 E j c false⊓fC0 E j c true
 let e:U≃ₗ[L]fAS E j c:=
  { toFun:=fun v=>⟨v,v.property⟩,invFun:=fun v=>⟨v,v.property⟩
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 have:FiniteDimensional L U:=FiniteDimensional.of_injective e.toLinearMap e.injective
 let into:U→ₐ[L] R:=Subalgebra.inclusion inf_le_left
 let fCI:= (fC9 E j x z).toRingHom.comp R.subtype
 have free:Module.Free (Polynomial L) R:=Module.Free.of_basis (ringBasis E j c false bf)
 have redRing:IsReduced R:=fCu.fDf (S:=R) (D:=fAO E x z)
  (fCx (!j) x z) fCI (fDj E j x z nx nz)
 intro u v eq
 let d:=e.symm (u-v)
 have alg:IsIntegral L (into d):=(Algebra.IsIntegral.isIntegral d).map into
 have van:fCI (into d)=0:=by
  change fC9 E j x z (u.val-v.val)=0
  rw[map_sub,sub_eq_zero]
  cases j<;>exact eq
 have zero:=fCu.fCF (fCx (!j) x z) (into d) alg
  (fDj E j x z nx nz _ van)
 apply sub_eq_zero.mp
 apply Subtype.ext
 exact congrArg (fun w:R=>(w:ajz E j c)) zero
end fAU.fA7
end
end Merged_R6960RetainedGlobalEvaluation
end Merged_R6960RetainedGlobalEvaluation
section Merged_R6960RetainedTwoLineBound
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fCv
open Module Submodule LinearMap fAR
section
variable{k U:Type*} [Field k][AddCommGroup U][Module k U]
def difference(P Q:Submodule k U):(P×Q)→ₗ[k]U:=P.subtype.coprod (-Q.subtype)
theorem image(P Q:Submodule k U):(difference P Q).range=P⊔Q:=by
 ext v
 constructor
 · rintro ⟨⟨u,w⟩,rfl⟩
   exact mem_sup.mpr ⟨u,u.property,-(w:U),Q.neg_mem w.property,rfl⟩
 · intro h
   obtain⟨u,hu,w,hw,rfl⟩:=mem_sup.mp h
   exact⟨(⟨u,hu⟩,⟨-w,Q.neg_mem hw⟩),by simp[difference]⟩
def diagonal(P Q:Submodule k U): ↥(P⊓Q) ≃ₗ[k] (difference P Q).ker where
 toFun w:=⟨(⟨w,w.property.1⟩,⟨w,w.property.2⟩),by simp[difference]⟩
 invFun v:=⟨(v.val.1:U),v.val.1.property,by
  have diff:(v.val.1:U)+ -(v.val.2:U)=0:=v.property
  have eq:(v.val.1:U)=(v.val.2:U):=sub_eq_zero.mp (by simpa only[sub_eq_add_neg] using diff)
  exact eq ▸ v.val.2.property⟩
 left_inv _:=rfl
 right_inv v:=by
  apply Subtype.ext;apply Prod.ext
  · rfl
  · apply Subtype.ext
    have diff:(v.val.1:U)+ -(v.val.2:U)=0:=v.property
    exact sub_eq_zero.mp (by simpa only[sub_eq_add_neg] using diff)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
end
variable{k ι C:Type*} [Field k][Fintype ι][DecidableEq ι]
 [AddCommGroup C][Module k C][FiniteDimensional k C]
end fAU.fCv
end
end Merged_R6960RetainedTwoLineBound
section Merged_R6960RetainedSurfaceDimension
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace fAU.fA7
open a6C (L)
open fAW (fAK)
open Module Submodule LinearMap Polynomial fAR
open scoped fAU.fA7 Polynomial
open fAU.fA7 (fC9 fCH)
open fAU.fA7 (fCE aCG)
open fAU.fA7 (evalX fBz)
open fAU.fCv (diagonal image)
variable(E:Type)[Field E][Algebra fAK E]
theorem fDe(j:Bool)(x z:L)(p:(Polynomial L)):
  fAU.fA7.fC9 E j x z (fB7 E j (fCx j x z) false p) =
   algebraMap L (fAO E x z) (p.eval (fCx (!j) x z)):=by
 let a:=fCx (!j) x z
 let f:=(fAU.fA7.fC9 E j x z).toRingHom.comp (fB7 E j (fCx j x z) false)
 let g:=(algebraMap L (fAO E x z)).comp (evalRingHom a)
 have co (r:L):f (C r)=algebraMap L _ r:=by
  have eq:a6O E j false (C r)=algebraMap L (Tor E) r:=eval₂_C _ _
  change fAU.fA7.fC9 E j x z (Ideal.Quotient.mk _ (a6O E j false (C r)))=_
  rw[eq]
  exact(fAU.fA7.fC9 E j x z).commutes r
 have eq:f=g:=by
  apply Polynomial.ringHom_ext
  · intro r;simpa[g] using co r
  · have van:f (Polynomial.X-C a)=0:=by
     have e:=fAU.fA7.fCE E j a
     change fAU.fA7.fC9 E j x z (Ideal.Quotient.mk _ (a6O E j false (Polynomial.X-C a)))=0
     rw[e]
     cases j
     · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
     · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
    rw[map_sub,co,sub_eq_zero] at van
    simpa[g] using van
 exact DFunLike.congr_fun eq p
theorem fDa(j:Bool)(x z:L)(nx:x≠0)(nz:z≠0){n:ℕ}
  (bf:Basis (Fin n) (Polynomial L) (fBj E j (fCx j x z) false)):
  finrank L (fAO E x z)≤n:=by
 let c:=fCx j x z
 let F:=(fC8 E j x z).comp (fBj E j c false).subtype
 let v (i:Fin n):=F (bf i)
 let generate:=(Pi.basisFun L (Fin n)).constr L v
 have action (r:(Polynomial L)) (u:fBj E j c false):
   F (r•u)=(r.eval (fCx (!j) x z))•F u:=by
  change fC8 E j x z (fB7 E j c false r*u.val)=_
  have eq:=map_mul (fAU.fA7.fC9 E j x z) (fB7 E j c false r) u.val
  rw[fDe] at eq
  cases j<;>exact eq
 have onto:Function.Surjective generate:=by
  intro y
  obtain⟨u,eu⟩:=fDb E j x z nx nz y
  refine⟨fun i=>(bf.repr u i).eval (fCx (!j) x z),?_⟩
  have rep:=congrArg F (bf.sum_repr u)
  rw[map_sum] at rep
  simp_rw [action] at rep
  simpa[generate,Basis.constr_apply_fintype,v] using rep.trans eu
 have bound:=LinearMap.finrank_le_finrank_of_surjective (f:=generate) onto
 simpa only[Module.finrank_pi,Fintype.card_fin] using bound
def transition(j:Bool)(c:L)(nc:c≠0){n:ℕ}(bf:Basis (Fin n) (Polynomial L) (fBj E j c false))
  (bi:Basis (Fin n) (Polynomial L) (fBj E j c true)):Matrix (Fin n) (Fin n) (Laurent L):=by
 let:Module (Laurent L) (ajz E j c):=(fBb E j c).toModule
 exact fCS (M:=ajz E j c) bf bi (fBR E j c false) (fBR E j c true)
  (fBS E j c nc false) (fBS E j c nc true)
theorem fDc(x z:L)(nx:x≠0)(nz:z≠0)[IsReduced (fAO E x z)]
  [FiniteDimensional L (fAO E x z)]{m n:ℕ}
  (xf:Basis (Fin m) (Polynomial L) (fBj E false x false))(xi:Basis (Fin m) (Polynomial L) (fBj E false x true))
  (zf:Basis (Fin n) (Polynomial L) (fBj E true z false))(zi:Basis (Fin n) (Polynomial L) (fBj E true z true)):
  FiniteDimensional L (aHA E x z)∧ ∃s t:ℕ,
   (transition E false x nx xf xi).det.degree=((-(t:ℤ):ℤ):WithBot ℤ) ∧
   (transition E true z nz zf zi).det.degree=((-(s:ℤ):ℤ):WithBot ℤ) ∧
   finrank L (aHA E x z)≤s+t:=by
 obtain⟨fx,f1x,tx,xt,ex⟩:=fC6 E false x nx xf xi
 obtain⟨fz,f1z,tz,zt,ez⟩:=fC6 E true z nz zf zi
 let C:=fAO E x z
 let dx:=difference E false x
 let dz:=difference E true z
 let exv:=fAU.fA7.evalX E x z
 let ezv:=fAU.fA7.fBz E x z
 have rx:dx.range=fBj E false x false⊔fBj E false x true:=fAU.fCv.image ..
 have rz:dz.range=fBj E true z false⊔fBj E true z true:=fAU.fCv.image ..
 have:FiniteDimensional L ((ajz E false x) ⧸ dx.range):=rx ▸ f1x
 have:FiniteDimensional L ((ajz E true z) ⧸ dz.range):=rz ▸ f1z
 obtain⟨finite,bound⟩:=fA5.dimension dx dz exv ezv
 let W:=dx.ker.map exv⊔dz.ker.map ezv
 have:FiniteDimensional L C:=(inferInstance:FiniteDimensional L (fAO E x z))
 have:FiniteDimensional L W:=FiniteDimensional.of_injective
  (W.subtype:W→ₗ[L]C) Subtype.val_injective
 let hz:fAS E true z→ₗ[L] C:=(fC8 E true x z).comp (fBj E true z false⊓fBj E true z true).subtype
 have:FiniteDimensional L (fAS E true (fCx true x z)):=fz
 have:FiniteDimensional L (fAS E false (fCx false x z)):=fx
 have injz :=fCX E true x z nx nz zf
 have lift (v:fAS E true z):hz v∈W:=Submodule.mem_sup_right
  ⟨(fAU.fCv.diagonal _ _ v).val,(fAU.fCv.diagonal _ _ v).property,rfl⟩
 let into:=hz.codRestrict W lift
 have covered:=LinearMap.finrank_le_finrank_of_injective (f:=into)
  (fun u v eq=>injz (congrArg (fun w:W=>(w:C)) eq))
 have hx:=LinearMap.finrank_le_finrank_of_injective (fCX E false x z nx nz xf)
 have hz':=LinearMap.finrank_le_finrank_of_injective injz
 have rankx:=fDa E false x z nx nz xf
 have rankz:=fDa E true x z nx nz zf
 rw[rx,rz] at bound
 change finrank L (aHA E x z)+finrank L W ≤finrank L (fAT E false x)+finrank L (fAT E true z)+finrank L C at bound
 change finrank L (fAS E false x)≤finrank L C at hx
 change finrank L (fAS E true z)≤finrank L C at hz'
 change finrank L (fAS E true z)≤finrank L W at covered
 change finrank L C≤m at rankx
 change finrank L C≤n at rankz
 let s:=(-tz).toNat
 let t:=(-tx).toNat
 have ds:tz= -(s:ℤ):=by dsimp[s];omega
 have dt:tx= -(t:ℤ):=by dsimp[t];omega
 exact⟨finite,s,t,dt ▸ xt,ds ▸ zt,by omega⟩
open fA2 (Curve ordinate view height)
end fAU.fA7
end
end Merged_R6960RetainedSurfaceDimension
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionMarkedMonicTrace
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial Algebra Module Matrix
open scoped Polynomial Matrix BigOperators
section Trace
variable{A R U V ι:Type*} [CommRing A][CommRing R][CommRing U][CommRing V]
 [Algebra A U][Algebra R V][Fintype ι][DecidableEq ι]
theorem fDY(j:A→+*R)(a:Basis ι A U)(b:Basis ι R V)(φ:U→+*V)
  (scalar:∀c,φ (algebraMap A U c)=algebraMap R V (j c))
  (basis:∀i,φ (a i)=b i):(traceMatrix A a).map j=traceMatrix R b:=by
 have coords (x:U) (i:ι):b.repr (φ x) i=j (a.repr x i):=by
  have expand:φ x=∑l,j (a.repr x l)•b l:=by
   rw[←a.sum_repr x,map_sum]
   apply Finset.sum_congr rfl
   intro l _
   rw[Algebra.smul_def,map_mul,scalar,basis,←Algebra.smul_def]
   simp only[a.repr_sum_self]
  rw[expand,b.repr_sum_self]
 have trace_map (x:U):j (Algebra.trace A U x)=Algebra.trace R V (φ x):=by
  rw[trace_eq_matrix_trace a,trace_eq_matrix_trace b]
  unfold Matrix.trace
  rw[map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[Matrix.diag_apply,Matrix.diag_apply,leftMulMatrix_eq_repr_mul,leftMulMatrix_eq_repr_mul,
   ←basis,←map_mul,coords]
 apply Matrix.ext
 intro i l
 simp only[Matrix.map_apply,traceMatrix_apply,traceForm_apply,←basis,←map_mul,trace_map]
end Trace
section Monic
variable{A R V:Type*} [CommRing A][CommRing R][CommRing V][Algebra R V]
def fDA{p:(Polynomial A)}(hp:p.Monic):A:=(traceMatrix A (AdjoinRoot.powerBasis' hp).basis).det
theorem fDB{p:(Polynomial A)}(hp:p.Monic)(j:A→+*R)
  (γ:V)(root:aeval γ (p.map j)=0)
  (b:Basis (Fin p.natDegree) R V)(pow:∀i,b i=γ^(i:ℕ)):
  (traceMatrix A (AdjoinRoot.powerBasis' hp).basis).map j=traceMatrix R b:=by
 let ev:=(algebraMap R V).comp j
 have rr:p.eval₂ ev γ=0:=by
  rw[aeval_def,eval₂_map] at root
  exact root
 let φ:=AdjoinRoot.lift ev γ rr
 have scalar (c:A):φ (algebraMap A (AdjoinRoot p) c)=algebraMap R V (j c):=by
  change AdjoinRoot.lift ev γ rr (AdjoinRoot.of p c)=_
  exact AdjoinRoot.lift_of rr
 have powers (i:Fin p.natDegree):φ ((AdjoinRoot.powerBasis' hp).basis i)=b i:=by
  rw[(AdjoinRoot.powerBasis' hp).basis_eq_pow,pow,map_pow]
  congr 1
  exact AdjoinRoot.lift_root rr
 exact fDY j (AdjoinRoot.powerBasis' hp).basis b φ scalar powers
theorem fDE{p:(Polynomial A)}(hp:p.Monic)(j:A→+*R)
  (γ:V)(root:aeval γ (p.map j)=0)
  (b:Basis (Fin p.natDegree) R V)(pow:∀i,b i=γ^(i:ℕ)):
  j (fDA hp)=Algebra.discr R b:=by
 unfold fDA
 rw[Algebra.discr_def]
 exact(RingHom.map_det j _).trans (congrArg Matrix.det (fDB hp j γ root b pow))
end Monic
section Coordinates
variable{A F E:Type*} [CommRing A][IsDomain A][IsIntegrallyClosed A]
 [Field F][Algebra A F][IsFractionRing A F]
 [Field E][Algebra A E][Algebra F E][IsScalarTower A F E][FiniteDimensional F E]
theorem fDC{p:(Polynomial A)}(hp:p.Monic)(γ:E)(root:aeval γ p=0)
  (b:Basis (Fin p.natDegree) F E)(pow:∀i,b i=γ^(i:ℕ))
  (x:integralClosure A E):
  ∀i,∃c:A,algebraMap A F c=algebraMap A F (fDA hp)*b.repr (x:E) i:=by
 classical
 let j:=algebraMap A F
 have baseRoot:aeval γ (p.map j)=0:=by rw[aeval_map_algebraMap];exact root
 let T:Matrix (Fin p.natDegree) (Fin p.natDegree) A:=traceMatrix A (AdjoinRoot.powerBasis' hp).basis
 have eqT:T.map j=traceMatrix F b:=fDB hp j γ baseRoot b pow
 have integral:IsIntegral A γ:=⟨p,hp,root⟩
 have ib (i:Fin p.natDegree):IsIntegral A (b i):=pow i ▸ integral.pow _
 choose t ht using fun i:Fin p.natDegree=>IsIntegrallyClosed.isIntegral_iff.mp
  (Algebra.isIntegral_trace (L:=F) (x.property.mul (ib i)))
 have exp:(T.map j)*ᵥb.equivFun (x:E)=fun i=>j (t i):=by
  rw[eqT,Algebra.traceMatrix_of_basis_mulVec]
  exact funext fun i=>(ht i).symm
 let v:=T.adjugate *ᵥ t
 intro i
 refine⟨v i,?_⟩
 have all:(fun i=>j (v i))=j T.det•b.equivFun (x:E):=by
  change (fun i=>j ((T.adjugate*ᵥt) i))=_
  have mv:(fun i=>j ((T.adjugate*ᵥt) i))=T.adjugate.map j *ᵥ (fun i=>j (t i)):=
   funext fun i=>RingHom.map_mulVec j _ _ i
  have adj:T.adjugate.map j=(T.map j).adjugate:=j.map_adjugate T
  rw[mv,adj,←exp,Matrix.mulVec_mulVec,
   Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,RingHom.map_det]
  rfl
 exact congrFun all i
end Coordinates
end
end fAU.fDk
end Merged_R6960CollisionMarkedMonicTrace
section Merged_R6960CollisionMarkedMonicFibre
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial Algebra Module
open scoped Polynomial TensorProduct
section Specialized
variable{A K:Type*} [CommRing A][Field K]
theorem fDW(q:(Polynomial K))(sep:q.Separable):IsReduced (AdjoinRoot q):=by
 constructor
 intro x h
 induction x using AdjoinRoot.induction_on with
 | _ r=>
  obtain⟨n,hn⟩:=h
  by_cases nn:n=0
  · have one0:(1:AdjoinRoot q)=0:=by simpa only[nn,pow_zero] using hn
    calc AdjoinRoot.mk q r=1*AdjoinRoot.mk q r:=(one_mul _).symm
     _=0:=by rw[one0,zero_mul]
  · have qr:q∣r^n:=AdjoinRoot.mk_eq_zero.mp (by rw[map_pow];exact hn)
    exact AdjoinRoot.mk_eq_zero.mpr ((sep.squarefree.dvd_pow_iff_dvd nn).mp qr)
theorem fDD{f:(Polynomial A)}(hf:f.Monic)(j:A→+*K)
  (p:ℕ)[CharP K p](small:f.natDegree<p)(sep:(f.map j).Separable):
  j (fDA hf)≠0:=by
 let q:=f.map j
 have hq:q.Monic:=hf.map j
 have deg:q.natDegree=f.natDegree:=hf.natDegree_map j
 let v:=AdjoinRoot.powerBasis' hq
 let b:Basis (Fin f.natDegree) K (AdjoinRoot q):=v.basis.reindex (finCongr deg)
 have pw (i:Fin f.natDegree):b i=AdjoinRoot.root q^(i:ℕ):=by
  rw[show b i=v.basis ((finCongr deg).symm i) from Basis.reindex_apply _ _ _,v.basis_eq_pow]
  rfl
 have root:aeval (AdjoinRoot.root q) q=0:=by rw[AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
 have identity:j (fDA hf)=Algebra.discr K b:=fDE hf j _ root b pw
 rw[identity,Algebra.discr_def]
 let:FiniteDimensional K (AdjoinRoot q):=Module.Finite.of_basis b
 have d4r:finrank K (AdjoinRoot q)<p:=(finrank_eq_card_basis b).trans_lt (by simpa using small)
 let:IsReduced (AdjoinRoot q):=fDW q sep
 have nd:(Algebra.traceForm K (AdjoinRoot q)).Nondegenerate:=by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  apply bot_unique
  intro x hx
  change x=0
  exact IsReduced.eq_zero x ((fAU.fCw.fDZ p d4r x).mp hx)
 have mat:Algebra.traceMatrix K b=(Algebra.traceForm K (AdjoinRoot q)).toMatrix b:=by
  apply Matrix.ext
  intro i j
  rw[Algebra.traceMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
 rw[mat]
 exact(LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp nd
end Specialized
section Fibre
variable{A F E K:Type*} [CommRing A][IsDomain A][IsIntegrallyClosed A]
 [Field F][Algebra A F][IsFractionRing A F]
 [Field E][Algebra F E][Algebra A E][IsScalarTower A F E][FiniteDimensional F E]
 [Field K]
theorem fDF{f:(Polynomial A)}(hf:f.Monic)(γ:E)(root:aeval γ f=0)
  (b:Basis (Fin f.natDegree) F E)(pow:∀i,b i=γ^(i:ℕ))
  (j:A→+*K)(p:ℕ)[CharP K p](small:f.natDegree<p)(sep:(f.map j).Separable):
  let:Algebra A K:=j.toAlgebra
  ∃e:AdjoinRoot (f.map j) ≃ₐ[K] (K⊗[A] integralClosure A E),
   e (AdjoinRoot.root (f.map j))= (1:K) ⊗ₜ[A] (⟨γ,⟨f,hf,root⟩⟩:integralClosure A E):=by
 let:Algebra A K:=j.toAlgebra
 let B:=integralClosure A E
 let q:=f.map j
 let x:B:=⟨γ,⟨f,hf,root⟩⟩
 have ib (i:Fin f.natDegree):IsIntegral A (b i):=pow i ▸ x.property.pow _
 have ddW:algebraMap A K (fDA hf)≠0:=fDD hf j p small sep
 obtain⟨bt,hbt⟩:=fA3.fCg b ib (fDA hf)
  (fun x i=>fDC hf γ root b pow x i) K ddW
 let image:B→ₐ[A] (K⊗[A] B):=Algebra.TensorProduct.includeRight
 have xroot:aeval x f=0:=by
  apply Subtype.ext
  exact(aeval_algHom_apply B.val x f).symm.trans root
 have imroot:aeval (image x) f=0:=
  (aeval_algHom_apply image x f).trans (by rw[xroot,map_zero])
 have rootq:aeval (image x) q=0:=by
  change aeval (image x) (f.map (algebraMap A K))=0
  rw[aeval_map_algebraMap]
  exact imroot
 have qdeg:q.natDegree=f.natDegree:=hf.natDegree_map j
 let bq:Basis (Fin f.natDegree) K (AdjoinRoot q):=
  (AdjoinRoot.powerBasis' (hf.map j)).basis.reindex (finCongr qdeg)
 let h:AdjoinRoot q→ₐ[K](K⊗[A] B):=
  AdjoinRoot.liftAlgHom q (Algebra.ofId _ _) (image x) rootq
 have β (i:Fin f.natDegree):bt i=(image x)^(i:ℕ):=by
  rw[hbt,←map_pow]
  congr 1
  apply Subtype.ext
  exact pow i
 let e:=bq.equiv bt (Equiv.refl _)
 have mapL:h.toLinearMap=e.toLinearMap:=by
  apply bq.ext
  intro i
  change h (bq i)=e (bq i)
  have bi:bq i=AdjoinRoot.root q^(i:ℕ):=by
   rw[show bq i=(AdjoinRoot.powerBasis' (hf.map j)).basis ((finCongr qdeg).symm i) from
    Basis.reindex_apply _ _ _,(AdjoinRoot.powerBasis' (hf.map j)).basis_eq_pow]
   rfl
  rw[show e (bq i)=bt i from Basis.equiv_apply (b:=bq) (b':=bt) (e:=Equiv.refl _) (i:=i),
   bi,map_pow,AdjoinRoot.liftAlgHom_root,β]
 have bij:Function.Bijective h:=by
  change Function.Bijective h.toLinearMap
  rw[mapL]
  exact e.bijective
 change ∃e:AdjoinRoot q ≃ₐ[K] (K⊗[A] B),e (AdjoinRoot.root q)=image x
 refine⟨AlgEquiv.ofBijective h bij,?_⟩
 change h (AdjoinRoot.root q)=image x
 exact AdjoinRoot.liftAlgHom_root q (Algebra.ofId K (K⊗[A] B)) (image x) rootq
end Fibre
end
end fAU.fDk
end Merged_R6960CollisionMarkedMonicFibre
end
section GroupLegacyPart232
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6960CollisionMarkedFibreBaseChange
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial fA0 Algebra
open scoped Polynomial TensorProduct
variable{k E:Type} [Field k][Field E][Algebra (Plane k) E]
local instance fDw (z:k):CommRing (Fiber E z):=
 @Ideal.Quotient.commRing (↥(Order k E)) ((Order k E).toCommRing) (fDX E z)
scoped instance fDt (z : k) : Algebra (Polynomial k) (Fiber E z) :=
 @RingHom.toAlgebra (Polynomial k) (Fiber E z) _ (fDw (E:=E) z).toCommSemiring (af4 E z)
def fDv(z:k):Plane k→+*(Polynomial k):=evalRingHom (C z)
def fDy(z:k):Plane k→+*FractionRing (Polynomial k):=
 (algebraMap (Polynomial k) (FractionRing (Polynomial k))).comp (fDv z)
def fDu(z:k):
  let:Algebra (Plane k) (Polynomial k):=(fDv z).toAlgebra
  { e:Fiber E z ≃ₐ[(Polynomial k)] ((Polynomial k)⊗[Plane k] Order k E) //
    ∀x:Order k E,e (quotientMap E z x)=(1:(Polynomial k)) ⊗ₜ[Plane k] x }:=by
 let A:=Plane k
 let R:=(Polynomial k)
 let B:=Order k E
 let:CommRing B:= @Subalgebra.toCommRing A E _ _ (inferInstance:Algebra A E) B
 let:Algebra A R:=(fDv z).toAlgebra
 let:IsScalarTower A A R:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=A) (A:=R) fun a=>by
  change algebraMap A R a=algebraMap A R (algebraMap A A a)
  rw[Algebra.algebraMap_self,RingHom.id_apply]
 let I:Ideal A:=Ideal.span {Polynomial.X-C (C z)}
 let:CommRing (A ⧸ I):=Ideal.Quotient.commRing I
 let j:=algebraMap A B
 have slice:fDX E z=I.map j:=by
  unfold I fDX
  rw[Ideal.map_span,Set.image_singleton]
 let eq:Fiber E z ≃+* (B ⧸ I.map j):=Ideal.quotEquivOfEq slice
 let Q:=Polynomial.quotientSpanXSubCAlgEquiv (C z)
 let base:(A ⧸ I) ≃ₐ[A] R:={
  Q.toRingEquiv with
  commutes':=fun a=>by
   change Q (Ideal.Quotient.mk I a)=a.eval (C z)
   exact Polynomial.quotientSpanXSubCAlgEquiv_mk (C z) a }
 let tensor:=Algebra.TensorProduct.congr base (AlgEquiv.refl (R:=A) (A₁:=B))
 let ring:Fiber E z ≃+* (R⊗[A] B):=eq.trans
  ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv.trans tensor.toRingEquiv)
 have apply_q (x:B):ring (quotientMap E z x)=(1:R) ⊗ₜ[A] x:=by
  change tensor ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I)
   (eq (Ideal.Quotient.mk (fDX E z) x)))=_
  rw[show eq (Ideal.Quotient.mk (fDX E z) x)=Ideal.Quotient.mk (I.map j) x from
   Ideal.quotEquivOfEq_mk slice x,Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  change (base 1) ⊗ₜ[A] x=_
  rw[map_one]
 let e:Fiber E z ≃ₐ[R] (R⊗[A] B):={ ring with
  commutes':=fun c=>by
   change ring (quotientMap E z (j (C c)))=c ⊗ₜ[A] (1:B)
   rw[apply_q,Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
   change ((C c:A)•(1:R)) ⊗ₜ[A] (1:B)=_
   have h:(C c:A)•(1:R)=c:=by
    rw[Algebra.smul_def,mul_one]
    change (C c).eval (C z)=c
    exact eval_C
   rw[h] }
 exact⟨e,apply_q⟩
def fDx(z:k):
  let:Algebra (Plane k) (FractionRing (Polynomial k)):=(fDy z).toAlgebra
  { e:((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z) ≃ₐ[FractionRing (Polynomial k)]
     ((FractionRing (Polynomial k))⊗[Plane k] Order k E) //
    ∀x:Order k E,e (1 ⊗ₜ[(Polynomial k)] quotientMap E z x)=(1:FractionRing (Polynomial k)) ⊗ₜ[Plane k] x }:=by
 let A:=Plane k
 let R:=(Polynomial k)
 let K:=FractionRing R
 let B:=Order k E
 let:Algebra A R:=(fDv z).toAlgebra
 let:Algebra A K:=(fDy z).toAlgebra
 let:SMul R K:=(inferInstance:Algebra R K).toSMul
 let:SMul A K:=(inferInstance:Algebra A K).toSMul
 let:IsScalarTower A R K:=IsScalarTower.of_algebraMap_eq (R:=A) (S:=R) (A:=K) fun _=>rfl
 let v:=fDu (E:=E) z
 let c:=Algebra.TensorProduct.congr (AlgEquiv.refl (R:=K) (A₁:=K)) v.val
 let d:=Algebra.TensorProduct.cancelBaseChange A R K K B
 refine⟨c.trans d,fun x=>?_⟩
 change d (1 ⊗ₜ[R] v.val (quotientMap E z x))=_
 rw[v.property,Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
end
end fAU.fDk
end Merged_R6960CollisionMarkedFibreBaseChange
section Merged_R6960CollisionMarkedActualSheet
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial Module fA0
open scoped Polynomial TensorProduct fAU.fDk
section abn
variable{K:Type*} [Field K]
theorem fDz(p:ℕ)[CharP K p](q:(Polynomial K))
  (pos:0<q.natDegree)(small:q.natDegree<p)(sep:q.Separable):
  q.integralNormalization.Separable:=by
 let a:=q.leadingCoeff
 let g:=q.scaleRoots a
 have an:a≠0:=leadingCoeff_ne_zero.mpr sep.ne_zero
 have en:(q.natDegree:K)≠0:=by
  intro he
  have dv:=(CharP.cast_eq_zero_iff K p q.natDegree).mp he
  exact pos.ne' (Nat.eq_zero_of_dvd_of_lt dv small)
 have d:=fAW.dPy q pos en
 have gn:g.natDegree=q.natDegree:=natDegree_scaleRoots _ _
 have res:g.resultant g.derivative≠0:=by
  change (q.scaleRoots a).resultant (q.scaleRoots a).derivative≠0
  rw[fAW.fDS _ _ d,resultant_scaleRoots]
  exact mul_ne_zero (pow_ne_zero _ an) (resultant_ne_zero q q.derivative sep)
 have gs:g.Separable:=by
  have proof:=separable_map_of_resultant_derivative_ne_zero (RingHom.id K) g (gn.symm ▸ pos)
   (by simpa only[RingHom.id_apply] using res)
  simpa only[Polynomial.map_id] using proof
 have product:(q.integralNormalization*Polynomial.C a).Separable:=by
  rw[integralNormalization_mul_C_leadingCoeff]
  exact gs
 exact product.of_mul_left
end abn
section Generic
variable{k E:Type} [Field k][Field E][Algebra (Plane k) E]
 [Algebra (FractionRing (Plane k)) E][IsScalarTower (Plane k) (FractionRing (Plane k)) E]
 [FiniteDimensional (FractionRing (Plane k)) E]
def fDU(P:(Polynomial (Plane k)))(g:E)(pn:P≠0)(root:aeval g P=0):Order k E:=
 ⟨algebraMap (Plane k) E P.leadingCoeff*g,
  by
   have j:Function.Injective (algebraMap (Plane k) E):=by
    rw[IsScalarTower.algebraMap_eq (Plane k) (FractionRing (Plane k)) E]
    exact(algebraMap (FractionRing (Plane k)) E).injective.comp
     (IsFractionRing.injective (Plane k) (FractionRing (Plane k)))
   exact⟨P.integralNormalization,monic_integralNormalization pn,
    integralNormalization_aeval_eq_zero root (fun a az=>j (az.trans (map_zero _).symm))⟩⟩
def fDT(P:(Polynomial (Plane k)))(g:E)(pn:P≠0)(root:aeval g P=0)(z:k):
  ((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z):=
 1 ⊗ₜ[(Polynomial k)] quotientMap E z (fDU P g pn root)
theorem fDr(p:ℕ)[CharP (FractionRing (Polynomial k)) p]
  (P:(Polynomial (Plane k)))(aaS:2≤P.natDegree)(small:P.natDegree<p)
  (b:PowerBasis (FractionRing (Plane k)) E)(dim:b.dim=P.natDegree)
  (root:aeval b.gen P=0)(z:k)(S:(Polynomial k))
  (full:(P.map (fDy z)).natDegree=P.natDegree)
  (sep:(P.map (fDy z)).Separable)
  (word:(P.map (fDy z)).eval (algebraMap (Polynomial k) (FractionRing (Polynomial k)) S)=0):
  let pn:P≠0:=fun h=>by rw[h,natDegree_zero] at aaS;omega
  let q:=P.integralNormalization.map (fDy z)
  let y:=fDy z P.leadingCoeff*algebraMap (Polynomial k) (FractionRing (Polynomial k)) S
  ∃(e:AdjoinRoot q ≃ₐ[FractionRing (Polynomial k)]
    ((FractionRing (Polynomial k))⊗[(Polynomial k)] Fiber E z))(H Q:(Polynomial (FractionRing (Polynomial k)))),
   q.Separable∧q=(Polynomial.X-C y)*Q∧H.eval y=1∧Q∣H ∧
   e (AdjoinRoot.root q)=fDT P b.gen pn root z ∧
   let η:=e (AdjoinRoot.mk q H)
   η^2=η∧η≠0∧η≠1 ∧
    (fDT P b.gen pn root z-(y ⊗ₜ[(Polynomial k)] (1:Fiber E z)))*η=0:=by
 classical
 let A:=Plane k
 let F:=FractionRing A
 let K:=FractionRing (Polynomial k)
 let j:=fDy z
 let raw:=P.map j
 have Pn:P≠0:=by intro h;rw[h,natDegree_zero] at aaS;omega
 have lcn:P.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr Pn
 have rlc:j P.leadingCoeff≠0:=by
  by_contra zero
  have drop:=natDegree_map_lt' zero (by omega:0<P.natDegree)
  exact(full.not_lt drop).elim
 let γ:=algebraMap A E P.leadingCoeff*b.gen
 let f:=P.integralNormalization
 have fm:f.Monic:=monic_integralNormalization Pn
 have fd:f.natDegree=P.natDegree:=natDegree_integralNormalization
 have rootγ:aeval γ f=0:=by
  apply integralNormalization_aeval_eq_zero root
  have ai:Function.Injective (algebraMap A E):=by
   rw[IsScalarTower.algebraMap_eq A F E]
   exact(algebraMap F E).injective.comp (IsFractionRing.injective A F)
  exact fun a az=>ai (az.trans (map_zero _).symm)
 let a:=algebraMap A F P.leadingCoeff
 have an:a≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr lcn
 let unit:=Units.mk0 a an
 let e0:=finCongr (dim.trans fd.symm)
 let B0:Basis (Fin f.natDegree) F E:=b.basis.reindex e0
 let B:=B0.unitsSMul (fun i=>unit^(i:ℕ))
 have powers (i:Fin f.natDegree):B i=γ^(i:ℕ):=by
  rw[show B i=unit^(i:ℕ)•B0 i from Basis.unitsSMul_apply i]
  change (↑(unit^(i:ℕ)):F)•B0 i=_
  rw[Units.val_pow_eq_pow_val]
  rw[show(unit:F)=a from rfl,show B0 i=b.basis (e0.symm i) from Basis.reindex_apply _ _ _,b.basis_eq_pow]
  change (a^(i:ℕ):F)•b.gen^(i:ℕ)=_
  rw[Algebra.smul_def,map_pow,←mul_pow]
  exact congrArg (·^(i:ℕ)) (by
   change algebraMap F E (algebraMap A F P.leadingCoeff)*b.gen=γ
   rw[←IsScalarTower.algebraMap_apply])
 let q:=f.map j
 have qeq:q=raw.integralNormalization:=(integralNormalization_map j P rlc).symm
 have qs:q.Separable:=by
  rw[qeq]
  have d:raw.natDegree=P.natDegree:=full
  exact fDz p raw (by rw[d];omega) (by rw[d];exact small) sep
 have qdeg:q.natDegree=P.natDegree:=(fm.natDegree_map j).trans fd
 let s:=algebraMap (Polynomial k) K S
 let y:=j P.leadingCoeff*s
 have yroot:q.eval y=0:=by
  have aGe:raw.leadingCoeff=j P.leadingCoeff:=leadingCoeff_map_of_leadingCoeff_ne_zero _ rlc
  have root':=integralNormalization_eval₂_eq_zero (p:=raw) (z:=s) (RingHom.id K)
   (by change raw.eval s=0;exact word) (fun _ h=>h)
  rw[qeq]
  change raw.integralNormalization.eval (j P.leadingCoeff*s)=0
  change raw.integralNormalization.eval ((RingHom.id K) raw.leadingCoeff*s)=0 at root'
  rw[RingHom.id_apply,aGe] at root'
  exact root'
 have simple:q.derivative.eval y≠0:=by
  have one:IsCoprime q q.derivative:=qs
  obtain⟨v,w,h⟩:=one
  intro zero
  have h0:=congrArg (fun t:(Polynomial K)=>t.eval y) h
  rw[eval_add,eval_mul,eval_mul,yroot,zero,mul_zero,mul_zero,zero_add,eval_one] at h0
  exact zero_ne_one h0
 obtain⟨H,Q,split,one,div,he⟩:=fDp.ag9 (qdeg ▸ aaS) y yroot simple
 let:Algebra A K:=j.toAlgebra
 obtain⟨E1,gen⟩:=fDF fm γ rootγ B powers j p (fd.symm ▸ small) qs
 let E2:=(fDx (E:=E) z).val.symm
 let e:=E1.trans E2
 have image:e (AdjoinRoot.root q)=fDT P b.gen Pn root z:=by
  apply(fDx (E:=E) z).val.injective
  have forward:=(fDx (E:=E) z).property (fDU P b.gen Pn root)
  change (fDx (E:=E) z).val (E2 (E1 (AdjoinRoot.root q)))=_
  rw[show(fDx (E:=E) z).val (E2 (E1 (AdjoinRoot.root q)))=
   E1 (AdjoinRoot.root q) from (fDx (E:=E) z).val.apply_symm_apply _]
  rw[gen]
  exact forward.symm
 refine⟨e,H,Q,qs,split,one,div,image,?_⟩
 obtain⟨idemp,nz,ne⟩:=he
 refine⟨by rw[←map_pow,idemp],fun h=>nz (e.injective (h.trans (map_zero e).symm)),
  fun h=>ne (e.injective (h.trans (map_one e).symm)),?_⟩
 obtain⟨J,hJ⟩:=div
 have zero:AdjoinRoot.mk q ((Polynomial.X-C y)*H)=0:=AdjoinRoot.mk_eq_zero.mpr
  ⟨J,by rw[hJ,split,mul_assoc]⟩
 have annih:=congrArg e zero
 rw[map_zero,map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_mul,map_sub,image] at annih
 have ey:e (AdjoinRoot.of q y)=y ⊗ₜ[(Polynomial k)] (1:Fiber E z):=e.commutes y
 rw[ey] at annih
 exact annih
end Generic
end
end fAU.fDk
end Merged_R6960CollisionMarkedActualSheet
section Merged_R6960CollisionMarkedProjected
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial fA0 Module
open a6C (L)
open fA2 (fDo specialize incl fDs)
open scoped Polynomial TensorProduct fAU.fDk
def fDH(P:fDl.fDq):(Polynomial (Plane L)):=P.map Bivariate.swap.toRingHom
theorem fDI(P:fDl.fDq):
  (fDH P).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective Bivariate.swap.injective _
theorem fDJ(P:fDl.fDq)(z:L):
  (fDH P).map (fDy z)=(specialize P z).map incl:=by
 apply Polynomial.ext
 intro i
 simp only[fDH,fA2.specialize,coeff_map,Polynomial.coe_mapRingHom]
 change incl ((Bivariate.swap (P.coeff i)).eval (Polynomial.C z))=incl ((P.coeff i).map (evalRingHom z))
 rw[fDs]
theorem fDK{E:Type} [Field E][Algebra (Plane L) E]
  [Algebra (FractionRing (Plane L)) E][IsScalarTower (Plane L) (FractionRing (Plane L)) E]
  [FiniteDimensional (FractionRing (Plane L)) E]
  (p:ℕ)[CharP (FractionRing (Polynomial L)) p]
  (P:fDl.fDq)(aaS:2≤P.natDegree)(small:P.natDegree<p)
  (b:PowerBasis (FractionRing (Plane L)) E)(dim:b.dim=P.natDegree)
  (root:aeval b.gen (fDH P)=0)(z:L)(S:(Polynomial L))(aqL:fDo P z S):
  let pn:fDH P≠0:=fun h=>by
   have d:=fDI P
   rw[h,natDegree_zero] at d
   omega
  let q:=(fDH P).integralNormalization.map (fDy z)
  let y:=fDy z (fDH P).leadingCoeff*incl S
  ∃(e:AdjoinRoot q ≃ₐ[FractionRing (Polynomial L)] ((FractionRing (Polynomial L))⊗[(Polynomial L)] Fiber E z))
   (H Q:(Polynomial (FractionRing (Polynomial L)))),
   q.Separable∧q=(Polynomial.X-C y)*Q∧H.eval y=1∧Q∣H ∧
   e (AdjoinRoot.root q)=fDT (fDH P) b.gen pn root z ∧
   let η:=e (AdjoinRoot.mk q H)
   η^2=η∧η≠0∧η≠1 ∧
    (fDT (fDH P) b.gen pn root z-(y ⊗ₜ[(Polynomial L)] (1:Fiber E z)))*η=0:=by
 have full:((fDH P).map (fDy z)).natDegree=(fDH P).natDegree:=by
  rw[fDJ,natDegree_map_eq_of_injective (IsFractionRing.injective _ _),aqL.full,fDI]
 have sep:((fDH P).map (fDy z)).Separable:=fDJ P z ▸ aqL.separable
 have rt:((fDH P).map (fDy z)).eval (incl S)=0:=by
  rw[fDJ,Polynomial.eval_map_apply,aqL.root,map_zero]
 exact fDr p (fDH P) (fDI P ▸ aaS)
  (fDI P ▸ small) b (dim.trans (fDI P).symm) root z S full sep rt
end
end fAU.fDk
end Merged_R6960CollisionMarkedProjected
section Merged_R6960MarkedTranslatedEquation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fAZ fA7 fA0 fDk Polynomial Algebra
open scoped Polynomial fAU.fAW
open fAU.fA7 (fBY fBW fBX)
def fD2(c:L):(Polynomial L)→+*Scalar:=(fD0 Scalar c).toRingHom.comp (algebraMap (Polynomial L) Scalar)
def fDM(c:L):Plane L→+*(Polynomial Scalar):=eval₂RingHom (C.comp (fD2 c)) Polynomial.X
local notation "fp" => algebraMap (Polynomial Scalar) fAK
private theorem fD3(c a:L):fD2 c (C a)=inner a:=by
 change fD0 Scalar c (algebraMap (Polynomial L) Scalar (C a))=_
 rw[fD1,taylor_C];rfl
private theorem fD4(c:L):fD2 c Polynomial.X=algebraMap (Polynomial L) Scalar Polynomial.X+inner c:=by
 change fD0 Scalar c (algebraMap (Polynomial L) Scalar Polynomial.X)=_
 rw[fD1,taylor_X,map_add];rfl
theorem fDQ(c:L)(p:Plane L):
  fDL c ((oriented true false p):fAK)=fp (fDM c p):=by
 let f:Plane L→+*fAK:= (fDL c).toRingHom.comp ((fBf _).subtype.comp (oriented true false).toRingHom)
 let g:Plane L→+*fAK:=(algebraMap (Polynomial Scalar) fAK).comp (fDM c)
 have eq:f=g:=by
  apply Polynomial.ringHom_ext
  · intro v
    have innerEq:f.comp C=g.comp C:=by
     apply Polynomial.ringHom_ext
     · intro a
       change fDL c ((oriented true false (C (C a))):fAK)=fp ((C (C a)).eval₂ (C.comp (fD2 c)) Polynomial.X)
       rw[fAU.fA7.fBW,fDO,eval₂_C,RingHom.comp_apply,fD3,RatFunc.algebraMap_C];rfl
     · change fDL c ((oriented true false (C Polynomial.X)):fAK)=fp ((C Polynomial.X).eval₂ (C.comp (fD2 c)) Polynomial.X)
       rw[fAU.fA7.fBX,eval₂_C,RingHom.comp_apply,fD4,RatFunc.algebraMap_C,map_add]
       exact fDN c
    exact DFunLike.congr_fun innerEq v
  · change fDL c ((oriented true false Polynomial.X):fAK)=fp (Polynomial.X.eval₂ (C.comp (fD2 c)) Polynomial.X)
    rw[fAU.fA7.fBY,eval₂_X,RatFunc.algebraMap_X];exact fDP c
 exact DFunLike.congr_fun eq p
theorem fDR(c z:L):
  (evalRingHom (inner z)).comp (fDM c)=(fD0 Scalar c).toRingHom.comp (fDy z):=by
 apply Polynomial.ringHom_ext
 · intro v
   change ((C v).eval₂ (C.comp (fD2 c)) Polynomial.X).eval (inner z)=
    fD0 Scalar c (algebraMap (Polynomial L) Scalar ((C v).eval (C z)))
   rw[eval₂_C,RingHom.comp_apply,eval_C,eval_C];rfl
 · change (Polynomial.X.eval₂ (C.comp (fD2 c)) Polynomial.X).eval (inner z)=
    fD0 Scalar c (algebraMap (Polynomial L) Scalar (Polynomial.X.eval (C z)))
   rw[eval₂_X,eval_X,eval_X];exact(fD3 c z).symm
theorem fDG(z:L)(P:fDl.fDq)(S:(Polynomial L))
  (p:ℕ)[CharP Scalar p](lo:0<P.natDegree)(hi:P.natDegree<p)
  (aqL:fA2.fDo P z S):
  ((fDH P).integralNormalization.map (fDy z)).Separable:=by
 let raw:=fDH P
 let J:=fDy z
 have full:(raw.map J).natDegree=raw.natDegree:=by
  rw[show raw.map J= _ from fDJ P z,natDegree_map_eq_of_injective (IsFractionRing.injective _ _),aqL.full,fDI]
 have nz:J raw.leadingCoeff≠0:=fun bad=>(natDegree_map_lt' bad (fDI P ▸ lo)).ne full
 have base:(raw.map J).Separable:=fDJ P z ▸ aqL.separable
 rw[←integralNormalization_map J raw nz]
 apply fDz p _ _ _ base<;>rwa[full,fDI]
theorem fDV{F E Ω:Type} [Field F][Field E][Field Ω][Algebra F E][Algebra F Ω]
  (b:PowerBasis F E)(σ:F≃+*F)(ev:E→+*Ω)
  (base:∀a,ev (algebraMap F E a)=algebraMap F Ω (σ a))(a:F)(nz:a≠0):
  (minpoly F (ev (algebraMap F E a*b.gen))).natDegree=b.dim:=by
 let q:=minpoly F b.gen
 let Q:=q.map σ.toRingHom
 have mon:Q.Monic:=(minpoly.monic b.isIntegral_gen).map _
 have irr:Irreducible Q:=(MulEquiv.irreducible_iff (Polynomial.mapEquiv σ)).mpr (minpoly.irreducible b.isIntegral_gen)
 have h:(algebraMap F Ω).comp σ.toRingHom=ev.comp (algebraMap F E):=RingHom.ext (fun r=>(base r).symm)
 have zero:aeval (ev b.gen) Q=0:=by
  rw[aeval_def,show Q=q.map σ.toRingHom from rfl,eval₂_map,h,←Polynomial.hom_eval₂]
  exact(congrArg ev (minpoly.aeval F b.gen)).trans (map_zero _)
 have eq:=minpoly.eq_of_irreducible_of_monic irr zero mon
 rw[map_mul,base,←Algebra.smul_def,IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ σ.injective).mpr nz)
  (show IsIntegral F (ev b.gen) from ⟨Q,mon,zero⟩),natDegree_scaleRoots,←eq,
  show Q=q.map σ.toRingHom from rfl,natDegree_map_eq_of_injective σ.injective,b.natDegree_minpoly]
end fAU.fDn
end
end Merged_R6960MarkedTranslatedEquation
end
end GroupLegacyPart232
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section Merged_R6960MarkedWordResidues
section Merged_R6960RetainedCodimension
noncomputable section
namespace fAU.fD6
open Module Submodule LinearMap
variable{k U V W:Type*} [Field k][AddCommGroup U][Module k U]
 [AddCommGroup V][Module k V][AddCommGroup W][Module k W]
def ajh(P:Submodule k U)(n:ℕ):Prop:=
 FiniteDimensional k (U ⧸ P)∧finrank k (U ⧸ P)≤n
theorem fEj[FiniteDimensional k V](f:U→ₗ[k]V)(P:Submodule k U)
  (ker:f.ker=P){n:ℕ}(bound:finrank k V≤n):ajh P n:=by
 subst P
 let e:=f.quotKerEquivRange
 exact⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
  (e.finrank_eq.trans_le (Submodule.finrank_le f.range)).trans bound⟩
theorem step[FiniteDimensional k W](P:Submodule k U)(Q:Submodule k V)
  (f:U→ₗ[k]V)(r:V→ₗ[k]W)(inc:P≤Q.comap f)
  (lift:∀x∈r.ker,∃y,x-f y∈Q){n t:ℕ}(old:ajh P n)(width:finrank k W≤t):
  ajh Q (n+t):=by
 obtain⟨fin,dim⟩:=old
 obtain⟨fEq,inverse⟩:=r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
 let cover:=(P.mapQ Q f inc).coprod (Q.mkQ.comp fEq)
 have sur:Function.Surjective cover:=by
  intro x
  obtain⟨v,rfl⟩:=Q.mkQ_surjective x
  let z:=r.rangeRestrict v
  have rz:r (fEq z)=r v:=congrArg Subtype.val (LinearMap.congr_fun inverse z)
  have kv:v-fEq z∈r.ker:=by rw[mem_ker,map_sub,rz,sub_self]
  obtain⟨y,hy⟩:=lift _ kv
  refine⟨(P.mkQ y,z),?_⟩
  change P.mapQ Q f inc (P.mkQ y)+Q.mkQ (fEq z)=Q.mkQ v
  change Q.mkQ (f y)+Q.mkQ (fEq z)=Q.mkQ v
  rw[←map_add]
  apply(Submodule.Quotient.eq Q).mpr
  convert Q.neg_mem hy using 1<;>abel
 have :=FiniteDimensional.of_surjective cover sur
 have b:=LinearMap.finrank_le_finrank_of_surjective sur
 rw[Module.finrank_prod] at b
 exact⟨inferInstance,b.trans (Nat.add_le_add dim ((Submodule.finrank_le r.range).trans width))⟩
theorem pullback[FiniteDimensional k U](P:Submodule k V)(f:U→ₗ[k]V){n:ℕ}(size:ajh P n):
  finrank k U≤n+finrank k (P.comap f):=by
 obtain⟨finite,dim⟩:=size
 let q:=P.mkQ.comp f
 have ker:q.ker=P.comap f:=by
  ext v
  change P.mkQ (f v)=0↔_
  exact Submodule.Quotient.mk_eq_zero _
 have r:=q.finrank_range_add_finrank_ker
 rw[ker] at r
 exact r ▸ Nat.add_le_add_right ((Submodule.finrank_le q.range).trans dim) _
theorem fEl[FiniteDimensional k U](P:Submodule k V)(f:U→ₗ[k]V){n:ℕ}(size:ajh P n):
  ∃D:Submodule k U,finrank k U≤n+finrank k D∧ ∀u:D,f u.val∈P:=
 ⟨P.comap f,pullback P f size,fun u=>u.property⟩
end fAU.fD6
end
end Merged_R6960RetainedCodimension
section Merged_R6960RetainedTwistedRestriction
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
namespace fAU.fD7
open a6C (L)
open fAW (fAK)
open fAZ fAN fAX fAY
open fA6 fAM fA7
open Module Submodule LinearMap Algebra Polynomial
open scoped fAU.fA7 fAU.fAY Polynomial
open fAU.fA6 (fBD)
variable{E:Type} [Field E][Algebra fAK E]
local notation "ι" => algebraMap fAK E
def fr(s:Chart):E:=ι (localFrame s false)
abbrev Regular(s:Chart) (i:ℕ) (v:E):=IsIntegral (fBf s) ((fr s)⁻¹^i*v)
abbrev Over(s t:Chart) (i:ℕ) (v:E):=IsIntegral (fBZ s t) ((fr s)⁻¹^i*v)
private theorem fn(s:Chart):(fr s:E)≠0:=
 (map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s false)
private theorem fEa {s:Chart} {v:fAK} (h:v∈fBf s) : IsIntegral (fBf s) (ι v:E) :=
  isIntegral_algebraMap (x:=(⟨v,h⟩:fBf s))
private theorem fEk(s:Chart):(localFrame s false)⁻¹∈fBf s:=by
 by_cases i:s.1=true
 · have h:fBh s.1 RatFunc.X∈fBf s:=Subring.subset_closure (Or.inr (Or.inl rfl))
   simpa[localFrame,coordinate,fBc,fBh,i] using h
 · simp[localFrame,fBc,i]
private theorem ratio(s t:Chart):localFrame t false/localFrame s false∈fBf s:=by
 have h:fBh s.1 RatFunc.X∈fBf s:=Subring.subset_closure (Or.inr (Or.inl rfl))
 by_cases a:s.1=true<;>by_cases b:t.1=true <;>
  simp[localFrame,coordinate,fBc,a,b,RatFunc.X_ne_zero] at * <;>
  simpa[fBh,a] using h
theorem fEp(s t:Chart)(i:ℕ)(v:E)(ok:Regular t i v):Over s t i v:=by
 have r:= (fBV (fBK _ (edge s t)) (fEa (E:=E) (ratio s t))).pow i
 have a:=r.mul (fBV (fEe s t) ok)
 have eq:ι (localFrame t false/localFrame s false)^i*((fr t)⁻¹^i*v)=(fr s)⁻¹^i*v:=by
  rw[map_div₀];change ((fr t)/(fr s))^i*(((fr t)⁻¹)^i*v)=_
  rw[div_eq_mul_inv,mul_pow]
  calc _=((fr t)^i*((fr t)⁻¹)^i)*(((fr s)⁻¹)^i*v):=by ring
     _=_:=by rw[←mul_pow,mul_inv_cancel₀ (fn t),one_pow,one_mul]
 rwa[eq] at a
theorem fEd[FiniteDimensional fAK E](s t:Chart)(a:fBf s)(an:a≠0)
  (cop:IsRelPrime a (edge s (opposite s)))(y:E)
  (tw:IsIntegral (fBZ s t) (algebraMap (fBf s) E a*y))
  (yes:IsIntegral fCk y):IsIntegral (fBZ s t) y:=by
 let A:=fBf s
 let:UniqueFactorizationMonoid A:=(fB0 s).toMulEquiv.uniqueFactorizationMonoid inferInstance
 let g:=edge s (opposite s);let h:=edge s t;let f:=algebraMap A E
 obtain⟨n,hn⟩:=fBp s y yes
 obtain⟨m,hm⟩:=fBQ A _ h (fBx s t) le_rfl _ tw
 change IsIntegral A (f g^n*y) at hn
 change IsIntegral A (f h^m*(f a*y)) at hm
 have gn:g≠0:=fun eq=>fBx s (opposite s) (congrArg Subtype.val eq)
 have clean:IsIntegral A (f h^m*y):=by
  apply fA0.fBI fAK an (pow_ne_zero _ gn) cop.pow_right _
  · change IsIntegral A (f a*(f h^m*y));convert hm using 1<;>ring
  · change IsIntegral A (f (g^n)*(f h^m*y))
    have v:=(isIntegral_algebraMap (A:=E) (x:=h^m)).mul hn
    convert v using 1<;>simp only[map_pow]<;>ring
 let T:=fBZ s t
 have hi:(boundary s t)⁻¹∈T:=⟨1,by simp[fBx]⟩
 have inv:IsIntegral T ((f h)⁻¹):=by
  change IsIntegral T (ι (boundary s t))⁻¹
  rw[←map_inv₀];exact isIntegral_algebraMap (x:=(⟨_,hi⟩:T))
 have hnz:f h≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBx s t)
 simpa only[←mul_assoc,←mul_pow,inv_mul_cancel₀ hnz,one_pow,one_mul] using
  (inv.pow m).mul (fBV (fBK A h) clean)
private theorem fD9[FiniteDimensional fAK E](s t:Chart)(x:L)(nx:x≠0)(y:E)
  (tw:IsIntegral (fBZ s t) (algebraMap (fBf s) E (fCp s x)*y))
  (yes:IsIntegral fCk y):IsIntegral (fBZ s t) y:=by
 have:UniqueFactorizationMonoid (fBf s):=(fB0 s).toMulEquiv.uniqueFactorizationMonoid inferInstance
 apply fEd s t (fCp s x) _ _ y tw yes
 · intro h
   have eq:=congrArg (fun p:fBf s=>(p:fAK)) h
   exact(div_ne_zero (fBw false x) (fBO s false)) ((fCq s x).symm.trans eq)
 · exact(IsRelPrime.mul_right_iff.mp (fEb s x 1 nx one_ne_zero)).1.symm
theorem fEh[FiniteDimensional fAK E](i:ℕ)(x:L)(nx:x≠0)(u:Chart→E)
  (reg:∀s t,Over s t (i+1) (u s-u t))(v:Bool→E)(data:fAQ false x u v):
  ∃w l:Chart→E,(∀s,IsIntegral fCk (w s))∧(∀s,Regular s (i+1) (l s)) ∧
   (∀s t,Over s t i (w s-w t))∧ ∀s,u s-ι (divisor false x)*w s=l s+(u (false,false)-v false):=by
 let c:=u (false,false)-v false
 let D:=ι (divisor false x)
 have dn:D≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBw false x)
 have locals (s:Chart):∃l:E,Regular s (i+1) l∧Congruent false x (u s-c) l:=by
  let t:=reference false s.2
  have auP:fBc s (!false)=fBc t (!false):=rfl
  let av8:=u s-u t+v s.2
  have re: IsIntegral (fBZ s t) ((fr s)⁻¹^(i+1)*av8):=by
   rw[show(fr s)⁻¹^(i+1)*av8=(fr s)⁻¹^(i+1)*(u s-u t)+(fr s)⁻¹^(i+1)*v s.2 by dsimp[av8];ring]
   apply(reg s t).add
   have inv:IsIntegral (fBf s) ((fr s:E)⁻¹):=by rw[fr,←map_inv₀];exact fEa (fEk s)
   exact((fBV (fBK _ (edge s t)) inv).pow _).mul (fBV (fEe s t) (data.1 s.2))
  obtain⟨q,iq,r,ir,eq⟩:=fBN false x nx s t auP _ re
  let l:=fr s^(i+1)*q
  have cancel:(fr s:E)⁻¹^(i+1)*fr s^(i+1)=1:=by rw[←mul_pow,inv_mul_cancel₀ (fn s),one_pow]
  have cg:Congruent false x av8 l:=by
   refine⟨fr s^(i+1)*r,((fAU.fA6.fBD s false).1.pow _).mul ir,?_⟩
   have zz:=congrArg (fun h:E=>fr s^(i+1)*h) eq
   change fr s^(i+1)*((fr s)⁻¹^(i+1)*av8-q)=fr s^(i+1)*(ι (divisor false x)*r) at zz
   dsimp only[l]
   rw[mul_sub,←mul_assoc,mul_comm (fr s^(i+1)) _,cancel,one_mul] at zz
   rw[zz];ring
  have atref:Congruent false x (u (false,false)-u t) (v false-v s.2):=by
   cases h:s.2
   · have e:t=(false,false):=by simp[t,reference,h]
     rw[e,sub_self,sub_self];exact Congruent.refl _ _ _
   · simpa only[t,h] using data.2
  obtain⟨r',ir',er⟩:=atref.symm
  refine⟨l,?_,Congruent.trans (v:=av8) ⟨r',ir',?_⟩ cg⟩
  · change IsIntegral _ ((fr s)⁻¹^(i+1)*(fr s^(i+1)*q));rw[←mul_assoc,cancel,one_mul];exact iq
  · rw[←er];dsimp only[av8,c];abel
 choose l il coef icoef val using locals
 refine⟨coef,l,icoef,il,fun s t=>?_,fun s=>by rw[←val];dsimp[c];abel⟩
 have residual:(u s-u t)-(l s-l t)=D*(coef s-coef t):=by
  rw[mul_sub];change _=ι (divisor false x)*coef s-ι (divisor false x)*coef t
  rw[←val,←val];abel
 have aMV:=fBV (fBK _ (edge s t)) (il s)
 have both: IsIntegral (fBZ s t) ((fr s)⁻¹^(i+1)*((u s-u t)-(l s-l t))):=by
  rw[mul_sub,mul_sub _ (l s) (l t)]
  exact(reg s t).sub (aMV.sub (fEp s t _ _ (il t)))
 apply fD9 s t x nx _
 · have cut:algebraMap (fBf s) E (fCp s x)=D/fr s:=by
    change ι (fCp s x:fAK)=_;rw[fCq,map_div₀];rfl
   rw[residual,pow_succ] at both
   rw[cut,div_eq_mul_inv]
   convert both using 1<;>ring
 · have inv:IsIntegral fCk (fr s:E)⁻¹:=by rw[fr,←map_inv₀];exact isIntegral_algebraMap (x:=(⟨_,(fCm s false).2⟩:fCk))
   exact(inv.pow _).mul ((icoef s).sub (icoef t))
end fAU.fD7
end
end Merged_R6960RetainedTwistedRestriction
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
def fEf(i:ℕ):Submodule L (Chart→Tor E) where
 carrier:={u | ∀s t,Over s t i ((u s:E)-(u t:E))}
 zero_mem':=fun s t=>by simpa[Over] using (isIntegral_zero (R:=fBZ s t) (B:=E))
 add_mem' {u v} hu hv s t:=by
  change IsIntegral _ (_*(((u s:E)+v s)-((u t:E)+v t)))
  convert (hu s t).add (hv s t) using 1<;>ring
 smul_mem' r u hu s t:=by
  change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*(u s:E)-ι (constants r)*(u t:E)))
  have scalar:IsIntegral (fBZ s t) (ι (constants r):E):=
   isIntegral_algebraMap (x:=(⟨_,fBK _ (edge s t) (fBm s r)⟩:fBZ s t))
  convert scalar.mul (hu s t) using 1<;>ring
def trivial(i:ℕ):Submodule L (fEf E i) where
 carrier:={u | ∃c:E,∀s,Regular s i ((u.1 s:E)-c)}
 zero_mem':=⟨0,fun s=>by simpa[Regular] using (isIntegral_zero (R:=fBf s) (B:=E))⟩
 add_mem' {u v} hu hv:=by
  obtain⟨a,ha⟩:=hu;obtain⟨b,hb⟩:=hv
  refine⟨a+b,fun s=>?_⟩
  change IsIntegral _ ((fr s)⁻¹^i*(((u.1 s:E)+v.1 s)-(a+b)))
  convert (ha s).add (hb s) using 1<;>ring
 smul_mem' r u hu:=by
  obtain⟨a,ha⟩:=hu;refine⟨ι (constants r)*a,fun s=>?_⟩
  change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*(u.1 s:E)-ι (constants r)*a))
  have scalar:IsIntegral (fBf s) (ι (constants r):E):=
   isIntegral_algebraMap (x:=(⟨_,fBm s r⟩:fBf s))
  convert scalar.mul (ha s) using 1<;>ring
private def shift(i:ℕ)(x:L):fEf E i →ₗ[L] fEf E (i+1) where
 toFun u:=⟨fun s=>cut E false x*u.1 s,fun s t=>by
  have d:IsIntegral (fBf s) (ι (divisor false x)*(fr s:E)⁻¹):=by
   have p:IsIntegral (fBf s) (algebraMap (fBf s) E (fCp s x)):=isIntegral_algebraMap
   change IsIntegral (fBf s) (ι (fCp s x:fAK)) at p
   rwa[fCq,map_div₀,div_eq_mul_inv] at p
  change IsIntegral _ ((fr s)⁻¹^(i+1)*(ι (divisor false x)*(u.1 s:E)-ι (divisor false x)*(u.1 t:E)))
  have loc:IsIntegral (fBZ s t) (ι (divisor false x)*(fr s:E)⁻¹):=
   fBV (fBK _ (edge s t)) d
  convert loc.mul (u.property s t) using 1<;>rw[pow_succ]<;>ring⟩
 map_add' a b:=by apply Subtype.ext;funext s;exact mul_add _ _ _
 map_smul' r a:=by
  apply Subtype.ext;funext s;apply Subtype.ext
  change ι (divisor false x)*(ι (constants r)*(a.1 s:E))=ι (constants r)*(ι (divisor false x)*(a.1 s:E))
  ring
private def lineMap(i:ℕ)(x:L):fEf E i→ₗ[L] fAT E false x:=
 let ev (s:Chart):(Chart→Tor E) →ₗ[L] Tor E:=LinearMap.proj s
 let values:=ev (false,false)-ev (false,true)
 (fBj E false x false⊔fBj E false x true).mkQ.comp
  ((red E false x).comp (values.comp (fEf E i).subtype))
abbrev ajS(i n:ℕ):=fD6.ajh (k:=L) (U:=↥(fEf E i)) (trivial E i) n
theorem fEc{J:Type} [Fintype J](i n:ℕ)(H:ajS E i n)
  (f:(J→L) →ₗ[L] fEf E i):
  ∃D:Submodule L (J→L),finrank L (J→L)≤n+finrank L D ∧
   ∀v:D,∃c:E,∀s,Regular s i (((f v.val).val s:E)-c):=by
 exact @fD6.fEl L (J→L) ↥(fEf E i) inferInstance inferInstance
  inferInstance (fEf E i).addCommGroup (fEf E i).module inferInstance
  (trivial E i) f n H
private theorem fEr(i:ℕ)(x:L):trivial E i≤(trivial E (i+1)).comap (shift E i x):=by
 rintro u ⟨c,hc⟩
 refine⟨ι (divisor false x)*c,fun s=>?_⟩
 have d:IsIntegral (fBf s) (ι (divisor false x)*(fr s:E)⁻¹):=by
  have p:IsIntegral (fBf s) (ι (fCp s x:fAK):E):=isIntegral_algebraMap (x:=fCp s x)
  rwa[fCq,map_div₀,div_eq_mul_inv] at p
 change IsIntegral _ ((fr s)⁻¹^(i+1)*(ι (divisor false x)*(u.1 s:E)-ι (divisor false x)*c))
 convert d.mul (hc s) using 1<;>rw[pow_succ]<;>ring
theorem asC[FiniteDimensional fAK E](i:ℕ)(x:L)(nx:x≠0)
  [FiniteDimensional L (fAT E false x)]{n t:ℕ}
  (previous:ajS E i n)
  (width:finrank L (fAT E false x)≤t):
  ajS E (i+1) (n+t):=by
 apply fD6.step (k:=L) (U:=↥(fEf E i)) (V:=↥(fEf E (i+1))) (W:=fAT E false x)
  _ _ (shift E i x) (lineMap E (i+1) x) (fEr E i x) _ previous width
 intro u hu
 change Submodule.Quotient.mk (p:=fBj E false x false⊔fBj E false x true)
  (red E false x (u.1 (false,false)-u.1 (false,true)))=0 at hu
 have res:=(Submodule.Quotient.mk_eq_zero _).mp hu
 obtain⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,eq⟩:=Submodule.mem_sup.mp res
 let reps (j:Bool):E:=if j then -(b:E) else a
 have data:fAQ false x (fun s=>(u.1 s:E)) reps:=by
  refine⟨fun j=>?_,?_⟩
  · cases j
    · exact ha
    · exact(show IsIntegral (fBf (reference false true)) (b:E) from hb).neg
  · have e:red E false x (u.1 (false,false)-u.1 (false,true))=red E false x (a+b):=
     eq.symm.trans (map_add ..).symm
    change Congruent false x ((u.1 (false,false):E)-u.1 (false,true)) ((a:E)- -(b:E))
    rw[sub_neg_eq_add]
    exact fAU.fA7.fBq E false x _ _ e
 obtain⟨w,l,iw,lr,wr,eq⟩:=fEh i x nx (fun s=>(u.1 s:E)) u.property reps data
 let y:fEf E i:=⟨fun s=>⟨w s,iw s⟩,wr⟩
 refine⟨y,u.1 (false,false)-reps false,fun s=>?_⟩
 change IsIntegral _ ((fr s)⁻¹^(i+1)*(((u.1 s:E)-ι (divisor false x)*w s)-((u.1 (false,false):E)-reps false)))
 rw[eq,add_sub_cancel_right]
 exact lr s
open fA2 (Curve ordinate view height)
end fAU.fD7
end
end Merged_R6960RetainedTwistedBudget
section Merged_R6960MarkedPrincipalParts
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
namespace fAU.fDn
open a6C (L)
open fAW (fAK)
open fAZ fAN fAX fA6 fAM
open fD7 fA7 Module Submodule LinearMap Polynomial
open scoped Polynomial fAU.fA7
open fAU.fA6 (fBD)
variable{E:Type} [Field E][Algebra fAK E]{J:Type} [Fintype J]
local notation "ι" => algebraMap fAK E
scoped instance fEg (E:Type) [Field E] [Algebra fAK E] : Algebra L E :=
 ((algebraMap fAK E).comp constants).toAlgebra
open scoped fAU.fDn
def fEo(p:J→Chart→E)(s:Chart):(J→L) →ₗ[L] E:=
 (Pi.basisFun L J).constr L (fun j=>p j s)
private def regularSpace(i:ℕ)(s:Chart):Submodule L E where
 carrier:={v|Regular s i v}
 zero_mem':=by simpa[Regular] using (isIntegral_zero (R:=fBf s) (B:=E))
 add_mem' {u v} a b:=by change IsIntegral _ (_*(u+v));rw[mul_add];exact a.add b
 smul_mem' r v a:=by
  have ci:IsIntegral (fBf s) (ι (constants r):E):=
   isIntegral_algebraMap (x:=(⟨_,fBm s r⟩:fBf s))
  change IsIntegral _ ((fr s)⁻¹^i*(ι (constants r)*v))
  rw[mul_left_comm];exact ci.mul a
private theorem fD8(i:ℕ)(p:J→Chart→E)
  (compatible:∀j s t,Over s t i (p j s-p j t)):
  ∃family:(J→L) →ₗ[L] fEf E i, ∀v s,
   ((family v).val s:E)=fEo p s v-fEo p (false,false) v:=by
 classical
 let a:Chart:=(false,false)
 have regular (j:J) (s:Chart):IsIntegral fCk (p j s-p j a):=by
  have m:=fBV (fCi s a) (compatible j s a)
  have inv:= (fAU.fA6.fBD (E:=E) s false).1.pow i
  have h:=inv.mul m
  change IsIntegral fCk (fr s^i*((fr s)⁻¹^i*(p j s-p j a))) at h
  simpa only[←mul_assoc,←mul_pow,mul_inv_cancel₀
   ((map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s false)),one_pow,one_mul,fr] using h
 let transition (j:J):fEf E i:=⟨fun s=>⟨_,regular j s⟩,fun s t=>by
  change Over s t i ((p j s-p j a)-(p j t-p j a));rw[sub_sub_sub_cancel_right];exact compatible j s t⟩
 let family:=(Pi.basisFun L J).constr L transition
 let ev (s:Chart):fEf E i→ₗ[L]E:=
  {toFun:=fun v=>(v.val s:E),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
 have identity (s:Chart):(ev s).comp family=fEo p s-fEo p a:=by
  apply(Pi.basisFun L J).ext
  intro j
  rw[LinearMap.comp_apply,LinearMap.sub_apply]
  change ev s (((Pi.basisFun L J).constr L transition) _) =
   ((Pi.basisFun L J).constr L (fun j=>p j s)) _-((Pi.basisFun L J).constr L (fun j=>p j a)) _
  simp only[Basis.constr_basis];rfl
 exact⟨family,fun v s=>LinearMap.congr_fun (identity s) v⟩
private theorem fEn{k V U I:Type*} [Field k][AddCommGroup V][Module k V]
  [AddCommGroup U][Module k U][FiniteDimensional k U]
  (eval:I→U→ₗ[k]V)(S:I→Submodule k V)(fEu:∀u,∃v,∀s,eval s u-v∈S s):
  ∃value:U→ₗ[k]V,∀u s,eval s u-value u∈S s:=by
 classical
 let B:=Module.finBasis k U
 choose lift localReg using fun j=>fEu (B j)
 let value:=B.constr k lift
 refine⟨value,fun u s=>?_⟩
 let diff:=eval s-value
 have into (j):diff (B j)∈S s:=by
  change eval s (B j)-value (B j)∈S s
  rw[show value (B j)=lift j from B.constr_basis ..]
  exact localReg j s
 change diff u∈S s
 have m:diff (∑j,B.repr u j•B j)∈S s:=by
  rw[map_sum]
  exact(S s).sum_mem (fun j _=>by rw[map_smul];exact(S s).smul_mem _ (into j))
 rwa[B.sum_repr] at m
theorem fEm(i n:ℕ)(budget:ajS E i n)(p:J→Chart→E)
  (compatible:∀j s t,Over s t i (p j s-p j t)):
  ∃D:Submodule L (J→L), ∃value:D→ₗ[L]E,
   Fintype.card J≤n+finrank L D∧ ∀(v:D) s,Regular s i (fEo p s v.val-value v):=by
 classical
 let a:Chart:=(false,false)
 obtain⟨family,coord⟩:=fD8 i p compatible
 obtain⟨D,count,corr⟩:=fEc E i n budget family
 have fEu (v:D):∃c:E,∀s,Regular s i (fEo p s v.val-c):=by
  have hv:∃c:E,∀s,Regular s i (((family v.val).val s:E)-c):=corr v
  obtain⟨c,hc⟩:=hv
  refine⟨fEo p a v.val+c,fun s=>?_⟩
  have h:Regular s i (((family v.val).val s:E)-c):=hc s
  rw[coord] at h
  rwa[sub_add_eq_sub_sub]
 have finD:FiniteDimensional L D:=FiniteDimensional.of_injective
  (D.subtype:D→ₗ[L](J→L)) Subtype.val_injective
 obtain⟨value,ok⟩:=fEn (k:=L) (U:=↥D) (V:=E) (I:=Chart)
  (fun s=>(fEo p s).comp D.subtype) (regularSpace i) fEu
 refine⟨D,value,?_,?_⟩
 · simpa only[Module.finrank_pi] using count
 · exact fun v s=>ok v s
end fAU.fDn
end
end Merged_R6960MarkedPrincipalParts
section Merged_R6960MarkedWordResidues
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK)
open fAZ fAN fAX fA6
open fA7 fD7 fAM
open Module Submodule LinearMap Algebra Polynomial
open scoped Polynomial fAU.fA7 fAU.fDn
open fAU.fD7 (fEp)
open fAU.fA7 (fBq)
variable{E:Type} [Field E][Algebra fAK E]
local notation "ι" => algebraMap fAK E
def fEs(E:Type)[Field E][Algebra fAK E](s:Chart):Tor E:=
 ⟨fr s,isIntegral_algebraMap (x:=(⟨_,(fCm s false).1⟩:fCk))⟩
def fD5(i:ℕ)(z:L)(v:ajz E true z):Prop:=
 ∀b:Bool, ∃u:Tor E,IsIntegral (fBf (reference true b)) (u:E) ∧
  red E true z ((fEs E (reference true b))^i*u)=v
private theorem fEi (j c) (u v:Tor E) (h:Congruent j c (u:E) (v:E)) :
    red E j c u=red E j c v := by
  obtain ⟨r,ir,eq⟩:=h
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨⟨r,ir⟩,Subtype.ext eq⟩)
theorem fEt[FiniteDimensional fAK E]
  (i:ℕ)(z:L)(nz:z≠0)(v:ajz E true z)(sectionOnLine:fD5 i z v):
  ∃w:Chart→Tor E,(∀s,Regular s i (w s:E))∧(∀s,red E true z (w s)=v) ∧
   ∀s t,Over s t i ((w s:E)/ι (divisor true z)-(w t:E)/ι (divisor true z)):=by
 classical
 have fBa (s:Chart):∃w:Tor E,Regular s i (w:E)∧red E true z w=v:=by
  let t:=reference true s.1
  obtain⟨a,ia,eq⟩:=sectionOnLine s.1
  have parallel:fBc s (!true)=fBc t (!true):=rfl
  obtain⟨q,iq,matchValue⟩:=fBN true z nz s t parallel (a:E) (fBV (fEe s t) ia)
  let Q:Tor E:=⟨q,fBV (fBg s) iq⟩
  have frameEq:fEs E t=fEs E s:=rfl
  have eqQ:=fEi true z a Q matchValue
  let w:=fEs E s^i*Q
  refine⟨w,?_,?_⟩
  · change IsIntegral _ ((fr s)⁻¹^i*(fr s^i*q))
    have nzf:(fr s:E)≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s false)
    rw[←mul_assoc,←mul_pow,inv_mul_cancel₀ nzf,one_pow,one_mul]
    exact iq
  · change Ideal.Quotient.mk _ ((fEs E s)^i*Q)=v
    change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ Q at eqQ
    rw[map_mul,←eqQ,←map_mul,←frameEq];exact eq
 choose w regular value using fBa
 refine⟨w,regular,value,fun s t=>?_⟩
 let D:=ι (divisor true z)
 let V:=(fr s)⁻¹^i*((w s:E)/D-(w t:E)/D)
 have dn:D≠0:=(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBw _ _)
 have zn:fCr s z≠0:=by
  intro zero
  exact(div_ne_zero (fBw true z) (fBO s true))
   ((fCs s z).symm.trans (congrArg (fun a:fBf s=>(a:fAK)) zero))
 have:UniqueFactorizationMonoid (fBf s):=(fAY.fB0 s).toMulEquiv.uniqueFactorizationMonoid inferInstance
 apply fEd s t (fCr s z) zn (IsRelPrime.mul_right_iff.mp (fEb s 1 z one_ne_zero nz)).2.symm V
 · have lhs:=fBV (fBK _ (edge s t)) (regular s)
   have rhs:=fAU.fD7.fEp s t i _ (regular t)
   have base:(localFrame s true)⁻¹∈fBf s:=by
    have h:fBh s.2 fCc∈fBf s:=Subring.subset_closure (Or.inr (Or.inr rfl))
    by_cases ht:s.2=true<;>simp[localFrame,fBc,coordinate,ht,fBh] at *<;>assumption
   have inv:IsIntegral (fBf s) (ι ((localFrame s true)⁻¹):E):=isIntegral_algebraMap (x:=(⟨_,base⟩:fBf s))
   have reg:= (fBV (fBK _ (edge s t)) inv).mul (lhs.sub rhs)
   change IsIntegral _ (ι (fCr s z:fAK)*V)
   rw[fCs,map_div₀]
   have eq:(D/ι (localFrame s true))*V=ι ((localFrame s true)⁻¹)*((fr s)⁻¹^i*(w s:E)-(fr s)⁻¹^i*(w t:E)):=by
    dsimp only[V];rw[map_inv₀];field_simp [dn,(map_ne_zero_iff _ (algebraMap fAK E).injective).mpr (fBO s true)]
   <;>ring
   rw[eq];exact reg
 · obtain⟨r,ir,rr⟩:=fAU.fA7.fBq E true z (w s) (w t) ((value s).trans (value t).symm)
   have inv:IsIntegral fCk (fr s:E)⁻¹:=by rw[fr,←map_inv₀];exact isIntegral_algebraMap (x:=(⟨_,(fCm s false).2⟩:fCk))
   change IsIntegral fCk ((fr s)⁻¹^i*((w s:E)/D-(w t:E)/D))
   rw[←sub_div,rr,show ι (divisor true z)=D from rfl,mul_div_cancel_left₀ _ dn]
   exact(inv.pow _).mul ir
end fAU.fDn
end
end Merged_R6960MarkedWordResidues
end Merged_R6960MarkedWordResidues
end

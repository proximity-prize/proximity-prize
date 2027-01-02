-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart236
import ProximityPrize.SubmissionLower.LegacyPart237
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace fAU.fDk
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra
open fA6 fDn
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra fAK E]
local instance mQW (z:L) : CommRing (ajz E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
def mQR (b:Bool) (z:L) : Subring (ajz E true z) where
  carrier := fBj E true z b
  zero_mem' := (fBj E true z b).zero_mem
  one_mem' := ⟨1,isIntegral_one,map_one (Ideal.Quotient.mk (fBd E true z))⟩
  add_mem' := (fBj E true z b).add_mem
  mul_mem' := by
    rintro _ _ ⟨u,iu,rfl⟩ ⟨v,iv,rfl⟩
    exact ⟨u*v,iu.mul iv,map_mul (Ideal.Quotient.mk (fBd E true z)) _ _⟩
  neg_mem' := (fBj E true z b).neg_mem
theorem mQS [FiniteDimensional fAK E] (b:Bool) (z:L) (nz:z≠0) (h:(Polynomial L)) :
    fB7 E true z b h∈fBj E true z b := by
  let : Algebra (Plane L) E := mOz b
  let e := mOq (E:=E) b z nz
  refine (e.property.2.2 _).mp ⟨af4 E z h,?_⟩
  exact mOr b z nz h
theorem mQV [FiniteDimensional fAK E] [Algebra.IsSeparable fAK E]
    (z:L) (nz:z≠0) (η:mOl (E:=E) z)
    (h d : (Polynomial L)) (a:ℕ) (degree:h.natDegree≤a) (unit:d.eval 0≠0)
    (finite : ∃ v∈fBj E true z false,
      mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z false h)*η)
    (infinity : ∃ v∈fBj E true z true,
      mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z true d)*η) :
    ∃ v:ajz E true z,fD5 (E:=E) a z v ∧
      mOE (E:=E) z v=mOE (E:=E) z (fB7 E true z false h)*η := by
  let U := ajz E true z
  let V := mOl (E:=E) z
  let Af := mQR (E:=E) false z
  let Ai := mQR (E:=E) true z
  let ρ := mOE (E:=E) z
  let ι := ρ.comp (algebraMap L U)
  let xu : Vˣ := Units.map ρ.toMonoidHom (mOG (E:=E) z)
  let φf : Af→+*V := ρ.comp Af.subtype
  let φi : Ai→+*V := ρ.comp Ai.subtype
  let poly := (fB7 E true z true).codRestrict Ai (fun h=>mQS true z nz h)
  let : Algebra (Polynomial L) Ai := poly.toAlgebra
  have ev (b:Bool) (p:(Polynomial L)) :
      ρ (fB7 E true z b p)=p.eval₂ ι (if b then (↑xu⁻¹:V) else ↑xu) := by
    rw [mOH,Polynomial.hom_eval₂]
    cases b <;> rfl
  have alo (p:(Polynomial L)) : φi (algebraMap (Polynomial L) Ai p)=p.eval₂ ι (↑xu⁻¹) := ev true p
  have common (u:Af) : ∃ n:ℕ,∃ v:Ai,φi v=(↑xu⁻¹:V)^n*φf u := by
    let S := Submonoid.powers (Polynomial.X:(Polynomial L))
    let : Module (Polynomial L) U := Module.compHom U (fBi (k:=L) true).toRingHom
    let nmap := fBR E true z true
    let : IsLocalizedModule S nmap := fBS E true z nz true
    obtain ⟨⟨v,p⟩,rel⟩ := IsLocalizedModule.surj S nmap (u:U)
    obtain ⟨n,pn⟩ := p.property
    let y : Ai := ⟨v.val,v.property⟩
    refine ⟨n,y,?_⟩
    change fBe E true z (fBi true (p:(Polynomial L)))*(u:U)=v.val at rel
    have axisPow : fBe E true z (fBi true (p:(Polynomial L)))=((↑(mOG (E:=E) z)⁻¹:U)^n) := by
      rw [show fBe E true z (fBi true (p:(Polynomial L)))=fB7 E true z true p from
        DFunLike.congr_fun (fCe E true z true) _]
      rw [←pn,map_pow,mOH]
      exact congrArg (·^n) (eval₂_X _ _)
    rw [axisPow] at rel
    have auA := congrArg ρ rel
    rw [map_mul,map_pow] at auA
    exact auA.symm
  obtain ⟨vf,vfm,vfeq⟩ := finite
  obtain ⟨vi,vim,vieq⟩ := infinity
  have fin : ∃ u:Af,φf u=h.eval₂ ι (xu:V)*η :=
    ⟨⟨vf,vfm⟩,vfeq.trans (congrArg (·*η) (ev false h))⟩
  have inf : ∃ u:Ai,φi u=d.eval₂ ι (↑xu⁻¹)*η :=
    ⟨⟨vi,vim⟩,vieq.trans (congrArg (·*η) (ev true d))⟩
  obtain ⟨u,v,ueq,veq⟩ := lDc ι xu φf φi alo common η d unit inf h a degree fin
  have target : (v:U)=((↑(mOG (E:=E) z)⁻¹:U)^a)*(u:U) := by
    apply mOF z nz
    rw [map_mul,map_pow]
    exact veq
  have umf : (u:U)∈fBj E true z false := u.property
  have vmi : (v:U)∈fBj E true z true := v.property
  exact ⟨(u:U),mOW (E:=E) a z (u:U) umf (target ▸ vmi),
    ueq.trans (congrArg (·*η) (ev false h).symm)⟩
end
end fAU.fDk
section
section Merged_R6960CollisionMarkedAxisWord
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fAR Polynomial Algebra Module
open fA6
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
variable {E : Type} [Field E] [Algebra fAK E]
local instance mQ2 (z:L) : CommRing (ajz E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
local instance mQ3 [Algebra (Plane L) E] (z:L) : CommRing (Fiber E z) :=
  @Ideal.Quotient.commRing (↥(Order L E)) ((Order L E).toCommRing) (fDX E z)
private def mQ1 (b:PowerBasis fAK E) :
    let : Algebra (FractionRing (Plane L)) E := mOt false
    PowerBasis (FractionRing (Plane L)) E := by
  let : Algebra (FractionRing (Plane L)) E := mOt false
  let m := mOu (E:=E) false b.basis
  exact { gen := b.gen, dim := b.dim, basis := m.val
          basis_eq_pow := fun i=>(m.property i).trans (b.basis_eq_pow i) }
def mQP (P:fDl.fDq) (pn:fDH P≠0) (g:E)
    (root : let : Algebra (Plane L) E := mOz false; aeval g (fDH P)=0) : Tor E := by
  let : Algebra (Plane L) E := mOz false
  let : Algebra (FractionRing (Plane L)) E := mOt false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := mOC false
  exact fBJ E (reference true false)
    (mOB false (fDU (fDH P) g pn root))
def mQQ (P:fDl.fDq) (z:L) (S:(Polynomial L)) : Tor E :=
  a6O E true false ((fDH P).leadingCoeff.eval (C z)*S)
theorem mQN [FiniteDimensional fAK E] (p:ℕ)
    [CharP (FractionRing (Polynomial L)) p]
    (P:fDl.fDq) (pn:fDH P≠0)
    (aaS:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis fAK E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := mOz false; aeval b.gen (fDH P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (aqL:fA2.fDo P z S) :
    ∃ η:mOl (E:=E) z, IsReduced (mOl (E:=E) z) ∧ η^2=η ∧ η≠0 ∧
      mOE (E:=E) z (red E true z
        (mQP P pn b.gen root-mQQ P z S))*η=0 := by
  let : Algebra (Plane L) E := mOz false
  let : Algebra (FractionRing (Plane L)) E := mOt false
  let : SMul (Plane L) (FractionRing (Plane L)) :=
    (inferInstance : Algebra (Plane L) (FractionRing (Plane L))).toSMul
  let : IsScalarTower (Plane L) (FractionRing (Plane L)) E := mOC false
  let c := mQ1 b
  let : FiniteDimensional (FractionRing (Plane L)) E := Module.Finite.of_basis c.basis
  let G := mOw (E:=E) false z nz
  let q := (fDH P).integralNormalization.map (fDy z)
  let g := G.val
  obtain ⟨e,H,_,sep,_,_,_,_,idem,nonzero,_,kills⟩ :=
    fDK p P aaS small c dim root z S aqL
  let η := g (e (AdjoinRoot.mk q H))
  have r : IsReduced (AdjoinRoot q) := fDW q sep
  let f := g.symm.trans e.toRingEquiv.symm
  have redV : IsReduced (mOl (E:=E) z) := by
    constructor
    intro x hx
    apply f.injective
    rw [map_zero]
    exact r.eq_zero _ (hx.map f.toRingHom)
  refine ⟨η,redV,?_,fun h=>nonzero (g.map_eq_zero_iff.mp h),?_⟩
  · exact (map_pow g _ 2).symm.trans (congrArg g idem)
  let y := (fDH P).leadingCoeff.eval (C z)*S
  let U := ajz E true z
  let V := mOn (E:=E) z
  let K := FractionRing (Polynomial L)
  let a := fDU (fDH P) b.gen pn root
  let φ := mOq (E:=E) false z nz
  have wordVal : fDy z (fDH P).leadingCoeff*fA2.incl S=
      algebraMap (Polynomial L) K y := by
    rw [map_mul]
    rfl
  have kills' : ((1 ⊗ₜ[(Polynomial L)] quotientMap E z a : V)-algebraMap (Polynomial L) V y)*
      e (AdjoinRoot.mk q H)=0 := by
    rw [wordVal] at kills
    exact kills
  have auA := congrArg g kills'
  rw [map_mul,map_sub,map_zero,G.property.1,mOx,φ.property.2.1] at auA
  change (mOE (E:=E) z (red E true z (mQP P pn b.gen root))-
    mOE (E:=E) z (red E true z (mQQ P z S)))*η=0 at auA
  change mOE (E:=E) z (Ideal.Quotient.mk (fBd E true z)
    (mQP P pn b.gen root-mQQ P z S))*η=0
  rw [map_sub,map_sub]
  exact auA
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisWord
section Merged_R6960CollisionMarkedAxisFamily
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open a6C (L)
open fAW (fAK)
open fA0 fA7 fA6 fDn Polynomial
open lBX Finset Module
open scoped fAU.fDk fAU.fA7 Polynomial TensorProduct
open fAU.fDk (mQS mQR)
variable {E : Type} [Field E] [Algebra fAK E] [FiniteDimensional fAK E]
  [Algebra.IsSeparable fAK E]
local instance mQU (z:L) : CommRing (ajz E true z) :=
  @Ideal.Quotient.commRing (Tor E) inferInstance (fBd E true z)
theorem mQM (p:ℕ) [CharP L p] [CharP (FractionRing (Polynomial L)) p]
    (P:fDl.fDq) (pn:fDH P≠0)
    (aaS:2≤P.natDegree) (small:P.natDegree<p)
    (b:PowerBasis fAK E) (dim:b.dim=P.natDegree)
    (root : let : Algebra (Plane L) E := mOz false; aeval b.gen (fDH P)=0)
    (z:L) (nz:z≠0) (S:(Polynomial L)) (aqL:fA2.fDo P z S) (s:ℕ)
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:mPH (E:=E) false=Ideal.span {δf})
    (di:mPH (E:=E) true=Ideal.span {δi})
    [DecidableEq L]
    (gi:(Bivariate.swap δi).trailingCoeff.eval z≠0) :
    (mOK (Bivariate.swap δf)).map (evalRingHom z)≠0 ∧
    ∃ d:(Polynomial L), d≠0 ∧ d^2∣δf.eval (C z) ∧
      (∀ x∈d.roots,2≤((mOK (Bivariate.swap δf)).map (evalRingHom z)).rootMultiplicity x) ∧
      ∃ v:Fin (s+1-d.natDegree)→ajz E true z,
        LinearIndependent L v ∧
        (∀i,fD5 (E:=E) s z (v i)) ∧
        ∀i,red E true z (mQP P pn b.gen root-mQQ P z S)*v i=0 := by
  classical
  let U := ajz E true z
  let V := mOl (E:=E) z
  let ρ := mOE (E:=E) z
  obtain ⟨η,reduced,idem,nonzero,kills⟩ := mQN p P pn aaS small b dim root z nz S aqL
  let : IsReduced V := reduced
  have size : finrank fAK E<p := by rw [b.finrank,dim]; exact small
  obtain ⟨gf,d,dn,dsquare,dsupport,clearF⟩ := mPF (E:=E) p size z nz δf nf df
  obtain ⟨D,d0,clearI⟩ := mPG (E:=E) p size z nz δi ni di gi
  let J := Fin (s+1-d.natDegree)
  let h (i:J) : (Polynomial L) := d*Polynomial.X^i.val
  have degree (i:J) : (h i).natDegree≤s := by
    unfold h
    rw [natDegree_mul dn (pow_ne_zero _ Polynomial.X_ne_zero),natDegree_X_pow]
    have lt := i.isLt
    change i.val<s+1-d.natDegree at lt
    omega
  obtain ⟨a,am,ae⟩ := clearF η idem
  have mQT (i:J) : ∃ v∈fBj E true z false,
      ρ v=ρ (fB7 E true z false (h i))*η := by
    let c := fB7 E true z false (Polynomial.X^i.val)
    refine ⟨c*a,(fAU.fDk.mQR (E:=E) false z).mul_mem
      (fAU.fDk.mQS false z nz _) am,?_⟩
    rw [map_mul,ae]
    change ρ (fB7 E true z false (Polynomial.X^i.val))*_=
      ρ (fB7 E true z false (d*Polynomial.X^i.val))*η
    rw [map_mul,map_mul]
    ring
  choose v vreg vvalue using fun i:J=>mQV z nz η (h i) D s (degree i) d0
    (mQT i) (clearI η idem)
  refine ⟨gf,d,dn,dsquare,dsupport,v,?_,vreg,?_⟩
  · have units_poly (w:(Polynomial L)) (wne:w≠0) : IsUnit (ρ (fB7 E true z false w)) := by
      let : Algebra (Plane L) E := mOz false
      let R := (Polynomial L)
      let K := FractionRing R
      let W := mOn (E:=E) z
      let e := (mOw (E:=E) false z nz).val
      rw [←mOx (E:=E) false z nz w]
      have wu := IsUnit.mk0 (algebraMap R K w) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr wne)
      change IsUnit (e (algebraMap R W w))
      rw [IsScalarTower.algebraMap_apply R K W]
      let jW : K→+*W := Algebra.TensorProduct.includeLeftRingHom (R:=R) (A:=K) (B:=Fiber E z)
      have out : IsUnit ((e.toRingHom.comp jW) (algebraMap R K w)) := RingHom.isUnit_map (e.toRingHom.comp jW) wu
      exact out
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    let H : (Polynomial L) := ∑ j:J,Polynomial.monomial j.val (c j)
    let f : (Polynomial L)→+*V := ρ.comp (fB7 E true z false)
    have HC (q:L) : f (C q)=ρ (algebraMap L U q) := by
      change ρ (fB7 E true z false (C q))=_
      rw [mOH,eval₂_C]
    have eq : f (d*H)*η=0 := by
      have auA := congrArg ρ zero
      rw [map_sum,map_zero] at auA
      unfold H
      rw [mul_sum,map_sum,Finset.sum_mul]
      apply Eq.trans _ auA
      apply Finset.sum_congr rfl
      intro j _
      rw [←C_mul_X_pow_eq_monomial]
      have changePoly : d*(C (c j)*Polynomial.X^j.val)=C (c j)*h j := by dsimp [h]; ring
      rw [changePoly,map_mul,HC]
      change ρ (algebraMap L U (c j))*ρ (fB7 E true z false (h j))*η =
        ρ (algebraMap L U (c j)*v j)
      rw [map_mul ρ,show ρ (v j)=ρ (fB7 E true z false (h j))*η from vvalue j]
      ring
    have Hzero : H=0 := by
      by_contra Hn
      have u : IsUnit (f (d*H)) := units_poly _ (mul_ne_zero dn Hn)
      obtain ⟨u,hu⟩ := u
      have k := congrArg (fun x:V=>(↑u⁻¹:V)*x) eq
      rw [mul_zero,←mul_assoc,←hu,Units.inv_mul,one_mul] at k
      exact nonzero k
    have c0 := congrArg (fun f:(Polynomial L)=>f.coeff i.val) Hzero
    simp only [H,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,←Fin.ext_iff,coeff_zero] at c0
    have val : (∑ j:J, if j=i then c j else 0)=c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne; simp [ne]
      · simp
    exact val.symm.trans c0
  · intro i
    apply mOF z nz
    rw [map_mul,map_zero,vvalue]
    calc _ = (ρ (red E true z (mQP P pn b.gen root-mQQ P z S))*η)*
          ρ (fB7 E true z false (h i)) := by ring
         _ = _ := by rw [kills,zero_mul]
end
end fAU.fDk
end Merged_R6960CollisionMarkedAxisFamily
end
section
section Merged_R6960CollisionMarkedGlobalSum
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDk
noncomputable section
open Polynomial LaurentPolynomial lBX Finset
open scoped Polynomial BigOperators
private theorem mQY {R:Type} [CommRing R] [IsDomain R]
    (δf δi:(Polynomial R)) (nf:δf≠0) (c:R) (m:ℤ)
    (lEi:δf.toLaurent=LaurentPolynomial.C c*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m := by
  let n : ℤ := δf.natDegree
  have left : δf.toLaurent.coeff n≠0 := Finsupp.mem_support_iff.mp (by
    rw [support_coeff_toLaurent]
    exact Finset.mem_map.mpr ⟨_,natDegree_mem_support_of_nonzero nf,rfl⟩)
  by_contra! bad
  change m<n at bad
  have right : δi.toLaurent.coeff (-(n-m))=0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [support_coeff_toLaurent]
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    change (j:ℤ)=-(n-m) at hj
    omega
  have eq := congrArg (fun f:LaurentPolynomial R=>f.coeff n) lEi
  rw [←single_eq_C_mul_T,AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n-m) (by intro v _; omega),
    invert_apply,right,mul_zero] at eq
  exact left eq
theorem mQ0 {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (lEi:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent) :
    (δf.natDegree:ℤ)≤m ∧ (δi.natDegree:ℤ)≤m := by
  refine ⟨mQY δf δi nf (C c) m lEi,?_⟩
  have ni : δi≠0 := by
    rintro rfl
    apply nf
    exact Polynomial.toLaurent_injective (by simpa only [map_zero,mul_zero] using lEi)
  have aCr := congrArg (invert (R:=(Polynomial k))) lEi
  rw [map_mul,map_mul,invert_C,invert_T,involutive_invert] at aCr
  have mirror : δi.toLaurent=LaurentPolynomial.C (Polynomial.C c⁻¹)*T m*invert δf.toLaurent := by
    rw [aCr]
    calc _ = (LaurentPolynomial.C (Polynomial.C c⁻¹) * LaurentPolynomial.C (Polynomial.C c)) *
              (T m * T (-m)) * δi.toLaurent := by
                 rw [←map_mul,←map_mul,inv_mul_cancel₀ cn,map_one,map_one,←T_add,add_neg_cancel,T_zero,one_mul,one_mul]
         _ = _ := by ring
  exact mQY δi δf ni (C c⁻¹) m mirror
theorem mQZ {k:Type} [Field k]
    (δf δi:(Polynomial (Polynomial k))) (nf:δf≠0) (c:k) (cn:c≠0) (m:ℤ)
    (lEi:δf.toLaurent=LaurentPolynomial.C (Polynomial.C c)*T m*invert δi.toLaurent)
    (z:k) (good:δf.map (evalRingHom z)≠0)
    (df di:(Polynomial k)) (af:Associated df (δf.map (evalRingHom z))) (ai:Associated di (δi.map (evalRingHom z)))
    (G:LaurentPolynomial k) (unit:IsUnit G) (trace:invert di.toLaurent=G^2*df.toLaurent)
    (s:ℕ) (measure:G.degree=((-(s:ℤ):ℤ):WithBot ℤ)) :
    δf.natDegree≤2*s ∧ δi.natDegree≤2*s := by
  obtain ⟨d,gdeg,exponent⟩ := lDu δf δi c cn m lEi
    (evalRingHom z) good df di af ai G unit trace
  have d_eq := WithBot.coe_injective (gdeg.symm.trans measure)
  obtain ⟨f,i⟩ := mQ0 δf δi nf c cn m lEi
  omega
theorem mQX {k:Type} [Field k] [IsAlgClosed k] [DecidableEq k]
    (p:ℕ) [CharP (FractionRing (Polynomial k)) p]
    (δ:(Polynomial (Polynomial k))) (nz:δ≠0) (s t:ℕ)
    (xc:fDl.height δ≤2*s) (zc:δ.natDegree≤2*t) (tame:2*s<p)
    (U:Finset k) (idx:k→(Polynomial k))
    (good:∀z∈U,(mOK (Bivariate.swap δ)).map (evalRingHom z)≠0)
    (support:∀z∈U,∀x∈(idx z).roots,
      2≤((mOK (Bivariate.swap δ)).map (evalRingHom z)).rootMultiplicity x)
    (square:∀ z∈U,(idx z)^2∣δ.eval (Polynomial.C z)) :
    (∑ z∈U,(idx z).natDegree)≤8*s*t := by
  let D := Bivariate.swap δ
  have nD : D≠0 := (map_ne_zero_iff Bivariate.swap.toRingHom Bivariate.swap.injective).mpr nz
  have xD : D.natDegree≤2*s := xc
  have zD : fDl.height D≤2*t := by
    change (Bivariate.swap (Bivariate.swap δ)).natDegree≤2*t
    rwa [Bivariate.swap_swap_apply]
  have small : (mOK D).natDegree<p :=
    (natDegree_le_of_dvd (mPM D nD) nD).trans_lt (xD.trans_lt tame)
  have sep := mJw.mN0 p (mPN D) small
  apply mOM D nD sep U good idx support ?_ xD zD
  intro z hz
  have eq : δ.eval (Polynomial.C z)=D.map (evalRingHom z) := by
    simpa only [D,Bivariate.swap_swap_apply] using fA2.fDs D z
  exact eq ▸ square z hz
end
end fAU.fDk
end Merged_R6960CollisionMarkedGlobalSum
section Merged_R6960MarkedActualCount
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace fAU.fDn
open a6C (L)
open fAW (fAK Scalar)
open fDk fA0 fA6 fA7
open fD7 Polynomial Finset Algebra Module Submodule
open scoped Polynomial BigOperators fAU.fDn fAU.fA7
open fAU.fA7 (fBB)
variable {E:Type} [Field E] [Algebra fAK E] [FiniteDimensional fAK E] [Algebra.IsSeparable fAK E]
local notation "aE" => algebraMap fAK E
theorem mQO (p:ℕ) [CharP L p] [CharP Scalar p] [DecidableEq L]
    (P:fDl.fDq) (pn:fDH P≠0) (lo:2≤P.natDegree) (hi:P.natDegree<p)
    (b:PowerBasis fAK E) (dim:b.dim=P.natDegree)
    (root:let : Algebra (Plane L) E := mOz false; aeval b.gen (fDH P)=0)
    (s t:ℕ) (positive:0<s) (tame:2*s<p) (agK:ajS E (s-1) (s+s*t))
    (δf δi:Plane L) (nf:δf≠0) (ni:δi≠0)
    (df:mPH (E:=E) false=Ideal.span {δf}) (di:mPH (E:=E) true=Ideal.span {δi})
    (xc:fDl.height δf≤2*s) (zc:δf.natDegree≤2*t)
    (U:Finset L) (nz:∀z∈U,z≠0) (words:L → Polynomial L) (aqL:∀z∈U,fA2.fDo P z (words z))
    (boundary:∀z∈U,(Bivariate.swap δi).trailingCoeff.eval z≠0)
    (vertical:∀(m:ℕ)(v:Fin m→E),(∀j,aga E (s-1) U (v j))→
      finrank Scalar (span Scalar (Set.range v))+s≤P.natDegree*s) :
    U.card≤9*P.natDegree*t+P.natDegree*(P.natDegree-1) := by
  classical
  let ord:=mQP P pn b.gen root
  let word (z:L):Tor E:=mQQ P z (words z)
  have one (z:U):=(mQM (E:=E) p P pn lo hi b dim root z.val (nz _ z.property) (words z)
    (aqL _ z.property) (s-1) δf δi nf ni df di (boundary _ z.property))
  choose good d dn square support v indep reg kills using one
  let index (z:L):(Polynomial L):=if hz:z∈U then d ⟨z,hz⟩ else 1
  have sum:=mQX p δf nf s t xc zc tame U index (fun z hz=>good ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact support ⟨z,hz⟩)
    (fun z hz=>by rw [show index z=d ⟨z,hz⟩ from dif_pos hz];exact square ⟨z,hz⟩)
  let J (z:U):=Fin (s-1+1-(d z).natDegree)
  obtain ⟨m,f,li,aFJ,lifts⟩:=mQq (E:=E) (s-1) (s+s*t) agK U nz J v reg indep ord word kills
  let raw:=fDH P
  let a:=mQA raw.leadingCoeff
  have scale : (ord:E)=aE a*b.gen := rfl
  have aa : Function.Injective mQA:=Subtype.val_injective.comp (oriented true false).injective
  have an : a≠0 := (map_ne_zero_iff _ aa).mpr (leadingCoeff_ne_zero.mpr pn)
  have rr : raw.eval₂ ((algebraMap fAK E).comp mQA) b.gen=0 := root
  have fDU : raw.integralNormalization.eval₂ ((algebraMap fAK E).comp mQA) (ord:E)=0 := by
    let j:Plane L→+*E:=(algebraMap fAK E).comp mQA
    letI := j.toAlgebra
    exact integralNormalization_aeval_eq_zero (z:=b.gen) (show aeval b.gen raw=0 from rr)
      (fun a h=>((algebraMap fAK E).injective.comp aa) (h.trans (map_zero j).symm))
  have wordBase (z:L) (_:z∈U):∃w:fAK,(word z:E)=aE w := by
    let w:=raw.leadingCoeff.eval (C z)*words z
    refine ⟨mQA (C w),?_⟩
    have eq:=fAU.fA7.fBB E true false w
    exact congrArg (fun v:Tor E=>(v:E)) eq.symm
  obtain ⟨r,bjx,rank,dimBound,orbit⟩:=mQz f li (s-1) U nz ord word aFJ b
    (Algebra.IsSeparable.isSeparable fAK b.gen) a an scale raw.integralNormalization fDU
    (fun z hz=>fDG z P _ p (by omega) hi (aqL z hz)) wordBase
  have rle := vertical m f (fun j=>(aFJ j).1)
  rw [←rank] at rle
  let ajE:=∑z∈U,(index z).natDegree
  have amX :
      U.card*s≤ajE+∑z:U,Fintype.card (J z) := by
    rw [show U.card*s=∑z:U,s from (by simp)]
    have hLr := Finset.sum_le_sum (s:=Finset.univ) (fun (z:U) _=>
      show s≤(index z.val).natDegree+Fintype.card (J z) from by
        rw [show index z.val=d z from dif_pos z.property]
        change s≤(d z).natDegree+Fintype.card (Fin (s-1+1-(d z).natDegree))
        rw [Fintype.card_fin];omega)
    rw [Finset.sum_add_distrib] at hLr
    have matched : ∑ z:U,(index z.val).natDegree=ajE := by
      change ∑ z∈U.attach,(index z.val).natDegree=_
      exact Finset.sum_attach U (fun a=>(index a).natDegree)
    rwa [matched] at hLr
  rw [dim] at orbit
  rw [Fintype.card_fin] at dimBound
  apply agx (ajE:=ajE) (obstructions:=s+s*t) (agv:=s) (meromorphic:=m) (rank:=r) (pole:=bjx)
    positive (by omega) rle sum le_rfl le_rfl _ dimBound orbit
  omega
end fAU.fDn
end
end Merged_R6960MarkedActualCount
end

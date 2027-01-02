import ProximityPrize.SubmissionLower.SliceParameterRing
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace dHv
noncomputable section
open K1 a6C dHs dHt dHu
open scoped Polynomial
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
abbrev dJi(R:dHG C₀ J g):=R.equation.map (dIC C₀)
instance (R:dHG C₀ J g):Fact (Irreducible (dJi (C₀:=C₀) R)):=⟨R.irreducible⟩
abbrev dHI(R:dHG C₀ J g):=AdjoinRoot (dJi (C₀:=C₀) R)
def dIt(R:dHG C₀ J g):dHH →+* dHI (C₀:=C₀) R:=
 (AdjoinRoot.mk (dJi (C₀:=C₀) R)).comp (dIu C₀)
def dJr(R:dHG C₀ J g):dHl C₀ →+* dHI (C₀:=C₀) R:=
 (AdjoinRoot.of (dJi (C₀:=C₀) R)).comp (dIB C₀)
structure tUa(R:dHG C₀ J g) (z:K) (S:(Polynomial K)) where
 V:ValuationSubring (dHI (C₀:=C₀) R)
 aB9:dHH →+* V
 dKG:V.toSubring.subtype.comp aB9=dIt (C₀:=C₀) R
 tUz:(IsLocalRing.residue V).comp aB9 =
  ((IsLocalRing.residue V).comp (aB9.comp MvPolynomial.C)).comp (lFZ z S)
def tUa.fx{R:dHG C₀ J g}{z:K}{S:(Polynomial K)}(M:tUa (C₀:=C₀) R z S):
  FX →+* M.V:=
 M.aB9.comp MvPolynomial.C
def tUa.constant{R:dHG C₀ J g}{z:K}{S:(Polynomial K)}(M:tUa (C₀:=C₀) R z S):
  L →+* M.V:=
 M.fx.comp (algebraMap L FX)
def tUa.tT9{R:dHG C₀ J g}{z:K}{S:(Polynomial K)}
  (M:tUa (C₀:=C₀) R z S):Prop:=
 ∀(a:dHl C₀) (ha:dJr (C₀:=C₀) R a∈M.V),
  ∃c:L,IsLocalRing.residue M.V ⟨dJr (C₀:=C₀) R a,ha⟩ =
   IsLocalRing.residue M.V (M.constant c)
end
end dHv
end
section
set_option autoImplicit false
namespace dJQ
noncomputable section
open a6C dHu MvPolynomial
open scoped TensorProduct
abbrev Base{n:ℕ} (B:Ideal (dHi n)):=dHi n ⧸ B
abbrev dJ1(n:ℕ):=FractionRing (dJW n)
abbrev dJJ{n:ℕ} (B:Ideal (dHi n)):=
 dJ1 n ⊗[FX] Base B
scoped instance uHv {n : ℕ} (B : Ideal (dHi n)) :
  CommRing (dJJ B):=
 Algebra.TensorProduct.instCommRing (R:=FX) (A:=dJ1 n) (B:=Base B)
scoped instance uHw {n : ℕ} (B : Ideal (dHi n)) :
  CommSemiring (dJJ B):=
 Algebra.TensorProduct.instCommSemiring (R:=FX) (A:=dJ1 n) (B:=Base B)
def dKB{n:ℕ}(B:Ideal (dHi n)):Base B →ₐ[FX] dJJ B:=
 Algebra.TensorProduct.includeRight
def dK3{n:ℕ}(B:Ideal (dHi n)):
  MvPolynomial (Fin n) (dJ1 n) →ₐ[dJ1 n] dJJ B:=
 MvPolynomial.aeval (R:=dJ1 n) (S₁:=dJJ B)
  (fun i:Fin n=>dKB B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
def dK2{n:ℕ}(B:Ideal (dHi n))(d:ℕ):
  Submodule (dJ1 n) (dJJ B):=
 (restrictTotalDegree (Fin n) (dJ1 n) d).map (dK3 B).toLinearMap
def dKF{n:ℕ}(B:Ideal (dHi n)):dJJ B:=
 ∑i:Fin n,(algebraMap (dJW n) (dJ1 n) (MvPolynomial.X i)) •
  dKB B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i)))
variable{F A:Type} [Field F][CommRing A][Algebra F A]
def dLd(a:A)(W:Submodule F A):ℕ→ Submodule F A
 | 0=>W
 | k+1=>W⊔(dLd a W k).map (LinearMap.mulLeft F a)
instance (a:A) (W:Submodule F A) [Module.Finite F W] (k:ℕ):
  Module.Finite F (dLd a W k):=by
 induction k with
 | zero=>exact ‹Module.Finite F W›
 | succ k ih=>
  let:=ih
  change Module.Finite F ↥(W⊔(dLd a W k).map (LinearMap.mulLeft F a))
  infer_instance
instance {n:ℕ} (B:Ideal (dHi n)) (d:ℕ):
  Module.Finite (dJ1 n) (dK2 B d):=by
 unfold dK2
 infer_instance
end
end dJQ
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace dHu
noncomputable section
open K1 a6C dHs dHt
open scoped Polynomial
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g:ℕ),
  J.IsPrime→J.comap dLl=lPy C₀ →
  Module.Finite SeedField (lE4 J) →
  Module.finrank SeedField (lE4 J)=C₀.totalDegree*g→0<g →
  Nonempty (dHG C₀ J g)
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g:ℕ)
  (R:dHG C₀ J g)(T:Finset K)(z:K→K)(s:K→(Polynomial K)),
  (∀γ∈T,lEW J (z γ) (s γ)) →
  ∃(n:ℕ) (A:dHj R n) (t:K→Fin n→ L),
   (∀γ∈T,dJ5 (z γ) (t γ)∈MvPolynomial.zeroLocus FX (dHW (C₀:=C₀) A)) ∧
   (∀γ∈T,dKR (t γ) (s γ)∈MvPolynomial.zeroLocus FX (dHZ (C₀:=C₀) A)) ∧
   (∀γ∈T,(specialize A.equation (t γ)).eval (a7X (s γ))=0)
def c3:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g H n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  0<g→Module.Finite SeedField (dHJ J) →
  Module.finrank SeedField (dHJ J)≤H→dHf (dHW (C₀:=C₀) A) H
def c4:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g H n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  dHf (dHW (C₀:=C₀) A) H→Module.Finite SeedField (dHJ J) →
  Module.finrank SeedField (dHJ J)≤H →
  (MvPolynomial.affineHilbertPolynomial (dHZ (C₀:=C₀) A)).natDegree≤1 ∧
  uHu (dHZ (C₀:=C₀) A) (g*H) H
def c5:Prop:=
 ∀(n H:ℕ) (B:Ideal (dHi n)),B.IsPrime→dHf B H →
  ∀(q:dJW n),dK5 n q∉B →
  ∀(V:Finset K) (pt:K→Fin 2 ⊕ Fin n→FX),Set.InjOn pt (V:Set K) →
   (∀γ∈V,pt γ∈MvPolynomial.zeroLocus FX B ∧
    MvPolynomial.aeval (pt γ) (dK5 n q)=0) →
   V.card≤q.totalDegree*H
end
end dHu
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace dHy
noncomputable section
open K1 a6C dHs dHt dHu
open scoped Polynomial
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
abbrev dJl(R:dHG C₀ J g):=R.equation.map (dIC C₀)
abbrev dHI(R:dHG C₀ J g):=AdjoinRoot (dJl (C₀:=C₀) R)
instance (R:dHG C₀ J g):Fact (Irreducible (dJl (C₀:=C₀) R)):=
 ⟨R.irreducible⟩
scoped instance dJs (C₀ : dHo) [Fact (Irreducible C₀)] :
  Algebra FX (dHn C₀):=(dIi C₀).toAlgebra
abbrev dHg{R:dHG C₀ J g} (A:dHj R n):=
 dHi n ⧸ dHW (C₀:=C₀) A
def baseEmbedding{R:dHG C₀ J g}(A:dHj R n):
  dHg (C₀:=C₀) A →ₐ[FX] dHn C₀:=
 Ideal.kerLiftAlg {
  toRingHom:=dHX (C₀:=C₀) A
  commutes' a:=MvPolynomial.eval₂Hom_C _ _ a }
def dI9(R:dHG C₀ J g):
  (dHH ⧸ J) →ₐ[FX] dHI (C₀:=C₀) R:=
 Ideal.Quotient.liftₐ J
  { toRingHom:=(AdjoinRoot.mk (dJl (C₀:=C₀) R)).comp (dIu C₀)
    commutes' a:=by
     change ((AdjoinRoot.mk (dJl (C₀:=C₀) R)).comp (dIu C₀)) (MvPolynomial.C a) =
      algebraMap FX (dHI (C₀:=C₀) R) a
     rw[RingHom.comp_apply,dIu,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,AdjoinRoot.mk_C]
     exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=dJl (C₀:=C₀) R)).symm a }
  (fun f hf=>by
   rw[R.contraction] at hf
   exact(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {dJl (C₀:=C₀) R})).mpr hf)
def dIx{R:dHG C₀ J g}(A:dHj R n):
  (SourceRing n ⧸ dHZ (C₀:=C₀) A) →ₐ[FX] dHI (C₀:=C₀) R:=
 Ideal.Quotient.liftₐ (dHZ (C₀:=C₀) A)
  { toRingHom:=(AdjoinRoot.mk (dJl (C₀:=C₀) R)).comp (dHY (C₀:=C₀) A)
    commutes' a:=by
     change ((AdjoinRoot.mk (dJl (C₀:=C₀) R)).comp (dHY (C₀:=C₀) A)) (MvPolynomial.C a) =
      algebraMap FX (dHI (C₀:=C₀) R) a
     rw[RingHom.comp_apply,dHY,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,AdjoinRoot.mk_C]
     exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=dJl (C₀:=C₀) R)).symm a }
  (fun _ hf=>(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {dJl (C₀:=C₀) R})).mpr hf)
open scoped TensorProduct
abbrev dHE{ι:Type} (offset:ι):={i:ι // i≠offset}
abbrev dHp(k ι:Type) [Field k]:=FractionRing (MvPolynomial ι k)
def dIv{k ι:Type} [Field k](i:ι):dHp k ι:=
 algebraMap (MvPolynomial ι k) (dHp k ι) (MvPolynomial.X i)
def dIT{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(u:MvPolynomial (dHE offset) A):
  MvPolynomial ι k →+* MvPolynomial (dHE offset) A:=by
 classical
 exact MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k A))
  (fun i=>if hi:i= offset then u else MvPolynomial.X ⟨i,hi⟩)
abbrev dIR{k ι A:Type} [Field k] [CommRing A] [Algebra k A]
  (offset:ι)(u:MvPolynomial (dHE offset) A):
  Algebra (MvPolynomial ι k) (MvPolynomial (dHE offset) A):=
 (dIT (k:=k) offset u).toAlgebra
abbrev dHq(k:Type) [Field k] {ι A:Type} [CommRing A] [Algebra k A]
  (offset:ι)(u:MvPolynomial (dHE offset) A):=
 letI:=dIR (k:=k) offset u
 dHp k ι ⊗[MvPolynomial ι k] MvPolynomial (dHE offset) A
def dIb{k ι σ:Type} [Field k](offset:ι)
  (u:MvPolynomial (dHE offset) (MvPolynomial σ k)):
  MvPolynomial σ (dHp k ι):=
 MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap k (dHp k ι)))
   (fun i=>MvPolynomial.C (dIv i.val)) u -
  MvPolynomial.C (dIv offset)
abbrev dHF{k ι σ:Type} [Field k] (offset:ι)
  (I:Ideal (MvPolynomial σ k))(u:MvPolynomial (dHE offset) (MvPolynomial σ k)):=
 MvPolynomial σ (dHp k ι) ⧸
  (I.map (MvPolynomial.map (algebraMap k (dHp k ι)))⊔Ideal.span {dIb offset u})
def dJd{n:ℕ}{A:Type} [CommRing A](x:Fin n→ A):
  MvPolynomial (dHE (none:Option (Fin n))) A:=
 ∑i,MvPolynomial.X ⟨some i,Option.some_ne_none i⟩*MvPolynomial.C (x i)
def dHC(F M:Type)[Field F][AddCommGroup M][Module F M](d:ℕ):Prop:=
 Module.Finite F M∧Module.finrank F M≤d
end
end dHy
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace mlN
set_option autoImplicit false
noncomputable section
open a6C dHt MvPolynomial
abbrev extendedIdeal{n:ℕ} (J:Ideal (SourceRing n)):Ideal (uF9 n):=
 J.map (MvPolynomial.map (algebraMap FX (dHM n)))
abbrev uF5{n:ℕ} (J:Ideal (SourceRing n)):=
 uF9 n ⧸ extendedIdeal J
abbrev box{n:ℕ} (J:Ideal (SourceRing n)) (u v:ℕ):
  Submodule (dHM n) (uF5 J):=
 quotientBidegreeLE (extendedIdeal J) u v
abbrev uGl{n:ℕ} (J:Ideal (SourceRing n)) (q:uF9 n):
  uF5 J:=
 Ideal.Quotient.mk (extendedIdeal J) q
def uF2{n:ℕ}(J:Ideal (SourceRing n))(q:uF9 n)
  (du dv:ℕ):Prop:=
 ∃N:ℕ, ∀u v:ℕ,N≤u→N≤v →
  (∀x∈box J (u+1) v,uGl J q*x∈box J (u+du) (v+dv)→x∈box J u v) ∧
  (∀x∈box J u (v+1),uGl J q*x∈box J (u+du) (v+dv)→x∈box J u v)
end
end mlN
namespace dHt
set_option autoImplicit true
noncomputable section
open K1 a6C dHs Polynomial MvPolynomial Finset
open scoped BigOperators
def c3:Prop:=
 ∀(n a b Dparam Dy:ℕ),0<a→0<b →
  ∀J:Ideal (SourceRing n),J.IsPrime →
   (affineHilbertPolynomial J).natDegree=1→uHu J Dparam Dy →
   affineDegree (mnB a b J)≤((b*Dparam+a*Dy:ℕ):ℚ)
theorem mnJ{σ:Type} [Finite σ]
  {P:Ideal (MvPolynomial σ FX)} [P.IsPrime]
  (B:Finset K)(point:K→σ→FX)(hinj:Set.InjOn point (B:Set K))
  {q:MvPolynomial σ FX}(hq:q∉P)(hlinear:q.totalDegree≤1)
  (hpoints:∀γ∈B,point γ∈zeroLocus FX (P⊔Ideal.span {q}))
  {D:ℕ}(hdim:(affineHilbertPolynomial P).natDegree≤1)
  (hdeg:(affineHilbertPolynomial P).natDegree=1→affineDegree P≤(D:ℚ)):
  B.card≤D:=by
 classical
 let comps:=(P⊔Ideal.span {q}).minimalPrimesFinset
 let slice (Q:Ideal (MvPolynomial σ FX)):=B.filter fun γ=>point γ∈zeroLocus FX Q
 have cover (γ:K) (hγ:γ∈B):∃Q∈comps,γ∈slice Q:=by
  obtain⟨Q,hQ,hγQ⟩:=
   exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ (hpoints γ hγ) (by simp)
  exact⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
   mem_filter.mpr ⟨hγ,hγQ⟩⟩
 have dim (Q:Ideal (MvPolynomial σ FX)) (hQ:Q∈comps):
   (affineHilbertPolynomial Q).natDegree+1=(affineHilbertPolynomial P).natDegree:=
  principalCut_natDegree_affineHilbertPolynomial_add_one hq (Ideal.mem_minimalPrimesFinset.mp hQ)
 by_cases hcurve:(affineHilbertPolynomial P).natDegree=1
 · have local_count (Q:Ideal (MvPolynomial σ FX)) (hQ:Q∈comps):
     ((slice Q).card:ℚ)≤affineDegree Q:=by
    obtain⟨hfinite,hn⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=FX) Q
     (by have:=dim Q hQ;omega)
    let im:=(slice Q).image point
    have hsub:(im:Set _)⊆zeroLocus FX Q:=by
     intro x hx
     obtain⟨γ,hγ,rfl⟩:=mem_image.mp hx
     exact(mem_filter.mp hγ).2
    have h:=Set.ncard_le_ncard hsub hfinite
    rw[Set.ncard_coe_finset,card_image_of_injOn (hinj.mono (filter_subset _ _))] at h
    exact(Nat.cast_le.mpr h).trans hn
   have hsum:B.card≤ ∑Q∈comps,(slice Q).card:=
    (card_le_card fun γ hγ=>mem_biUnion.mpr (cover γ hγ)).trans card_biUnion_le
   have hsumQ:(B.card:ℚ)≤ ∑Q∈comps,((slice Q).card:ℚ):=by exact_mod_cast hsum
   have hbudget:(∑Q∈comps,affineDegree Q)≤affineDegree P:=by
    simpa only[comps,Nat.cast_one,one_mul] using
     principalCut_sum_affineDegree_minimalPrimes_le hq hlinear
   exact_mod_cast hsumQ.trans ((sum_le_sum local_count).trans (hbudget.trans (hdeg hcurve)))
 · have hB:B= ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro γ hγ
    obtain⟨Q,hQ,_⟩:=cover γ hγ
    have:=dim Q hQ
    omega
   simp[hB]
end
end dHt
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
namespace dHv
noncomputable section
section
open K1 a6C dHs dHt dHu
section
open scoped Polynomial BigOperators
set_option maxHeartbeats 800000
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
variable(R:dHG C₀ J g)
def width:ℕ:=
 (Finset.univ.sup fun j:Fin (g+1)=>(R.equation.coeff j).natDegree)+1
abbrev size:=(g+1)*width R
def coeff(i:Fin (size R)):dHl C₀:=
 let jk:=finProdFinEquiv.symm i
 (R.equation.coeff jk.1).coeff jk.2
private theorem tUe(j:Fin (g+1)):
  (R.equation.coeff j).natDegree<width R:=
 Nat.lt_succ_of_le (Finset.le_sup (f:=fun i:Fin (g+1)=>
  (R.equation.coeff i).natDegree) (Finset.mem_univ j))
theorem tUf:∃i,coeff R i≠0:=by
 have hR:R.equation≠0:=by
  intro h
  exact R.irreducible.ne_zero (by simp[h])
 let j:Fin (g+1):=⟨R.equation.natDegree,by rw[R.degree];omega⟩
 let k:Fin (width R):=⟨(R.equation.coeff j).natDegree,tUe R j⟩
 refine⟨finProdFinEquiv (j,k), ?_⟩
 simpa[coeff,j,k,Polynomial.coeff_natDegree] using
  Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR)
private def tUS{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F):(Polynomial F):=
 ∑i:Fin n,Polynomial.monomial (i:ℕ) (v i)
private theorem tUO{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)(k:ℕ):
  (tUS v).coeff k=if h:k<n then v ⟨k,h⟩ else 0:=by
 rw[tUS,Polynomial.finsetSum_coeff]
 split_ifs with h
 · refine(Finset.sum_eq_single (⟨k,h⟩:Fin n) ?_ (fun hn=>(hn (Finset.mem_univ _)).elim)).trans ?_
   · intro b _ hb
     exact Polynomial.coeff_monomial_of_ne _ (fun he=>hb (Fin.ext he.symm))
   · exact Polynomial.coeff_monomial_same _ _
 · exact Finset.sum_eq_zero (fun b _=>
    Polynomial.coeff_monomial_of_ne _ (fun he=>h (he.symm ▸ b.isLt)))
private theorem tUQ{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)
  {k:ℕ}(h:k<n):(tUS v).coeff k=v ⟨k,h⟩:=by
 rw[tUO,dite_eq_left h]
private theorem tUP{F:Type*} [Semiring F]{n:ℕ}(v:Fin n→F)
  {k:ℕ}(h:n≤k):(tUS v).coeff k=0:=by
 rw[tUO,dite_eq_right (Nat.not_lt.mpr h)]
private def l8R:dJL (size R):=
 tUS (n:=g+1) fun j=>
  tUS (n:=width R) fun k=>MvPolynomial.X (finProdFinEquiv (j,k))
private theorem l8S:dJK (l8R R) g:=by
 refine⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ h=>tUP _ h), ?_⟩
 intro j k
 unfold l8R
 by_cases hj:j<g+1
 · rw[tUQ _ hj]
   by_cases hk:k<width R
   · simp[tUQ _ hk]
   · simp[tUP _ (Nat.le_of_not_gt hk)]
 · simp[tUP _ (Nat.le_of_not_gt hj)]
def tUd(ℓ:Fin (size R)→ L):dHl C₀:=
 ∑i,dH9 C₀ (ℓ i)*coeff R i
def tUv(ℓ:Fin (size R)→ L)(h:tUd R ℓ≠0):
  dHj R (size R) where
 coordinate i:=coeff R i/tUd R ℓ
 scale:=Units.mk0 (tUd R ℓ)⁻¹ (inv_ne_zero h)
 equation:=l8R R
 degree:=l8S R
 dKG:=by
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro k
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_C_mul,
   Units.val_mk0]
  by_cases hj:j<g+1
  · let j':Fin (g+1):=⟨j,hj⟩
    rw[l8R,tUQ _ hj]
    by_cases hk:k<width R
    · rw[tUQ _ hk]
      rw[MvPolynomial.eval₂Hom_X']
      simp only[coeff,Equiv.symm_apply_apply,div_eq_mul_inv]
      exact mul_comm _ _
    · rw[tUP _ (Nat.le_of_not_gt hk),
       Polynomial.coeff_eq_zero_of_natDegree_lt
        ((tUe R j').trans_le (Nat.le_of_not_gt hk))]
      rw[map_zero,mul_zero]
  · have hr:R.equation.coeff j=0:=
     Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[R.degree];omega)
    rw[l8R,tUP _ (Nat.le_of_not_gt hj),
     Polynomial.coeff_zero,map_zero,hr,Polynomial.coeff_zero,mul_zero]
 dKn:=by
  intro i
  let jk:=(finProdFinEquiv (m:=g+1) (n:=width R)).symm i
  refine⟨jk.1,jk.2, ?_⟩
  simp only[coeff,jk,div_eq_mul_inv,Polynomial.coeff_C_mul,Units.val_mk0]
  exact mul_comm _ _
 normalized:=by
  refine⟨ℓ, ?_⟩
  simp_rw [←mul_div_assoc]
  rw[←Finset.sum_div]
  exact div_self h
private theorem tUm{F:Type*} [Field F](V:ValuationSubring F)
  {n:ℕ}(a:Fin n→F)(ha:∃i,a i≠0):
  ∃j,a j≠0∧ ∀i,a i/a j∈V:=by
 classical
 obtain⟨i,hi⟩:=ha
 obtain⟨j, -,hj⟩:=Finset.exists_max_image Finset.univ (fun i=>V.valuation (a i))
  ⟨i,Finset.mem_univ _⟩
 have hpos:=(Valuation.pos_iff V.valuation).2 hi
 have hjpos:=hpos.trans_le (hj i (Finset.mem_univ i))
 have hjn:a j≠0:=(Valuation.pos_iff V.valuation).1 hjpos
 refine⟨j,hjn,fun i=>(V.valuation_le_one_iff _).1 ?_⟩
 rw[map_div₀,div_le_iff₀ hjpos,one_mul]
 exact hj i (Finset.mem_univ i)
private theorem tUR{F:Type*} [CommSemiring F]{n:ℕ}
  (a:Fin n→F)(x:F):
  (tUS a).eval x= ∑i:Fin n,x^(i:ℕ)*a i:=by
 rw[tUS,Polynomial.eval_finsetSum]
 simp[Polynomial.eval_monomial,mul_comm]
private theorem tUT{F:Type*} [Semiring F]{n:ℕ}
  (a:Fin n→F)(ha:∃i,a i≠0):tUS a≠0:=by
 obtain⟨i,hi⟩:=ha
 intro h
 have hc:=congrArg (fun p:(Polynomial F)=>p.coeff i) h
 exact hi (by simpa only[tUQ _ i.isLt,Polynomial.coeff_zero]
  using hc)
private theorem tUu{ι:Type*} [Finite ι]{n:ℕ}
  (a:Fin n→dHl C₀)(ha:∃i,a i≠0)
  (b:ι→Fin n→ L)(hb:∀j, ∃i,b j i≠0):
  ∃ℓ:Fin n→ L,(∑i,dH9 C₀ (ℓ i)*a i)≠0 ∧
   ∀j,(∑i,ℓ i*b j i)≠0:=by
 have hF:∀ᶠ x:L in Filter.cofinite,
   (tUS a).eval (dH9 C₀ x)≠0:=by
  have hf:=((Polynomial.finite_setOfPred_isRoot (tUT a ha)).preimage
   (dH9 C₀).injective.injOn).compl_mem_cofinite
  exact Filter.Eventually.mono hf (fun _ h=>by
   simpa only[Set.mem_preimage,Set.mem_ofPred_eq,Polynomial.IsRoot] using h)
 have hL:∀ᶠ x:L in Filter.cofinite, ∀j,
   (tUS (b j)).eval x≠0:=
  Filter.eventually_all.2 fun j=>Polynomial.eventually_eval_ne_zero_cofinite
   (tUT (b j) (hb j))
 obtain⟨x,hx,hy⟩:=(hF.and hL).exists
 refine⟨fun i=>x^(i:ℕ), ?_, ?_⟩
 · rw[tUR] at hx
   simpa only[map_pow] using hx
 · intro j
   rw[←tUR]
   exact hy j
theorem tUg{ι:Type*} [Finite ι](z:ι→K)(S:ι→(Polynomial K))
  (M:∀j,tUa (C₀:=C₀) R (z j) (S j))(hM:∀j,(M j).tT9):
  ∃A:dHj R (size R),
   ∀j i,dJr (C₀:=C₀) R (A.coordinate i)∈(M j).V:=by
 classical
 let a (i:Fin (size R)):=dJr (C₀:=C₀) R (coeff R i)
 have ha:∃i,a i≠0:=by
  obtain⟨i,hi⟩:=tUf R
  exact⟨i,(map_ne_zero (dJr (C₀:=C₀) R)).2 hi⟩
 choose pivot hp hv using fun j=>tUm (M j).V a ha
 let u (j:ι) (i:Fin (size R)):(M j).V:=⟨a i/a (pivot j),hv j i⟩
 have hu (j:ι) (i:Fin (size R)):
   ∃k:L,IsLocalRing.residue (M j).V (u j i) =
    IsLocalRing.residue (M j).V ((M j).constant k):=by
  have he:dJr (C₀:=C₀) R (coeff R i/coeff R (pivot j))=a i/a (pivot j):=by
   simp[a]
  obtain⟨k,hk⟩:=hM j (coeff R i/coeff R (pivot j)) (by rw[he];exact hv j i)
  have hsub:u j i=⟨dJr (C₀:=C₀) R (coeff R i/coeff R (pivot j)),
    by rw[he];exact hv j i⟩:=Subtype.ext he.symm
  exact⟨k,hsub ▸ hk⟩
 choose b hb using hu
 have hb₀ (j:ι):∃i,b j i≠0:=by
  refine⟨pivot j, ?_⟩
  have hu1:u j (pivot j)=1:=Subtype.ext (div_self (hp j))
  intro hzero
  simpa[hzero,hu1] using hb j (pivot j)
 obtain⟨ℓ,hℓ,hℓb⟩:=tUu (coeff R) (tUf R) b hb₀
 refine⟨tUv R ℓ hℓ, ?_⟩
 intro j i
 let d:(M j).V:= ∑k,(M j).constant (ℓ k)*u j k
 have hd:IsUnit d:=by
  apply(IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have he:=(map_ne_zero ((IsLocalRing.residue (M j).V).comp (M j).constant)).2 (hℓb j)
  letI:AddMonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V):=RingHomClass.toMonoidHomClass
  simpa[d,hb j,map_sum,map_mul,RingHom.comp_apply] using he
 have hconst (k:L):((M j).constant k:dHI (C₀:=C₀) R) =
   dJr (C₀:=C₀) R (dH9 C₀ k):=by
  change ((M j).V.toSubring.subtype.comp (M j).aB9)
   (MvPolynomial.C (algebraMap L FX k))=_
  rw[(M j).dKG]
  simp only[dIt,RingHom.comp_apply,dIu,MvPolynomial.eval₂Hom_C,
   AdjoinRoot.mk_C]
  change AdjoinRoot.of (dJi (C₀:=C₀) R) (dIi C₀ (algebraMap L FX k))=_
  unfold dJr
  rw[RingHom.comp_apply]
  congr 1
  rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold dIi IsFractionRing.map
  rw[IsLocalization.map_eq]
  simp[dIB,dIC]
 have hdval:(d:dHI (C₀:=C₀) R)=dJr (C₀:=C₀) R (tUd R ℓ)/a (pivot j):=by
  change (M j).V.toSubring.subtype d=_
  letI:AddMonoidHomClass (↥(M j).V →+* dHI (C₀:=C₀) R) ↥(M j).V (dHI (C₀:=C₀) R):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (↥(M j).V →+* dHI (C₀:=C₀) R) ↥(M j).V (dHI (C₀:=C₀) R):=RingHomClass.toMonoidHomClass
  simp only[d,tUd,map_sum,map_mul,Finset.sum_div,mul_div_assoc]
  exact Finset.sum_congr rfl (fun k _=>congrArg₂ (· * ·) (hconst (ℓ k)) rfl)
 have hdv:=((M j).V.valuation_eq_one_iff d).1 hd
 rw[hdval] at hdv
 have hcancel:dJr (C₀:=C₀) R ((tUv R ℓ hℓ).coordinate i) =
   (a i/a (pivot j))/(dJr (C₀:=C₀) R (tUd R ℓ)/a (pivot j)):=by
  change dJr (C₀:=C₀) R (coeff R i/tUd R ℓ)=_
  rw[map_div₀]
  exact(div_div_div_cancel_right₀ (hp j) _ _).symm
 apply((M j).V.valuation_le_one_iff _).1
 rw[hcancel,map_div₀,hdv,div_one]
 exact(M j).V.valuation_le_one (u j i)
end
section
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
variable{R:dHG C₀ J g}
private def dJ2:FX:=algebraMap (Polynomial L) FX Polynomial.X
private theorem l9m:dIi C₀ dJ2=dIC C₀ Polynomial.X:=by
 unfold dIi dJ2 IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIC]
private theorem dKC(a:L):
  dIi C₀ (algebraMap L FX a)=dIB C₀ (dH9 C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIB,dIC]
private def lUU(n:ℕ):dJX n →+* SourceRing n:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L FX))
  (fun i=>MvPolynomial.X (some i))
private def tUh{n:ℕ}(A:dHj R n):SourceRing n:=
 A.equation.eval₂ (Polynomial.eval₂RingHom (lUU n) (MvPolynomial.C dJ2))
  (MvPolynomial.X none)
private theorem tUj{n:ℕ}(A:dHj R n):
  tUh A∈dHZ (C₀:=C₀) A:=by
 let F:=dHn C₀
 let e:=MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate
 have hp:(dHY (C₀:=C₀) A).comp (lUU n) =
   (Polynomial.C:F →+* (Polynomial F)).comp ((dIB C₀).comp e):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[lUU,dHY,dKC,e]
  · intro i
    simp[lUU,dHY,e]
 have hx:(dHY (C₀:=C₀) A).comp (Polynomial.eval₂RingHom (lUU n)
   (MvPolynomial.C dJ2)) =
   (Polynomial.C:F →+* (Polynomial F)).comp ((dIC C₀).comp (Polynomial.mapRingHom e)):=by
  apply Polynomial.ringHom_ext
  · intro a
    simpa[dIB] using RingHom.congr_fun hp a
  · simp[dHY,l9m]
 change dHY (C₀:=C₀) A (tUh A)∈Ideal.span {dJi (C₀:=C₀) R}
 rw[tUh,Polynomial.hom_eval₂,hx]
 have hy:dHY (C₀:=C₀) A (MvPolynomial.X none)=Polynomial.X:=by simp[dHY]
 rw[hy]
 change (A.equation.map ((dIC C₀).comp (Polynomial.mapRingHom e)))∈_
 rw[←Polynomial.map_map,A.dKG,Polynomial.map_mul,Polynomial.map_C]
 exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
private theorem tUi{n:ℕ}(A:dHj R n)
  (t:Fin n→ L)(S:(Polynomial K)):
  MvPolynomial.eval (dKR t S) (tUh A) =
   algebraMap (Polynomial L) FX ((specialize A.equation t).eval (a7X S)):=by
 let e:=MvPolynomial.eval t
 have hp:(MvPolynomial.eval (dKR t S)).comp (lUU n) =
   (algebraMap L FX).comp e:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[lUU,e]
  · intro i
    simp[lUU,dKR,e]
 have hx:(MvPolynomial.eval (dKR t S)).comp
   (Polynomial.eval₂RingHom (lUU n) (MvPolynomial.C dJ2)) =
   (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom e):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    rw[←RingHom.comp_apply,hp,RingHom.comp_apply,IsScalarTower.algebraMap_apply L (Polynomial L) FX]
    rfl
  · simp[dJ2]
 rw[tUh,Polynomial.hom_eval₂,hx,MvPolynomial.eval_X,dKR,atX]
 rw[specialize,Polynomial.eval_map,Polynomial.hom_eval₂]
section Lift
variable{z:K}{S:(Polynomial K)}(M:tUa (C₀:=C₀) R z S)
local notation "res" => IsLocalRing.residue M.V
local notation "inc" => M.V.toSubring.subtype
private def tUH(i:Fin 2):M.V:=
 M.aB9 (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))
private def tUC:M.V:=M.aB9 (MvPolynomial.X 2)
private theorem tUp(x:FX):
  inc (M.fx x)=AdjoinRoot.of (dJi (C₀:=C₀) R) (dIi C₀ x):=by
 change ((inc).comp M.aB9) (MvPolynomial.C x)=_
 rw[M.dKG]
 simp[dIt,dIu]
private theorem tUq(i:Fin 2):
  inc (tUH M i)=dJr (C₀:=C₀) R (dJq C₀ i):=by
 change ((inc).comp M.aB9) (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))=_
 rw[M.dKG]
 fin_cases i<;>simp[dIt,dIu,dJr]
private theorem tUr:inc (tUC M)=AdjoinRoot.root (dJi (C₀:=C₀) R):=by
 change ((inc).comp M.aB9) (MvPolynomial.X 2)=_
 rw[M.dKG]
 simp[dIt,dIu]
private theorem tUJ(a b y:FX)(i:Fin 2):
  (![a,b,y]:Fin 3→FX) (Fin.castLE (by decide:2≤3) i)= ![a,b] i:=by
 fin_cases i<;>rfl
private theorem tUA(i:Fin 2):
  res (tUH M i)=((res).comp M.fx)
   (![dLt z,(dLt z)^p] i):=by
 change ((res).comp M.aB9) (MvPolynomial.X (Fin.castLE (by decide:2≤3) i))=_
 rw[M.tUz]
 simp only[RingHom.comp_apply,lFZ,MvPolynomial.eval_X]
 change res (M.fx (![dLt z,(dLt z)^p,atX S]
  (Fin.castLE (by decide:2≤3) i))) =
  res (M.fx (![dLt z,(dLt z)^p] i))
 rw[tUJ]
private theorem tUB:res (tUC M)=((res).comp M.fx) (atX S):=by
 change ((res).comp M.aB9) (MvPolynomial.X 2)=_
 rw[M.tUz]
 simp[lFZ,tUa.fx]
private theorem tUk{F E Q O σ:Type*} [Field F][Field E]
  [CommRing Q][CommRing O](inj:O →+* Q)(hi:Function.Injective inj)
  (r:O →+* E)(k:F →+* E)(u:MvPolynomial σ F →+* O)
  (pt:σ→F)(he:r.comp u=k.comp (MvPolynomial.eval pt))
  (f:MvPolynomial σ F)(hf:(inj.comp u) f=0):
  MvPolynomial.eval pt f=0:=by
 have hz:u f=0:=hi (by simpa only[RingHom.comp_apply,map_zero] using hf)
 apply k.injective
 simpa only[RingHom.comp_apply,hz,map_zero] using (RingHom.congr_fun he f).symm
variable{n:ℕ}(A:dHj R n)
variable(q:Fin n→M.V)(t:Fin n→ L)
private theorem tUc
  (hg:∀i,inc (q i)=dJr (C₀:=C₀) R (A.coordinate i))
  (ht:∀i,res (q i)=res (M.constant (t i))):
  dJ5 z t∈MvPolynomial.zeroLocus FX (dHW (C₀:=C₀) A):=by
 let ev:=MvPolynomial.eval₂Hom M.fx (Sum.elim (tUH M) q)
 have hgen:(inc).comp ev=(AdjoinRoot.of (dJi (C₀:=C₀) R)).comp (dHX (C₀:=C₀) A):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa[ev,dHX] using tUp M x
  · intro i
    cases i with
    | inl j=>simpa[ev,dHX,dJr] using tUq M j
    | inr j=>simpa[ev,dHX,dJr] using hg j
 have hmark:(res).comp ev=((res).comp M.fx).comp (MvPolynomial.eval (dJ5 z t)):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[ev]
  · intro i
    cases i with
    | inl j=>simpa[ev,dJ5] using tUA M j
    | inr j=>simpa[ev,tUa.constant,dJ5] using ht j
 apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
 intro f hf
 change MvPolynomial.eval (dJ5 z t) f=0
 apply tUk inc Subtype.val_injective res _ ev _ hmark
 rw[hgen,RingHom.comp_apply,show dHX (C₀:=C₀) A f=0 from hf,map_zero]
private theorem tUM
  (hg:∀i,inc (q i)=dJr (C₀:=C₀) R (A.coordinate i))
  (ht:∀i,res (q i)=res (M.constant (t i))):
  dKR t S∈MvPolynomial.zeroLocus FX (dHZ (C₀:=C₀) A):=by
 let ev:=MvPolynomial.eval₂Hom M.fx (fun i:Option (Fin n)=>i.elim (tUC M) q)
 have hgen:(inc).comp ev=(AdjoinRoot.mk (dJi (C₀:=C₀) R)).comp (dHY (C₀:=C₀) A):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simpa[ev,dHY] using tUp M x
  · intro i
    cases i with
    | none=>simpa[ev,dHY] using tUr M
    | some j=>simpa[ev,dHY,dJr] using hg j
 have hmark:(res).comp ev=((res).comp M.fx).comp (MvPolynomial.eval (dKR t S)):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp[ev]
  · intro i
    cases i with
    | none=>simpa[ev,dKR] using tUB M
    | some j=>simpa[ev,tUa.constant,dKR] using ht j
 apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
 intro f hf
 change MvPolynomial.eval (dKR t S) f=0
 apply tUk inc Subtype.val_injective res _ ev _ hmark
 rw[hgen,RingHom.comp_apply]
 exact AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hf)
end Lift
theorem tUN{n:ℕ}(A:dHj R n)
  {z:K}{S:(Polynomial K)}(M:tUa (C₀:=C₀) R z S) (hM:M.tT9)
  (hreg:∀i,dJr (C₀:=C₀) R (A.coordinate i)∈M.V):
  ∃t:Fin n→ L,
   dJ5 z t∈MvPolynomial.zeroLocus FX (dHW (C₀:=C₀) A) ∧
   dKR t S∈MvPolynomial.zeroLocus FX (dHZ (C₀:=C₀) A) ∧
   (specialize A.equation t).eval (a7X S)=0:=by
 classical
 let q (i:Fin n):M.V:=⟨dJr (C₀:=C₀) R (A.coordinate i),hreg i⟩
 choose t ht using fun i=>hM (A.coordinate i) (hreg i)
 have hbase:=tUc M A q t (fun _=>rfl) ht
 have hsource:=tUM M A q t (fun _=>rfl) ht
 refine⟨t,hbase,hsource, ?_⟩
 apply IsFractionRing.injective (Polynomial L) FX
 rw[map_zero, ←tUi A t S]
 have he:=(MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mp hsource) (tUj A)
 exact he
end
end
section
open K1 a6C dHs dHu
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
variable(R:dHG C₀ J g)
theorem tUt:RingHom.ker (dIt (C₀:=C₀) R)=J:=by
 refine Eq.trans ?_ R.contraction.symm
 ext f
 change AdjoinRoot.mk (dJi (C₀:=C₀) R) (dIu C₀ f)=0↔
  dIu C₀ f∈Ideal.span {dJi (C₀:=C₀) R}
 rw[AdjoinRoot.mk_eq_zero,Ideal.mem_span_singleton]
private theorem dKO{A F E:Type*} [CommRing A][Field F][Field E]
  (j:A →+* F)(m:A →+* E)(s:E →+* A)
  (hm:RingHom.ker j≤RingHom.ker m)(hs:m.comp s=RingHom.id E):
  ∃(V:ValuationSubring F) (a:A →+* V),
   V.toSubring.subtype.comp a=j ∧
   (IsLocalRing.residue V).comp a=((IsLocalRing.residue V).comp (a.comp s)).comp m:=by
 let B:=j.range
 let q:A →+* B:=j.rangeRestrict
 let e:A ⧸ RingHom.ker j →+* E:=Ideal.Quotient.lift _ m hm
 let mB:B →+* E:=e.comp j.quotientKerEquivRange.symm.toRingHom
 have hq (f:A):mB (q f)=m f:=by
  change e (j.quotientKerEquivRange.symm (j.rangeRestrict f))=_
  rw[RingHom.quotientKerEquivRange,RingEquiv.symm_trans_apply,
   RingHom.quotientKerEquivOfSurjective_symm_apply j.rangeRestrict_surjective,
   Ideal.quotEquivOfEq_symm,Ideal.quotEquivOfEq_mk]
  rfl
 obtain⟨V,hBV,hnon⟩:=(RingHom.ker mB).image_subset_nonunits_valuationSubring
  (RingHom.ker_ne_top mB)
 let a:A →+* V:=j.codRestrict V.toSubring (fun f=>hBV ⟨f,rfl⟩)
 refine⟨V,a,rfl, ?_⟩
 apply RingHom.ext
 intro f
 let b:A:=f-s (m f)
 have hb:q b∈RingHom.ker mB:=by
  change mB (q b)=0
  rw[hq]
  simp only[b,map_sub, ←RingHom.comp_apply m s,hs,RingHom.id_apply,sub_self]
 have hv:a b∈IsLocalRing.maximalIdeal V:=
  V.coe_mem_nonunits_iff.mp (hnon ⟨q b,hb,rfl⟩)
 have hz:=(IsLocalRing.residue_eq_zero_iff _).2 hv
 simpa only[b,map_sub,sub_eq_zero,RingHom.comp_apply] using hz
theorem tUl{z:K}{S:(Polynomial K)}(hm:lEW J z S):
  Nonempty (tUa (C₀:=C₀) R z S):=by
 have hk:RingHom.ker (dIt (C₀:=C₀) R)≤RingHom.ker (lFZ z S):=
  (tUt R).symm ▸ hm
 have hc:(lFZ z S).comp MvPolynomial.C=RingHom.id FX:=by
  apply RingHom.ext
  intro x
  simp[lFZ]
 obtain⟨V,a,hgen,hmark⟩:=
  dKO (dIt (C₀:=C₀) R) (lFZ z S) MvPolynomial.C hk hc
 exact⟨⟨V,a,hgen,hmark⟩⟩
end
section
open K1 a6C dHs dHt dHu
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)],
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  ∃i:Fin 2,IsTranscendenceBasis L (fun _:Unit=>dJq C₀ i)
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g:ℕ)
  (R:dHG C₀ J g)(z:K)(S:(Polynomial K))(M:tUa (C₀:=C₀) R z S) (i:Fin 2),
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  IsTranscendenceBasis L (fun _:Unit=>dJq C₀ i) →
  M.tT9
theorem dIQ(h1:c1)(h2:c2):dHu.c2:=by
 classical
 intro C₀ _ J g R T z s hmark
 obtain⟨i,hi⟩:=h1 C₀
 let I:= ↥(T:Set K)
 let M (j:I):tUa (C₀:=C₀) R (z j) (s j):=
  Classical.choice (tUl R (hmark j j.property))
 have hM (j:I):(M j).tT9:=h2 C₀ J g R (z j) (s j) (M j) i hi
 obtain⟨A,hreg⟩:=tUg R (z ∘ (Subtype.val:I→K)) (s ∘ Subtype.val) M hM
 choose t ht using fun j:I=>tUN A (M j) (hM j) (hreg j)
 let p (γ:K):=if hγ:γ∈T then t ⟨γ,hγ⟩ else fun _=>0
 refine⟨size R,A,p, ?_, ?_, ?_⟩
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).1
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).2.1
 · intro γ hγ
   simpa only[p,dite_eq_left hγ] using (ht ⟨γ,hγ⟩).2.2
end
end
end dHv
section
namespace mlM
noncomputable section
open K1 a6C dHs dHu dHv
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
private theorem tUE{k F E:Type} [Field k][Field F][Field E]
  [Algebra k F](f:F →+* E)(V:ValuationSubring E)(c:k →+* V)
  (hc:∀b,(c b:E)=f (algebraMap k F b))
  {t d:F}(ht:IsTranscendenceBasis k (fun _:Unit=>t))
  (hd:d≠0)(u:V)(hu:(u:E)=f d)(hu0:IsLocalRing.residue V u=0)
  (a:F)(x:V)(hx:(x:E)=f a):
  letI:Algebra k (IsLocalRing.ResidueField V):=
   ((IsLocalRing.residue V).comp c).toAlgebra
  IsAlgebraic k (IsLocalRing.residue V x):=by
 classical
 let res:=IsLocalRing.residue V
 let _:Algebra k (IsLocalRing.ResidueField V):=(res.comp c).toAlgebra
 by_contra htr
 have hres (q:(Polynomial k)) (hq:q≠0):res (q.eval₂ c x)≠0:=by
  rw[Polynomial.hom_eval₂]
  exact fun h=>hq ((transcendental_iff.mp htr) q h)
 have hinc:V.toSubring.subtype.comp c=f.comp (algebraMap k F):=
  RingHom.ext hc
 have hval (q:(Polynomial k)):
   V.toSubring.subtype (q.eval₂ c x)=f (Polynomial.aeval a q):=by
  rw[Polynomial.hom_eval₂,hinc,show V.toSubring.subtype x=f a from hx,
   Polynomial.aeval_def,Polynomial.hom_eval₂]
 have ha:Transcendental k a:=transcendental_iff.mpr fun q hq=>by
  by_contra hq0
  have he:q.eval₂ c x=0:=by
   apply V.toSubring.subtype_injective
   rw[hval,hq,map_zero,map_zero]
  exact hres q hq0 (by rw[he,map_zero])
 have haBasis:IsTranscendenceBasis k (fun _:Unit=>a):=
  ((algebraicIndependent_singleton_iff ()).mpr ha).isTranscendenceBasis_of_trdeg_le_of_finite
   ht.cardinalMk_eq_trdeg.ge
 let A:=Algebra.adjoin k (Set.range (fun _:Unit=>a))
 have halg:Algebra.IsAlgebraic A F:=haBasis.isAlgebraic
 have hrange:Set.range (fun _:Unit=>a)={a}:=by simp
 let v:=V.valuation.comap f
 let _:v.IsTrivialOn A:=by
  constructor
  intro b hb
  have hmem:(b:F)∈Algebra.adjoin k ({a}:Set F):=by
   rw[←hrange]
   exact b.property
  obtain⟨q,hq⟩:=Algebra.adjoin_mem_exists_aeval k a hmem
  have hq0:q≠0:=by
   intro h
   apply hb
   apply Subtype.ext
   simpa[h] using hq.symm
  have hunit:=(IsLocalRing.residue_ne_zero_iff_isUnit (q.eval₂ c x)).mp (hres q hq0)
  change V.valuation (f (b:F))=1
  rw[←hq, ←hval]
  exact(V.valuation_eq_one_iff _).mp hunit
 have hdv:v d≠1:=by
  intro h
  have he:V.valuation (u:E)=1:=by
   rw[hu]
   exact h
  exact(IsLocalRing.residue_ne_zero_iff_isUnit u).mpr
   ((V.valuation_eq_one_iff u).mpr he) hu0
 exact(v.transcendental_of_ne_one _ d hd hdv) (halg.isAlgebraic d)
private theorem tUD{k E:Type} [Field k][IsAlgClosed k][Field E]
  [Algebra k E]{x:E}(hx:IsAlgebraic k x):∃b:k,x=algebraMap k E b:=by
 let A:=IntermediateField.adjoin k ({x}:Set E)
 let _:Algebra.IsAlgebraic k A:=IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
 have hA:A= ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
 have hxA:x∈A:=IntermediateField.subset_adjoin k _ (Set.mem_singleton x)
 rw[hA] at hxA
 obtain⟨b,hb⟩:=IntermediateField.mem_bot.mp hxA
 exact⟨b,hb.symm⟩
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g:ℕ}
variable{R:dHG C₀ J g}{z:K}{S:(Polynomial K)}(M:tUa (C₀:=C₀) R z S)
private theorem tUn(b:L):
  (M.constant b:dHI (C₀:=C₀) R)=dJr (C₀:=C₀) R (dH9 C₀ b):=by
 change (M.V.toSubring.subtype.comp M.aB9) (MvPolynomial.C (algebraMap L FX b))=_
 rw[M.dKG]
 simp only[dHv.dIt,RingHom.comp_apply,dIu,MvPolynomial.eval₂Hom_C,
  AdjoinRoot.mk_C]
 change AdjoinRoot.of (dJi (C₀:=C₀) R) (dIi C₀ (algebraMap L FX b))=_
 unfold dJr
 rw[RingHom.comp_apply]
 congr 1
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIB,dIC]
private def tUI(i:Fin 2):dHH:=
 MvPolynomial.X (Fin.castLE (by decide:2≤3) i)
private theorem tUo(i:Fin 2):
  (M.aB9 (tUI i):dHI (C₀:=C₀) R)=dJr (C₀:=C₀) R (dJq C₀ i):=by
 change (M.V.toSubring.subtype.comp M.aB9) (tUI i)=_
 rw[M.dKG]
 fin_cases i<;>simp[tUI,dHv.dIt,dIu,dJr]
private def tUx(z:K)(i:Fin 2):L:=
 ![algebraMap K L z,(algebraMap K L z)^p] i
private theorem tUG(z:K):
  dLt z=algebraMap L FX (algebraMap K L z):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 rfl
private theorem tUw(a:L)(e:ℕ)(y:FX)(i:Fin 2):
  (![algebraMap L FX a,(algebraMap L FX a)^e,y]:Fin 3→FX)
   (Fin.castLE (by decide:2≤3) i)=algebraMap L FX (![a,a^e] i):=by
 fin_cases i
 · rfl
 · exact(map_pow (algebraMap L FX) a e).symm
private theorem tUy(i:Fin 2):
  IsLocalRing.residue M.V (M.aB9 (tUI i)) =
   IsLocalRing.residue M.V (M.constant (tUx z i)):=by
 change ((IsLocalRing.residue M.V).comp M.aB9) (tUI i)=_
 rw[M.tUz]
 simp only[tUI,RingHom.comp_apply,lFZ,MvPolynomial.eval_X]
 change IsLocalRing.residue M.V (M.fx (![dLt z,(dLt z)^p,atX S]
  (Fin.castLE (by decide:2≤3) i))) =
  IsLocalRing.residue M.V (M.fx (algebraMap L FX (tUx z i)))
 rw[tUG,tUw]
 rfl
theorem proof:dHv.c2:=by
 intro C₀ _ J g R z S M i
 let _:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 intro hi a ha
 let t:=dJq C₀ i
 let b:=tUx z i
 let d:=t-algebraMap L (dHl C₀) b
 have hd:d≠0:=by
  have htr:Transcendental L t:=hi.1.transcendental ()
  intro h
  refine htr ⟨Polynomial.X-Polynomial.C b,Polynomial.X_sub_C_ne_zero b, ?_⟩
  simpa using h
 let u:M.V:=M.aB9 (tUI i)-M.constant b
 have hu:(u:dHI (C₀:=C₀) R)=dJr (C₀:=C₀) R d:=by
  change (M.aB9 (tUI i):dHI (C₀:=C₀) R)-(M.constant b:dHI (C₀:=C₀) R)=_
  simp only[tUo,tUn,d,t,map_sub]
  rfl
 have hu0:IsLocalRing.residue M.V u=0:=by
  change IsLocalRing.residue M.V (M.aB9 (tUI i)-M.constant b)=0
  rw[RingHom.map_sub,tUy,sub_self]
 let x:M.V:=⟨dJr (C₀:=C₀) R a,ha⟩
 let _:Algebra L (IsLocalRing.ResidueField M.V):=
  ((IsLocalRing.residue M.V).comp M.constant).toAlgebra
 have hx:=tUE (dJr (C₀:=C₀) R) M.V M.constant (tUn M)
  hi hd u hu hu0 a x rfl
 exact tUD hx
end
end mlM
end
section
namespace mlL
noncomputable section
open a6C dHu
open MvPolynomial
local instance tUF (C₀:dHo):Algebra L (dHl C₀):=
 (dH9 C₀).toAlgebra
variable(C₀:dHo)
private theorem tUK(f:dHo):
  aeval (dJq C₀) f =
   algebraMap (dHm C₀) (dHl C₀)
    (Ideal.Quotient.mk (dIa C₀) f):=by
 let q:dHo →ₐ[L] dHl C₀:=
  ⟨(algebraMap (dHm C₀) (dHl C₀)).comp
   (Ideal.Quotient.mk (dIa C₀)),fun _=>rfl⟩
 have hq:aeval (dJq C₀)=q:=
  MvPolynomial.algHom_ext fun i=>aeval_X (dJq C₀) i
 exact DFunLike.congr_fun hq f
private theorem tUL(f:dHo):
  aeval (dJq C₀) f=0↔C₀∣f:=by
 rw[tUK]
 rw[map_eq_zero_iff _ (IsFractionRing.injective (dHm C₀) (dHl C₀)),
  Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
variable[hC:Fact (Irreducible C₀)]
private theorem tUs{i j:Fin 2}(hij:i≠j)(hj:j∈C₀.vars):
  AlgebraicIndependent L (fun _:Unit=>dJq C₀ i):=by
 classical
 refine algebraicIndependent_iff.mpr fun f hf=> ?_
 let r:Unit→Fin 2:=fun _=>i
 have hz:aeval (dJq C₀) (rename r f)=0:=by
  rw[aeval_rename]
  exact hf
 obtain⟨g,hg⟩:=(tUL C₀ _).mp hz
 by_contra hf0
 have hr:rename r f≠0:=by
  intro h
  apply hf0
  apply rename_injective r (Function.injective_of_subsingleton _)
  simpa only[map_zero] using h
 have hg0:g≠0:=by
  intro h
  exact hr (by simp[hg,h])
 have hd:(rename r f).degreeOf j=0:=by
  by_contra hd
  obtain⟨a,_,ha⟩:=mem_vars_rename r f (mem_vars_iff_degreeOf_ne_zero.mpr hd)
  exact hij ha
 rw[hg,degreeOf_mul_eq hC.out.ne_zero hg0] at hd
 exact(mem_vars_iff_degreeOf_ne_zero.mp hj) (Nat.eq_zero_of_add_eq_zero_right hd)
private theorem tUb
  (A:Subalgebra L (dHl C₀))
  (h:∀i,IsAlgebraic A (dJq C₀ i)):
  Algebra.IsAlgebraic A (dHl C₀):=by
 have hle:Algebra.adjoin L (Set.range (dJq C₀)) ≤
   (Subalgebra.algebraicClosure A (dHl C₀)).restrictScalars L:=by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i,rfl⟩
  exact h i
 have him (a:dHm C₀):
   IsAlgebraic A (algebraMap (dHm C₀) (dHl C₀) a):=by
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective (I:=dIa C₀) a
  apply hle
  rw[Algebra.adjoin_range_eq_range_aeval]
  exact⟨f,tUK C₀ f⟩
 refine⟨fun x=> ?_⟩
 obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective (dHm C₀) x
 rw[div_eq_mul_inv]
 exact(him r).mul (him s).inv
theorem proof:dHv.c1:=by
 classical
 intro C₀ hC
 have hvars:C₀.vars.Nonempty:=by
  by_contra h
  have hconst:=vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  have hcoeff:C₀.coeff 0≠0:=by
   intro he
   exact hC.out.ne_zero (by simpa only[he,map_zero] using hconst)
  exact hC.out.not_isUnit (hconst ▸ (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C)
 obtain⟨j,hj⟩:=hvars
 let i:=j.succAbove (0:Fin 1)
 have hcover (k:Fin 2):k=i∨k=j:=by
  by_cases hk:k=j
  · exact Or.inr hk
  · obtain⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
    exact Or.inl (congrArg j.succAbove (Subsingleton.elim l 0))
 let x:Unit→dHl C₀:=fun _=>dJq C₀ i
 have hi:AlgebraicIndependent L x:=tUs C₀ (j.succAbove_ne 0) hj
 refine⟨i,hi.isTranscendenceBasis_iff_isAlgebraic.mpr ?_⟩
 let A:=Algebra.adjoin L (Set.range x)
 change Algebra.IsAlgebraic A (dHl C₀)
 have hjalg:IsAlgebraic A (dJq C₀ j):=by
  by_contra h
  have k5r:=(hi.option_iff_transcendental (dJq C₀ j)).mpr h
  let e:Fin 2 ≃ Option Unit:=
   (finSuccEquiv' j).trans (Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit))
  have hindices:(fun o:Option Unit=>o.elim (dJq C₀ j) x) ∘ e =
    dJq C₀:=by
   funext k
   rcases hcover k with rfl | rfl
   · simp[e,i,x,finSuccEquiv'_succAbove]
   · simp[e,finSuccEquiv'_at]
  have hpair:AlgebraicIndependent L (dJq C₀):=
   hindices ▸ k5r.comp e e.injective
  exact hC.out.ne_zero (hpair.eq_zero_of_aeval_eq_zero C₀
   ((tUL C₀ C₀).mpr (dvd_refl C₀)))
 apply tUb C₀ A
 intro k
 rcases hcover k with rfl | rfl
 · exact isAlgebraic_algebraMap (⟨dJq C₀ i,Algebra.subset_adjoin ⟨(),rfl⟩⟩:A)
 · exact hjalg
end
end mlL
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
section
namespace mlN
noncomputable section
open a6C dHt MvPolynomial
open scoped TensorProduct
theorem uGv{n:ℕ}(J:Ideal (SourceRing n))(u v:ℕ):
  Module.finrank FX (quotientBidegreeLE J u v) ≤
   Module.finrank (dHM n) (box J u v):=by
 classical
 let E:=dHM n
 let R:=SourceRing n
 let e₀:E ⊗[FX] R ≃ₐ[E] uF9 n:=
  MvPolynomial.algebraTensorAlgEquiv FX E
 let i:R →+* E ⊗[FX] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=FX)).toRingHom
 have hmap:e₀.toAlgHom.toRingHom.comp i=MvPolynomial.map (algebraMap FX E):=by
  apply RingHom.ext
  intro p
  change e₀ (1 ⊗ₜ[FX] p)=MvPolynomial.map (algebraMap FX E) p
  simpa only[e₀,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
 let I:=J.map i
 have hI:extendedIdeal J=I.map e₀.toAlgHom.toRingHom:=by
  change extendedIdeal J=(J.map i).map e₀.toAlgHom.toRingHom
  rw[Ideal.map_map i e₀.toAlgHom.toRingHom,hmap]
 let e₁:((E ⊗[FX] R) ⧸ I) ≃ₐ[E] uF5 J:=
  Ideal.quotientEquivAlg I (extendedIdeal J) e₀ hI
 let e:E ⊗[FX] (R ⧸ J) ≃ₐ[E] uF5 J:=
  (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
 have he₁ (c:E) (p:R):
   e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p)) =
    c•Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.map (algebraMap FX E) p):=by
  change Ideal.Quotient.mk (extendedIdeal J) (e₀ (c ⊗ₜ[FX] p))=_
  rw[show e₀ (c ⊗ₜ[FX] p)=c•MvPolynomial.map (algebraMap FX E) p from
   MvPolynomial.algebraTensorAlgEquiv_tmul FX E c p]
  exact(Ideal.Quotient.mkₐ E (extendedIdeal J)).toLinearMap.map_smul c _
 let T:=quotientBidegreeLE J u v
 let f:E ⊗[FX] T →ₗ[E] uF5 J:=
  e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor E E T.subtype)
 have hf:Function.Injective f:=e.injective.comp
  (Module.Flat.lTensor_preserves_injective_linearMap (M:=E) T.subtype Subtype.val_injective)
 have hbox (z:E ⊗[FX] T):f z∈box J u v:=by
  induction z using TensorProduct.inductionOn with
  | tmul c x=>
    obtain⟨p,hp,hp'⟩:=mem_quotientBidegreeLE.mp x.property
    have hm:MvPolynomial.map (algebraMap FX E) p∈restrictBidegree (Fin n) E u v:=
     mem_restrictBidegree.mpr fun m hm=>
      mem_restrictBidegree.mp hp m (MvPolynomial.support_map_subset _ _ hm)
    change e (c ⊗ₜ[FX] (x:R ⧸ J))∈box J u v
    rw[←hp']
    change e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p))∈box J u v
    rw[he₁ c p]
    exact(box J u v).smul_mem c (mem_quotientBidegreeLE.mpr ⟨_,hm,rfl⟩)
  | add x y hx hy=>
    rw[map_add]
    exact(box J u v).add_mem hx hy
 rw[←Module.finrank_baseChange (R:=E) (S:=FX) (M':=T)]
 exact LinearMap.finrank_le_finrank_of_injective
  (f:=f.codRestrict (box J u v) hbox) (fun x y h=>hf (congrArg Subtype.val h))
private theorem aFB{n:ℕ}{J:Ideal (SourceRing n)}{x:uF5 J}
  {u v u' v':ℕ}(hu:u≤u')(hv:v≤v')(hx:x∈box J u v):
  x∈box J u' v':=by
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 exact mem_quotientBidegreeLE.mpr ⟨p,mem_restrictBidegree_mono hp hu hv,rfl⟩
theorem uHc{n:ℕ}{J:Ideal (SourceRing n)}{q:uF9 n}
  {du dv:ℕ}(h:uF2 J q du dv):
  ∃N:ℕ, ∀u v:ℕ,N≤u→N≤v →
   ∀x:uF5 J,uGl J q*x∈box J (u+du) (v+dv)→x∈box J u v:=by
 obtain⟨N,hN⟩:=h
 refine⟨N, ?_⟩
 intro u v hu hv x hqx
 have shrink_u (s r:ℕ) (hx:x∈box J (u+r) (v+s)):
   x∈box J u (v+s):=by
  induction r with
  | zero=>exact hx
  | succ r ih=>
    apply ih
    apply(hN (u+r) (v+s) (by omega) (by omega)).1 x hx
    exact aFB (by omega) (by omega) hqx
 have shrink_v (s:ℕ) (hx:x∈box J u (v+s)):x∈box J u v:=by
  induction s with
  | zero=>exact hx
  | succ s ih=>
    apply ih
    apply(hN u (v+s) hu (by omega)).2 x hx
    exact aFB le_rfl (by omega) hqx
 obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective (I:=extendedIdeal J) x
 let r:=p.support.sup (fun m=>m none)
 let s:=p.support.sup (fun m=>m.some.degree)
 have hpbox:p∈restrictBidegree (Fin n) (dHM n) (u+r) (v+s):=by
  refine mem_restrictBidegree.mpr fun m hm=>⟨?_, ?_⟩
  · exact(Finset.le_sup (f:=fun m=>m none) hm).trans (Nat.le_add_left _ _)
  · exact(Finset.le_sup (f:=fun m=>m.some.degree) hm).trans (Nat.le_add_left _ _)
 exact shrink_v s (shrink_u s r (mem_quotientBidegreeLE.mpr ⟨p,hpbox,hp⟩))
theorem uGw{n:ℕ}(J:Ideal (SourceRing n))(q:uF9 n)
  (u v u' v':ℕ)[Module.Finite (dHM n) (dHK J q)]
  (h:∀x:uF5 J,uGl J q*x∈box J u' v'→x∈box J u v):
  Module.finrank (dHM n) (box J u' v') ≤
   Module.finrank (dHM n) (box J u v) +
    Module.finrank (dHM n) (dHK J q):=by
 let T:=box J u' v'
 let π:T →ₗ[dHM n] dHK J q:=
  (Ideal.Quotient.factorₐ (dHM n)
   (le_sup_left:extendedIdeal J≤extendedIdeal J⊔Ideal.span {q})).toLinearMap.domRestrict T
 let ι:LinearMap.ker π →ₗ[dHM n] uF5 J:=
  T.subtype.comp (LinearMap.ker π).subtype
 let μ:box J u v →ₗ[dHM n] uF5 J:=
  (LinearMap.mulLeft (dHM n) (uGl J q)).domRestrict _
 have hk:LinearMap.range ι≤LinearMap.range μ:=by
  rintro _ ⟨z,rfl⟩
  obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective (I:=extendedIdeal J) z.1.1
  have hz:=LinearMap.mem_ker.mp z.2
  change Ideal.Quotient.factor (le_sup_left:
   extendedIdeal J≤extendedIdeal J⊔Ideal.span {q}) z.1.1=0 at hz
  rw[←hp] at hz
  have hm:p∈extendedIdeal J⊔Ideal.span {q}:=
   Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain⟨s,hs,t,ht,hst⟩:=Submodule.mem_sup.mp hm
  obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ht
  have he:uGl J q*uGl J r=z.1.1:=by
   rw[←hp, ←hst,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hs,zero_add,map_mul]
  have hr:uGl J r∈box J u v:=h _ (he.symm ▸ z.1.2)
  exact⟨⟨uGl J r,hr⟩,he⟩
 have hi:Function.Injective ι:=Subtype.val_injective.comp Subtype.val_injective
 have hker:Module.finrank (dHM n) (LinearMap.ker π) ≤
   Module.finrank (dHM n) (box J u v):=
  (LinearMap.finrank_range_of_inj hi).symm.le.trans
   ((Submodule.finrank_mono hk).trans μ.finrank_range_le)
 have hrange:=Submodule.finrank_le (LinearMap.range π)
 have hrank:=π.finrank_range_add_finrank_ker
 change _+_=Module.finrank (dHM n) (box J u' v') at hrank
 omega
end
end mlN
end
namespace mlO
noncomputable section
section
open a6C dHt MvPolynomial
abbrev uF7(n:ℕ):=Option (Fin n) ⊕ Bool
abbrev uF6(n:ℕ) (k:Type) [CommRing k]:=MvPolynomial (uF7 n) k
def pad{n:ℕ}(side:Bool):uF7 n:= .inr side
def group{n:ℕ}:uF7 n→Bool
 | .inl none=>false
 | .inl (some _)=>true
 | .inr side=>side
def uHm(side:Bool):ℕ×ℕ:=if side then (0,1) else (1,0)
def uGa(n:ℕ)(i:uF7 n):ℕ×ℕ:=uHm (group i)
def uGV(n:ℕ)(i:uF7 n):ℕ:=(uGa n i).2
def uGU{n:ℕ}:Option (Fin n)→uF7 n
 | none=>pad true
 | some j=> .inl (some j)
abbrev uF1{n:ℕ} {k:Type} [CommRing k]
  (p:uF6 n k)(d:ℕ×ℕ):Prop:=
 p.IsWeightedHomogeneous (uGa n) d
def ljP{n:ℕ}{k:Type} [CommRing k]:
  uF6 n k →ₐ[k] MvPolynomial (Option (Fin n)) k:=
 aeval (Sum.elim MvPolynomial.X fun _=>1)
def uGn{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):
  uF6 n k →ₐ[k] (MvPolynomial (Option (Fin n)) k ⧸ I):=
 (Ideal.Quotient.mkₐ k I).comp ljP
def uGy{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):
  uF6 n k →ₐ[k] MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I):=
 aeval fun i=>MvPolynomial.C (uGn I (MvPolynomial.X i))*MvPolynomial.X (group i)
def uGF{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):Ideal (uF6 n k):=
 RingHom.ker (uGy I).toRingHom
def lYq{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k))(side:Bool):Ideal (uF6 n k):=
 uGF I⊔Ideal.span {MvPolynomial.X (pad side)}
def uGt{n:ℕ}(I:Ideal (uF6 n FX)):Ideal (uF6 n (dHM n)):=
 I.map (MvPolynomial.map (algebraMap FX (dHM n)))
def uGE(n:ℕ):uF6 n (dHM n):=
 (∑j:Fin n,MvPolynomial.C (dLA (some j))*MvPolynomial.X (uGU (some j))) -
  MvPolynomial.C (dLA (n:=n) none)*MvPolynomial.X (uGU none)
def uF8{n:ℕ}{k:Type} [CommRing k](I:Ideal (uF6 n k)):Prop:=
 ∀p∈I, ∀v:ℕ,weightedHomogeneousComponent (uGV n) v p∈I
end
section
open a6C dHt mlN MvPolynomial
open scoped TensorProduct
set_option maxHeartbeats 600000 in
private theorem uGH{n:ℕ}{k E:Type} [Field k][Field E]
  [Algebra k E][Module.Flat k E]
  (J:Ideal (MvPolynomial (Option (Fin n)) k)):
  uGF (J.map (MvPolynomial.map (algebraMap k E))) =
   (uGF J).map (MvPolynomial.map (algebraMap k E)):=by
 classical
 let R:=MvPolynomial (Option (Fin n)) k
 let R':=MvPolynomial (Option (Fin n)) E
 let h:R →+* R':=MvPolynomial.map (algebraMap k E)
 let J':=J.map h
 let A:=R ⧸ J
 let B:=R' ⧸ J'
 let er:E ⊗[k] R ≃ₐ[E] R':=MvPolynomial.algebraTensorAlgEquiv k E
 let ir:R →+* E ⊗[k] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom
 have hir:er.toAlgHom.toRingHom.comp ir=h:=by
  apply RingHom.ext
  intro p
  change er (1 ⊗ₜ[k] p)=h p
  simpa only[er,h,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k E 1 p
 have hI:J'=(J.map ir).map er.toAlgHom.toRingHom:=by
  rw[Ideal.map_map,hir]
 let e₁:((E ⊗[k] R) ⧸ J.map ir) ≃ₐ[E] B:=
  Ideal.quotientEquivAlg (J.map ir) J' er hI
 let ec:E ⊗[k] A ≃ₐ[E] B:=
  (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
 have hec (p:R):
   ec (1 ⊗ₜ[k] Ideal.Quotient.mk J p)=Ideal.Quotient.mk J' (h p):=by
  change Ideal.Quotient.mk J' (er (1 ⊗ₜ[k] p))=_
  exact congrArg (Ideal.Quotient.mk J') (DFunLike.congr_fun hir p)
 let j:A →ₐ[k] B:=
  (ec.toAlgHom.restrictScalars k).comp (Algebra.TensorProduct.includeRight (A:=E))
 let hₐ:uF6 n k →ₐ[k] uF6 n E:=
  MvPolynomial.mapAlgHom (Algebra.ofId k E)
 let f:uF6 n k →ₐ[k] MvPolynomial Bool A:=uGy J
 let f':uF6 n E →ₐ[E] MvPolynomial Bool B:=uGy J'
 have hj:(MvPolynomial.mapAlgHom (σ:=Bool) j).comp f =
   (f'.restrictScalars k).comp hₐ:=by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i=>
    simp only[AlgHom.comp_apply,f,f',uGy,aeval_X,uGn,ljP,
     Sum.elim_inl,Ideal.Quotient.mkₐ_eq_mk,mapAlgHom_apply,hₐ,Algebra.toRingHom_ofId,
     MvPolynomial.map_X,map_mul,MvPolynomial.map_C,AlgHom.restrictScalars_apply]
    change MvPolynomial.C (ec (1 ⊗ₜ[k] Ideal.Quotient.mk J (MvPolynomial.X i)))*_=_
    have hX:h (MvPolynomial.X i)=(MvPolynomial.X i:R'):=
     MvPolynomial.map_X (algebraMap k E) i
    rw[hec,hX]
  | inr side=>
    simp[f,f',uGy,uGn,ljP,hₐ,mapAlgHom_apply]
 let es:E ⊗[k] uF6 n k ≃ₐ[E] uF6 n E:=
  MvPolynomial.algebraTensorAlgEquiv k E
 have hes_tmul (a:E) (p:uF6 n k):
   es (a ⊗ₜ[k] p)=a•hₐ p:=by
  change MvPolynomial.algebraTensorAlgEquiv k E (a ⊗ₜ[k] p) =
   a•MvPolynomial.map (algebraMap k E) p
  exact MvPolynomial.algebraTensorAlgEquiv_tmul k E a p
 let et:E ⊗[k] MvPolynomial Bool A ≃ₐ[E] MvPolynomial Bool B:=
  MvPolynomial.rTensorAlgEquiv.trans (MvPolynomial.mapAlgEquiv Bool ec)
 have het (a:E) (p:MvPolynomial Bool A):
   et (a ⊗ₜ[k] p)=a•MvPolynomial.map j.toRingHom p:=by
  ext d
  simp only[et,AlgEquiv.trans_apply,mapAlgEquiv_apply,coeff_map,
   coeff_rTensorAlgEquiv_tmul,Polynomial.coeff_smul]
  change ec (a ⊗ₜ[k] p.coeff d)=a•ec (1 ⊗ₜ[k] p.coeff d)
  rw[TensorProduct.tmul_eq_smul_one_tmul,map_smul]
 let tf:=Algebra.TensorProduct.map (AlgHom.id k E) f
 have hcomp:f'.toRingHom.comp es.toAlgHom.toRingHom =
   et.toAlgHom.toRingHom.comp tf.toRingHom:=by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a p=>
    change f' (es (a ⊗ₜ[k] p))=et (a ⊗ₜ[k] f p)
    rw[hes_tmul,map_smul,het]
    exact congrArg (a • ·) (DFunLike.congr_fun hj p).symm
  | add x y hx hy=>
    rw[map_add,map_add,hx,hy]
 have hker:(uGF J').comap es.toAlgHom.toRingHom =
   (uGF J).map (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom:=by
  rw[uGF,RingHom.comap_ker,hcomp]
  change RingHom.ker (et.toRingEquiv.toRingHom.comp tf.toRingHom)=_
  rw[RingHom.ker_equiv_comp]
  rw[←Submodule.restrictScalars_inj k]
  change LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor k E f.toLinearMap)=_
  have hk:=Module.Flat.ker_lTensor_eq (R:=k) k E
   (N:=uF6 n k) (P:=MvPolynomial Bool A) f.toLinearMap
  rw[hk]
  exact TensorProduct.AlgebraTensorModule.range_lTensor_idealMap (R:=k) E k
   (RingHom.ker f.toRingHom)
 have hes:es.toAlgHom.toRingHom.comp
   (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom=hₐ.toRingHom:=by
  apply RingHom.ext
  intro p
  change es (1 ⊗ₜ[k] p)=hₐ p
  simpa only[one_smul] using hes_tmul 1 p
 calc
  uGF J' =
    ((uGF J').comap es.toAlgHom.toRingHom).map es.toAlgHom.toRingHom:=
   (Ideal.map_comap_of_surjective es.toAlgHom.toRingHom es.surjective _).symm
  _=(uGF J).map hₐ.toRingHom:=by
   rw[hker,Ideal.map_map,hes]
theorem uGG{n:ℕ}(J:Ideal (SourceRing n)):
  uGF (extendedIdeal J)=uGt (uGF J):=by
 have:Module.Free FX (dHM n):=Module.Free.of_divisionRing FX (dHM n)
 have:Module.Flat FX (dHM n):=Module.Flat.of_free
 exact uGH (k:=FX) (E:=dHM n) J
end
section
open MvPolynomial
private theorem tT8{n:ℕ}(d:uF7 n →₀ ℕ):
  Finsupp.weight (uGV n) d= ∑i:Option (Fin n),d (uGU i):=by
 simp[Finsupp.weight_eq_sum,Fintype.sum_sum_type,Fintype.sum_option,
  uGV,uGa,uHm,group,uGU,pad,Nat.add_comm]
private theorem uGc{n:ℕ}{k:Type} [Field k]
  (I:Ideal (uF6 n k))(hI:uF8 I)(g:uF6 n k)
  (hg:∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (uGU i)^e*g∈I):
  ∃B:ℕ, ∀(v:ℕ) (a:uF6 n k),B≤v →
   weightedHomogeneousComponent (uGV n) v (a*g)∈I:=by
 classical
 choose e he using hg
 refine⟨(∑i,e i)+weightedTotalDegree (uGV n) g+1, ?_⟩
 intro v a hv
 induction a using MvPolynomial.induction_on' with
 | monomial d c=>
   by_cases hd:∃i,e i≤d (uGU i)
   · obtain⟨i,hi⟩:=hd
     have hsingle:Finsupp.single (uGU i) (e i)≤d:=
      Finsupp.single_le_iff.mpr hi
     have hfactor:monomial d c =
       monomial (d-Finsupp.single (uGU i) (e i)) c *
        MvPolynomial.X (uGU i)^e i:=by
      rw[←monomial_add_single,tsub_add_cancel_of_le hsingle]
     apply hI
     rw[hfactor,mul_assoc]
     exact I.mul_mem_left _ (he i)
   · by_cases hc:c=0
     · simp[hc]
     have hw:Finsupp.weight (uGV n) d≤ ∑i,e i:=by
      rw[tT8]
      exact Finset.sum_le_sum fun i _=>Nat.le_of_lt (Nat.lt_of_not_ge (fun hi=>hd ⟨i,hi⟩))
     have hdeg:weightedTotalDegree (uGV n) (monomial d c*g)<v:=by
      apply(weightedTotalDegree_mul_le _ _ _).trans_lt
      rw[weightedTotalDegree_monomial _ _ _ hc]
      omega
     rw[weightedHomogeneousComponent_eq_zero v _ hdeg]
     exact I.zero_mem
 | add a b ha hb=>
   rw[add_mul,map_add]
   exact I.add_mem ha hb
theorem uGN{n:ℕ}{k:Type} [Field k]
  (I:Ideal (uF6 n k))(q:uF6 n k)(hI:uF8 I)
  (hlocal:∀p:uF6 n k,q*p∈I →
   ∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (uGU i)^e*p∈I):
  ∃N:ℕ, ∀(v:ℕ) (p:uF6 n k),N≤v →
   p.IsWeightedHomogeneous (uGV n) v→ q*p∈I→p∈I:=by
 classical
 let T:=I.colon (Ideal.span {q})
 obtain⟨s,hs⟩:=T.fg_of_isNoetherianRing
 have hgen (g:s):
   ∃B:ℕ, ∀(v:ℕ) (a:uF6 n k),B≤v →
    weightedHomogeneousComponent (uGV n) v (a*(g:uF6 n k))∈I:=by
  apply uGc I hI
  apply hlocal
  rw[mul_comm, ←Ideal.mem_colon_span_singleton]
  change (g:uF6 n k)∈T
  rw[←hs]
  exact Submodule.subset_span g.property
 choose B hB using hgen
 refine⟨s.attach.sup B, ?_⟩
 intro v p hv hhom hqp
 have hp:p∈Submodule.span (uF6 n k) (s:Set (uF6 n k)):=by
  change p∈Ideal.span (s:Set (uF6 n k))
  rw[hs]
  apply Ideal.mem_colon_span_singleton.mpr
  simpa only[mul_comm] using hqp
 have H:∀a:uF6 n k,weightedHomogeneousComponent (uGV n) v (a*p)∈I:=by
  refine Submodule.span_induction (p:=fun y _=> ∀a:uF6 n k,
   weightedHomogeneousComponent (uGV n) v (a*y)∈I) ?_ ?_ ?_ ?_ hp
  · intro g hg a
    let i:s:=⟨g,hg⟩
    exact hB i v a ((Finset.le_sup (f:=B) (s.mem_attach i)).trans hv)
  · intro a
    simp
  · intro x y _ _ hx hy a
    rw[mul_add,map_add]
    exact I.add_mem (hx a) (hy a)
  · intro r x _ hx a
    simpa only[smul_eq_mul,mul_assoc] using hx (a*r)
 rw[←weightedHomogeneousComponent_eq_self hhom]
 simpa only[one_mul] using H 1
end
end
end mlO
section
namespace mlN
noncomputable section
open a6C dHt MvPolynomial
open scoped Polynomial
def c1:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (affineHilbertPolynomial J).natDegree=1 →
  uF2 J (dJc n) 0 1
def c2:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (affineHilbertPolynomial J).natDegree=1 →
  uF2 J (dI4 n) 1 0
private theorem uGM(f:ℕ→ℕ)(d N m:ℕ)
  (h:∀i:ℕ,N≤ i→f (i+1)≤f i+d):
  f (N+m)≤f N+m*d:=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw[←Nat.add_assoc,Nat.succ_mul]
   exact(h (N+m) (Nat.le_add_right _ _)).trans (by omega)
set_option maxHeartbeats 600000 in
theorem dIQ(h1:c1)(h2:c2):dHt.c3:=by
 intro n a b Dparam Dy ha hb J hJ hdim hslice
 obtain⟨N₁,h₁⟩:=uHc (h1 n J hJ hdim)
 obtain⟨N₂,h₂⟩:=uHc (h2 n J hJ hdim)
 let N₀:=max N₁ N₂
 let F (u v:ℕ):=Module.finrank (dHM n) (box J u v)
 let H (N:ℕ):=F (a*N) (b*N)
 let d:=b*Dparam+a*Dy
 let _:Module.Finite (dHM n) (dHK J (dJc n)):=hslice.uGX
 let _:Module.Finite (dHM n) (dHK J (dI4 n)):=hslice.lFY
 have hstep (N:ℕ) (hN:N₀≤N):H (N+1)≤H N+d:=by
  have hu:N₀≤a*N:=hN.trans (Nat.le_mul_of_pos_left N ha)
  have hv:N₀≤b*N:=hN.trans (Nat.le_mul_of_pos_left N hb)
  have hp (v:ℕ) (hv':b*N≤v):F (a*N) (v+1)≤F (a*N) v+Dparam:=
   (uGw J (dJc n) (a*N) v (a*N) (v+1)
    (h₁ _ _ ((le_max_left _ _).trans hu) ((le_max_left _ _).trans (hv.trans hv')))).trans
    (Nat.add_le_add_left hslice.uGY _)
  have hy (u:ℕ) (hu':a*N≤u):
    F (u+1) (b*N+b)≤F u (b*N+b)+Dy:=
   (uGw J (dI4 n) u (b*N+b) (u+1) (b*N+b)
    (h₂ _ _ ((le_max_right _ _).trans (hu.trans hu'))
     ((le_max_right _ _).trans (hv.trans (Nat.le_add_right _ _))))).trans
    (Nat.add_le_add_left hslice.uGT _)
  have hp':=uGM (F (a*N)) Dparam (b*N) b hp
  have hy':=uGM (fun u=>F u (b*N+b)) Dy (a*N) a hy
  dsimp only[H,d]
  rw[Nat.mul_succ,Nat.mul_succ]
  omega
 have hlin (N:ℕ) (hN:N₀≤N):H N≤H N₀+N*d:=by
  have h:=uGM H d N₀ (N-N₀) hstep
  rw[Nat.add_sub_of_le hN] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
 let R:(Polynomial ℚ):=Polynomial.C (d:ℚ)*Polynomial.X+Polynomial.C (H N₀:ℚ)
 have hR:R.natDegree≤1:=Polynomial.natDegree_linear_le
 have hRcoeff:R.coeff 1=(d:ℚ):=by
  simp[R]
 have hdim':(affineHilbertPolynomial (mnB a b J)).natDegree=1:=
  (natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb J).trans hdim
 have hdeg:=affineDegree_le_of_eventually_affineHilbertFunction_le hdim' hR (by
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have h:=(affineHilbertFunction_comap_bidegreeMap_le J a b N).trans
   ((uGv J (a*N) (b*N)).trans (hlin N hN))
  change affineHilbertFunction (mnB a b J) N≤H N₀+N*d at h
  calc
   _≤(H N₀:ℚ)+(N:ℚ)*(d:ℚ):=by exact_mod_cast h
   _=R.eval (N:ℚ):=by
    simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    rw[add_comm (H N₀:ℚ),mul_comm (N:ℚ)])
 simpa only[Nat.factorial_one,Nat.cast_one,one_mul,hRcoeff,d] using hdeg
end
end mlN
end
section
namespace mlR
noncomputable section
open a6C dHt mlN MvPolynomial
abbrev Affine{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k)):=
 MvPolynomial (Option σ) k ⧸ J
abbrev uGu{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k))
  (d:ℕ×ℕ):=quotientBidegreeLE J d.1 d.2
abbrev ordinate{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k)):Affine J:=
 Ideal.Quotient.mk J (MvPolynomial.X none)
variable{n:ℕ}(J:Ideal (SourceRing n))
abbrev uF3:=MvPolynomial (Option (Fin n)) (Affine J)
def uG5(d:ℕ×ℕ):Submodule FX (uF3 J) where
 carrier:={p | ∀m,p.coeff m∈uGu J d}
 zero_mem' m:=(uGu J d).zero_mem
 add_mem' hp hq m:=(uGu J d).add_mem (hp m) (hq m)
 smul_mem' c p hp:=by
  change ∀m,(c•p).coeff m∈uGu J d
  intro m
  rw[MvPolynomial.coeff_smul]
  exact(uGu J d).smul_mem c (hp m)
def uG6:uF3 J:=MvPolynomial.C (ordinate J)-MvPolynomial.X none
structure uF4 where
 toSlice:uF3 J →ₐ[FX] uF5 J
 uGL:Function.Injective toSlice
 m5y:toSlice (uG6 J)=uGl J (dI4 n)
 uGR:∀(d:ℕ×ℕ) (p:uF3 J),
  p∈uG5 J d→toSlice p∈box J d.1 d.2
 uGh:∀(d e:ℕ×ℕ) (x t:uF5 J),
  x∈box J d.1 d.2→t∈box J e.1 e.2 →
   ∃(s:dHM n) (_:s≠0) (p q:uF3 J),
    p∈uG5 J d∧q∈uG5 J e ∧
     toSlice p=s•x∧toSlice q=s•t
end
end mlR
end
section
set_option maxHeartbeats 500000
namespace mlR
noncomputable section
open MvPolynomial
variable{k σ:Type*} [Field k]
theorem ifk(J:Ideal (MvPolynomial (Option σ) k))(d:ℕ×ℕ):
  (1:Affine J)∈uGu J d:=by
 refine mem_quotientBidegreeLE.mpr ⟨1, ?_,map_one _⟩
 rw[mem_restrictBidegree]
 intro m hm
 obtain rfl:m=0:=by simpa[support_one] using hm
 simp
private theorem tSW{J:Ideal (MvPolynomial (Option σ) k)}{d e:ℕ×ℕ}
  {x y:Affine J}(hx:x∈uGu J d)(hy:y∈uGu J e):
  x*y∈uGu J (d+e):=by
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 obtain⟨q,hq,rfl⟩:=mem_quotientBidegreeLE.mp hy
 exact mem_quotientBidegreeLE.mpr ⟨p*q,mul_mem_restrictBidegree hp hq,map_mul ..⟩
def uc4(J:Ideal (MvPolynomial (Option σ) k)):
  Subalgebra k (AddMonoidAlgebra (Affine J) (ℕ×ℕ)) where
 carrier:={p | ∀d,p.coeff d∈uGu J d}
 zero_mem' d:=(uGu J d).zero_mem
 add_mem' hx hy d:=(uGu J d).add_mem (hx d) (hy d)
 one_mem':=by
  classical
  intro d
  change (AddMonoidAlgebra.single 0 1:AddMonoidAlgebra (Affine J) (ℕ×ℕ)).coeff d∈_
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · exact ifk J d
  · exact(uGu J d).zero_mem
 mul_mem' {p q} hp hq:=by
  classical
  intro d
  simp only[AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  refine(uGu J d).sum_mem fun i _=>(uGu J d).sum_mem fun j _=> ?_
  split
  · rename_i h
    rw[←h]
    exact tSW (hp i) (hq j)
  · exact(uGu J d).zero_mem
 algebraMap_mem' c:=by
  classical
  intro d
  change (AddMonoidAlgebra.single 0 (algebraMap k (Affine J) c)).coeff d∈_
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · change Ideal.Quotient.mk J (MvPolynomial.C c)∈uGu J d
    refine mem_quotientBidegreeLE.mpr ⟨_,mem_restrictBidegree.mpr fun m hm=> ?_,rfl⟩
    obtain rfl:=Finset.mem_singleton.mp (support_C_subset hm)
    simp
  · exact(uGu J d).zero_mem
def d4m{J:Ideal (MvPolynomial (Option σ) k)}(d:ℕ×ℕ)
  (x:Affine J)(hx:x∈uGu J d):uc4 J:=
 ⟨AddMonoidAlgebra.single d x,by
  classical
  intro e
  change (AddMonoidAlgebra.single d x).coeff e∈uGu J e
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · rename_i h
    subst e
    exact hx
  · exact(uGu J e).zero_mem⟩
variable(J:Ideal (MvPolynomial (Option σ) k))
def U:uc4 J:=d4m (1,0) 1 (ifk J _)
def V:uc4 J:=d4m (0,1) 1 (ifk J _)
private def uHr:Option σ→ℕ×ℕ
 | none=>(1,0)
 | some _=>(0,1)
private theorem ifj(i:Option σ):Ideal.Quotient.mk J (MvPolynomial.X i) ∈
  uGu J (uHr i):=by
 refine mem_quotientBidegreeLE.mpr ⟨MvPolynomial.X i, ?_,rfl⟩
 rw[mem_restrictBidegree]
 intro m hm
 obtain rfl:m=Finsupp.single i 1:=by simpa only[support_X,Finset.mem_singleton] using hm
 cases i<;>simp[uHr,Finsupp.some_single_none,Finsupp.some_single_some]
def coordinate(i:Option σ):uc4 J:=
 d4m (uHr i) (Ideal.Quotient.mk J (MvPolynomial.X i)) (ifj J i)
abbrev uHt:uc4 J:=coordinate J none
def uGm:Ideal (uc4 J):=Ideal.span {U J,uHt J}
@[simp] theorem uHp {d:ℕ×ℕ} {x:Affine J} (hx:x∈uGu J d):
  (uc4 J).val (d4m d x hx)=AddMonoidAlgebra.single d x:=rfl
private theorem uHo(i:Option σ):(uc4 J).val (coordinate J i) =
  AddMonoidAlgebra.single (uHr i) (Ideal.Quotient.mk J (MvPolynomial.X i)):=rfl
private theorem uHq(c:k):(uc4 J).val (algebraMap k (uc4 J) c) =
  AddMonoidAlgebra.single 0 (Ideal.Quotient.mk J (MvPolynomial.C c)):=rfl
private theorem single_pow(d:ℕ×ℕ)(x:Affine J)(a:ℕ):
  (AddMonoidAlgebra.single d x:AddMonoidAlgebra (Affine J) (ℕ×ℕ))^a =
   AddMonoidAlgebra.single (a•d) (x^a):=by
 induction a with
 | zero=>simp[AddMonoidAlgebra.one_def]
 | succ a ih=>rw[pow_succ,ih,AddMonoidAlgebra.single_mul_single,succ_nsmul,
   pow_succ]
private theorem uG3(u v:ℕ)(m:Option σ →₀ ℕ)(c:k)
  (hu:m none≤u)(hv:m.some.degree≤v):
  ∃(h:Ideal.Quotient.mk J (monomial m c)∈uGu J (u,v)),
   d4m (u,v) (Ideal.Quotient.mk J (monomial m c)) h =
    (U J^(u-m none)*uHt J^m none) *
     (algebraMap k (uc4 J) c*V J^(v-m.some.degree) *
      m.some.prod (fun i a=>coordinate J (some i)^a)):=by
 classical
 have hm:monomial m c∈restrictBidegree σ k u v:=by
  exact mem_restrictBidegree.mpr fun e he=>by
   obtain rfl:=Finset.mem_singleton.mp (support_monomial_subset he)
   exact⟨hu,hv⟩
 have hinj:Function.Injective (uc4 J).val:=Subtype.val_injective
 refine⟨mem_quotientBidegreeLE.mpr ⟨_,hm,rfl⟩,hinj ?_⟩
 simp only[Finsupp.prod,map_mul,map_pow,map_prod,uHq,U,V,uHt,uHo,
  uHp,uHr,single_pow,AddMonoidAlgebra.prod_single,
  AddMonoidAlgebra.single_mul_single,one_pow,Prod.smul_mk,nsmul_eq_mul,mul_one,mul_zero,
  one_mul]
 congr 1
 · have hv':(∑i∈m.some.support,m (some i))≤v:=by
    simpa[Finsupp.degree_apply] using hv
   ext<;>simp[Finsupp.degree_apply,Prod.fst_sum,Prod.snd_sum,Nat.sub_add_cancel hu,
    Nat.sub_add_cancel hv']
 · rw[monomial_eq,Finsupp.prod_option_index _ _ (by simp) (by intros;rw[pow_add]),
    map_mul,map_mul,map_pow,Finsupp.prod,map_prod]
   simp only[map_pow]
   ac_rfl
private theorem uG4(u v:ℕ)(p:MvPolynomial (Option σ) k)
  (hp:p∈restrictBidegree σ k u v)(m:p.support):
  Ideal.Quotient.mk J (monomial m.val (p.coeff m.val))∈uGu J (u,v):=
 (uG3 J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose
private theorem j9i(u v:ℕ)(p:MvPolynomial (Option σ) k)
  (hp:p∈restrictBidegree σ k u v):
  d4m (u,v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p,hp,rfl⟩) =
   ∑m:p.support,d4m (u,v) _ (uG4 J u v p hp m):=by
 classical
 apply Subtype.ext
 change (uc4 J).val (d4m (u,v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p,hp,rfl⟩)) =
  (uc4 J).val (∑m:p.support,d4m (u,v) _ (uG4 J u v p hp m))
 rw[map_sum]
 change AddMonoidAlgebra.single (u,v) (Ideal.Quotient.mk J p) =
  ∑m:p.support,AddMonoidAlgebra.single (u,v)
   (Ideal.Quotient.mk J (monomial m.val (p.coeff m.val)))
 rw[Finset.sum_coe_sort p.support (fun m=>AddMonoidAlgebra.single (u,v)
  (Ideal.Quotient.mk J (monomial m (p.coeff m))))]
 simp only[←AddMonoidAlgebra.singleAddHom_apply, ←map_sum,support_sum_monomial_coeff]
theorem uG1(u v:ℕ){x:Affine J}(hx:x∈uGu J (u,v)):
  d4m (u,v) x hx∈uGm J^u:=by
 classical
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 rw[j9i J u v p hp]
 refine(uGm J^u).sum_mem fun m _=> ?_
 rw[(uG3 J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
 rw[mul_comm (U J^(u-m.val none)*uHt J^m.val none)]
 apply Ideal.mul_mem_left
 have hdeg:u-m.val none+m.val none=u:=Nat.sub_add_cancel
  (mem_restrictBidegree.mp hp _ m.property).1
 have htwo:(uGm J).IsTwoSided:=by
  constructor
  intro a b ha
  rw[mul_comm a b]
  exact(uGm J).mul_mem_left b ha
 have hpow:uGm J^(u-m.val none)*uGm J^m.val none =
   uGm J^u:=(@Ideal.IsTwoSided.pow_add _ _ (uGm J) htwo _ _).symm.trans
    (congrArg (fun i:ℕ=>uGm J^i) hdeg)
 rw[←hpow]
 apply Ideal.mul_mem_mul
 · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp:U J∈{U J,uHt J})) _
 · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp:uHt J∈{U J,uHt J})) _
theorem uG2(e d:ℕ×ℕ){x:Affine J}
  (hx:x∈uGu J (e+d)):
  d4m (e+d) x hx∈Ideal.span {d4m e 1 (ifk J e)}↔x∈uGu J d:=by
 constructor
 · intro h
   obtain⟨r,hr⟩:=Ideal.mem_span_singleton'.mp h
   rw[mul_comm r] at hr
   have hc:=congrArg (fun z:uc4 J=>((uc4 J).val z).coeff (e+d)) hr
   have he:((uc4 J).val r).coeff d=x:=by
    simpa only[map_mul,uHp,AddMonoidAlgebra.coeff_single_mul_add,one_mul,
     AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] using hc
   rw[←he]
   exact r.property d
 · intro h
   refine Ideal.mem_span_singleton'.mpr ⟨d4m d x h, ?_⟩
   rw[mul_comm (d4m d x h)]
   apply(show Function.Injective (uc4 J).val from Subtype.val_injective)
   simp only[map_mul,uHp,AddMonoidAlgebra.single_mul_single,one_mul]
instance uG9 [Finite σ]:IsNoetherianRing (uc4 J):=by
 classical
 let f:MvPolynomial (Bool ⊕ Option σ) k →ₐ[k] uc4 J:=
  aeval (Sum.elim (fun b=>if b then U J else V J) (coordinate J))
 have hU:U J∈f.range:=⟨MvPolynomial.X (.inl true),by simp[f]⟩
 have hV:V J∈f.range:=⟨MvPolynomial.X (.inl false),by simp[f]⟩
 have hcoord (i:Option σ):coordinate J i∈f.range:=⟨MvPolynomial.X (.inr i),by simp[f]⟩
 have hpiece (u v:ℕ) (x:Affine J) (hx:x∈uGu J (u,v)):
   d4m (u,v) x hx∈f.range:=by
  obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
  rw[j9i J u v p hp]
  refine f.range.sum_mem fun m _=> ?_
  rw[(uG3 J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
  refine f.range.mul_mem (f.range.mul_mem (f.range.pow_mem hU _)
   (f.range.pow_mem (hcoord none) _)) (f.range.mul_mem
   (f.range.mul_mem (f.range.algebraMap_mem _) (f.range.pow_mem hV _)) ?_)
  change (∏i∈m.val.some.support,coordinate J (some i)^m.val.some i)∈f.range
  exact f.range.prod_mem (f:=fun i:σ=>coordinate J (some i)^m.val.some i)
   (fun i _=>f.range.pow_mem (hcoord (some i)) _)
 apply isNoetherianRing_of_surjective _ _ f.toRingHom
 intro p
 change p∈f.range
 suffices p= ∑d:p.val.coeff.support,d4m d.val (p.val.coeff d.val) (p.property d.val) by
  rw[this]
  exact f.range.sum_mem fun d _=>hpiece d.val.1 d.val.2 _ _
 apply Subtype.ext
 change (uc4 J).val p=(uc4 J).val (∑d:p.val.coeff.support,
  d4m d.val (p.val.coeff d.val) (p.property d.val))
 rw[map_sum]
 change p.val= ∑d:p.val.coeff.support,AddMonoidAlgebra.single d.val (p.val.coeff d.val)
 rw[Finset.sum_coe_sort p.val.coeff.support
  (fun d=>AddMonoidAlgebra.single d (p.val.coeff d))]
 exact(AddMonoidAlgebra.sum_coeff_single p.val).symm
end
end mlR
end
section
set_option maxHeartbeats 600000
namespace mlR
noncomputable section
private theorem uG7{R:Type*} [CommRing R](a b:R)(p:Polynomial R)
  (h:IsUnit a∨IsUnit b)
  (hp:(Polynomial.C a-Polynomial.C b*Polynomial.X)*p=0):p=0:=by
 rcases h with ha | hb
 · apply Polynomial.ext
   intro n
   simp only[Polynomial.coeff_zero]
   induction n with
   | zero=>
     have he:=congrArg (fun f:Polynomial R=>f.coeff 0) hp
     apply ha.mul_left_inj.mp
     simpa[sub_mul,mul_assoc,mul_comm a] using he
   | succ n ih=>
     have he:=congrArg (fun f:Polynomial R=>f.coeff (n+1)) hp
     apply ha.mul_left_inj.mp
     simpa[sub_mul,mul_assoc,Polynomial.coeff_X_mul,ih,mul_comm a] using he
 · obtain⟨b',hb'⟩:=hb.exists_right_inv
   have he:Polynomial.C a-Polynomial.C b*Polynomial.X =
     Polynomial.C (-b)*(Polynomial.X-Polynomial.C (b'*a)):=by
    rw[mul_sub, ←Polynomial.C_mul,neg_mul, ←mul_assoc,hb',one_mul,Polynomial.C_neg]
    simp[sub_eq_add_neg,add_comm]
   rw[he,mul_assoc] at hp
   exact(Polynomial.monic_X_sub_C (b'*a)).mul_right_eq_zero_iff.mp
    ((IsUnit.mul_right_eq_zero (hb.neg.map Polynomial.C)).mp hp)
private theorem uGZ{R σ:Type*} [CommRing R](a b s:R)
  (hs:s=a∨s=b)(p:MvPolynomial (Option σ) R)
  (hp:(MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none)*p=0):
  ∃j:ℕ,(MvPolynomial.C s)^j*p=0:=by
 let L:=Localization.Away s
 let g:=MvPolynomial.map (algebraMap R L) (σ:=Option σ)
 let e:=MvPolynomial.optionEquivLeft L σ
 have hu:IsUnit (algebraMap R L a)∨IsUnit (algebraMap R L b):=by
  rcases hs with rfl | rfl
  · exact Or.inl (IsLocalization.Away.algebraMap_isUnit _)
  · exact Or.inr (IsLocalization.Away.algebraMap_isUnit _)
 have hh:e (g p)=0:=by
  apply uG7 _ _ _ (hu.imp (fun h=>h.map MvPolynomial.C)
   (fun h=>h.map MvPolynomial.C))
  simpa[g,e] using congrArg (fun z=>e (g z)) hp
 have hzero:g p=0:=e.injective (hh.trans (map_zero e).symm)
 let _:Algebra (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L):=
  MvPolynomial.algebraMvPolynomial (R:=R) (S:=L)
 have hz:algebraMap (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L) p=0:=hzero
 obtain⟨t,ht⟩:=(IsLocalization.map_eq_zero_iff
  ((Submonoid.powers s).map (MvPolynomial.C (σ:=Option σ)))
  (MvPolynomial (Option σ) L) p).mp hz
 obtain⟨r,hr,he⟩:=t.property
 obtain⟨j,rfl⟩:=hr
 refine⟨j, ?_⟩
 rw[←map_pow (MvPolynomial.C (σ:=Option σ)),he]
 exact ht
private theorem uG8{R:Type*} [CommRing R][IsNoetherianRing R]
  (T:Submodule R R)(s:R)(hs:∀t∈T, ∃j:ℕ,s^j*t=0):
  s∈T.annihilator.radical:=by
 let f:Module.End R R:=LinearMap.mulLeft R s
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
 refine Ideal.mem_radical_iff.mpr ⟨n,Submodule.mem_annihilator.mpr fun t ht=> ?_⟩
 obtain⟨j,hj⟩:=hs t ht
 have hm:t∈LinearMap.ker (f^(n+j)):=by
  simp[LinearMap.mem_ker,f,LinearMap.pow_mulLeft,pow_add,hj]
 have he:LinearMap.ker (f^n)=LinearMap.ker (f^(n+j)):=
  hn (n+j) (Nat.le_add_right n j)
 rw[←he] at hm
 simpa[f,LinearMap.pow_mulLeft,smul_eq_mul] using hm
theorem uGD{R σ:Type*} [CommRing R][IsNoetherianRing R][Finite σ](a b:R):
  ∃N:ℕ, ∀p∈(Ideal.span {MvPolynomial.C a,MvPolynomial.C b}:
   Ideal (MvPolynomial (Option σ) R))^N,
   (MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none)*p=0→p=0:=by
 let Q:=MvPolynomial (Option σ) R
 let I:Ideal Q:=Ideal.span {MvPolynomial.C a,MvPolynomial.C b}
 let q:Q:=MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none
 let T:Submodule Q Q:=LinearMap.ker (LinearMap.mulLeft Q q)
 have hi:I≤T.annihilator.radical:=by
  apply Ideal.span_le.mpr
  intro s hs
  rcases (show s=MvPolynomial.C a∨s=MvPolynomial.C b from by simpa using hs) with rfl | rfl
  · exact uG8 T _ fun p hp=>uGZ a b a (Or.inl rfl) p hp
  · exact uG8 T _ fun p hp=>uGZ a b b (Or.inr rfl) p hp
 obtain⟨l,hl⟩:=Ideal.exists_pow_le_of_le_radical_of_fg hi (IsNoetherian.noetherian I)
 obtain⟨k,hk⟩:=I.exists_pow_inf_eq_pow_smul T
 refine⟨k+l,fun p hp hqp=> ?_⟩
 have hsmul:p∈I^(k+l)•(⊤ : Submodule Q Q):=by
  simpa[Ideal.smul_eq_mul] using hp
 have hmem:p∈I^(k+l)•(⊤ : Submodule Q Q)⊓T:=⟨hsmul,hqp⟩
 rw[hk _ (Nat.le_add_right k l),Nat.add_sub_cancel_left] at hmem
 have hs:I^l•(I^k•(⊤ : Submodule Q Q)⊓T)≤(⊥ : Submodule Q Q):=
  Submodule.smul_le.mpr fun s hs x hx=>(Submodule.mem_bot Q).mpr
   (Submodule.mem_annihilator.mp (hl hs) x hx.2)
 exact(Submodule.mem_bot Q).mp (hs hmem)
end
end mlR
end
section
namespace mlR
noncomputable section
open dHt mlN
def c1:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (MvPolynomial.affineHilbertPolynomial J).natDegree=1→ ∃N:ℕ,
  ∀u v:ℕ,N≤u→N≤v →
   (∀p∈uG5 J (u+1,v),
    uG6 J*p∈uG5 J (u+1,v)→p∈uG5 J (u,v)) ∧
   (∀p∈uG5 J (u,v+1),
    uG6 J*p∈uG5 J (u+1,v)→p∈uG5 J (u,v))
def c2:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),Nonempty (uF4 J)
private theorem transfer{n:ℕ}{J:Ideal (SourceRing n)}(T:uF4 J)
  (d e f:ℕ×ℕ)
  (h:∀p∈uG5 J d,uG6 J*p∈uG5 J e →
   p∈uG5 J f)
  (x:uF5 J)(hx:x∈box J d.1 d.2)
  (hq:uGl J (dI4 n)*x∈box J e.1 e.2):x∈box J f.1 f.2:=by
 obtain⟨s,hs,p,q,hp,hq',hpe,hqe⟩:=T.uGh d e x _ hx hq
 have he:uG6 J*p=q:=T.uGL (by
  rw[map_mul,T.m5y,hpe,hqe,mul_smul_comm])
 have hm:=T.uGR f p (h p hp (he.symm ▸ hq'))
 rw[hpe] at hm
 simpa[smul_smul,hs] using (box J f.1 f.2).smul_mem s⁻¹ hm
theorem dIQ(h1:c1)(h2:c2):mlN.c2:=by
 intro n J hJ hdim
 obtain⟨T⟩:=h2 n J
 obtain⟨N,hN⟩:=h1 n J hJ hdim
 refine⟨N,fun u v hu hv=>⟨?_, ?_⟩⟩
 · exact transfer T (u+1,v) (u+1,v) (u,v) (hN u v hu hv).1
 · exact transfer T (u,v+1) (u+1,v) (u,v) (hN u v hu hv).2
end
end mlR
end
section
namespace mlT
noncomputable section
open a6C dHt mlN mlR MvPolynomial
open scoped BigOperators TensorProduct
variable{n:ℕ}(J:Ideal (SourceRing n))
private def baseChange:dHM n ⊗[FX] Affine J ≃ₐ[dHM n] uF5 J:=by
 let E:=dHM n
 let R:=SourceRing n
 let e₀:E ⊗[FX] R ≃ₐ[E] uF9 n:=MvPolynomial.algebraTensorAlgEquiv FX E
 let i:R →+* E ⊗[FX] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=FX)).toRingHom
 have hmap:e₀.toAlgHom.toRingHom.comp i=MvPolynomial.map (algebraMap FX E):=by
  apply RingHom.ext
  intro p
  change e₀ (1 ⊗ₜ[FX] p)=MvPolynomial.map (algebraMap FX E) p
  simpa only[e₀,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
 have hI:extendedIdeal J=(J.map i).map e₀.toAlgHom.toRingHom:=by
  rw[Ideal.map_map i e₀.toAlgHom.toRingHom,hmap]
 exact(Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans
  (Ideal.quotientEquivAlg (J.map i) (extendedIdeal J) e₀ hI)
private theorem baseChange_tmul(c:dHM n)(p:SourceRing n):
  baseChange J (c ⊗ₜ[FX] Ideal.Quotient.mk J p) =
   c•uGl J (MvPolynomial.map (algebraMap FX (dHM n)) p):=by
 change uGl J (MvPolynomial.algebraTensorAlgEquiv FX (dHM n) (c ⊗ₜ[FX] p))=_
 rw[MvPolynomial.algebraTensorAlgEquiv_tmul]
 exact(Ideal.Quotient.mkₐ (dHM n) (extendedIdeal J)).toLinearMap.map_smul c _
private def toTensor:uF3 J ≃ₐ[FX] SourceRing n ⊗[FX] Affine J:=by
 let e:Affine J ⊗[FX] SourceRing n ≃ₐ[Affine J] uF3 J:=
  MvPolynomial.algebraTensorAlgEquiv FX (Affine J)
 exact(e.symm.restrictScalars FX).trans
  (Algebra.TensorProduct.comm FX (Affine J) (SourceRing n))
private def extend:SourceRing n ⊗[FX] Affine J →ₐ[FX] dHM n ⊗[FX] Affine J:=
 Algebra.TensorProduct.map (IsScalarTower.toAlgHom FX (SourceRing n) (dHM n))
  (AlgHom.id FX (Affine J))
private def toSlice:uF3 J →ₐ[FX] uF5 J:=
 ((baseChange J).toAlgHom.restrictScalars FX).comp ((extend J).comp (toTensor J).toAlgHom)
private theorem toSlice_injective:Function.Injective (toSlice J):=by
 have hext:Function.Injective (extend J):=by
  change Function.Injective (TensorProduct.map
   (IsScalarTower.toAlgHom FX (SourceRing n) (dHM n)).toLinearMap
   (AlgHom.id FX (Affine J)).toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _
   (IsFractionRing.injective (SourceRing n) (dHM n)) Function.injective_id
 exact(baseChange J).injective.comp (hext.comp (toTensor J).injective)
private theorem toSlice_term(p r:SourceRing n):
  toSlice J (C (Ideal.Quotient.mk J p)*MvPolynomial.map (algebraMap FX (Affine J)) r) =
   algebraMap (SourceRing n) (dHM n) r •
    uGl J (MvPolynomial.map (algebraMap FX (dHM n)) p):=by
 have hC (a:Affine J):toTensor J (C a)=(1:SourceRing n) ⊗ₜ[FX] a:=by
  change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
   ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm (monomial 0 a))=_
  rw[algebraTensorAlgEquiv_symm_monomial,Algebra.TensorProduct.comm_tmul,
   monomial_zero',C_1]
 have hr:toTensor J (MvPolynomial.map (algebraMap FX (Affine J)) r) =
   r ⊗ₜ[FX] (1:Affine J):=by
  change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
   ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm
    (MvPolynomial.map (algebraMap FX (Affine J)) r))=_
  simp only[algebraTensorAlgEquiv_symm_map,Algebra.TensorProduct.comm_tmul]
 change baseChange J (extend J (toTensor J
  (C (Ideal.Quotient.mk J p)*MvPolynomial.map (algebraMap FX (Affine J)) r)))=_
 rw[map_mul,hC,hr,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
 change baseChange J (Algebra.TensorProduct.map
  (IsScalarTower.toAlgHom FX (SourceRing n) (dHM n)) (AlgHom.id FX (Affine J))
  (r ⊗ₜ[FX] Ideal.Quotient.mk J p))=_
 rw[Algebra.TensorProduct.map_tmul]
 exact baseChange_tmul J _ p
private theorem toSlice_cut:toSlice J (uG6 J)=uGl J (dI4 n):=by
 have hy:toSlice J (C (ordinate J))=uGl J (MvPolynomial.X none):=by
  simpa only[map_one,mul_one,one_smul,map_X] using
   toSlice_term J (MvPolynomial.X none) 1
 have hb:toSlice J (MvPolynomial.X none)=uGl J (C (dLA (n:=n) none)):=by
  change _=algebraMap (dHM n) (uF5 J) (dLA (n:=n) none)
  rw[Algebra.algebraMap_eq_smul_one]
  simpa only[dLA,map_one,C_1,one_mul,map_X] using
   toSlice_term J 1 (MvPolynomial.X none)
 rw[uG6,map_sub,hy,hb,dI4]
 exact(map_sub (Ideal.Quotient.mk (extendedIdeal J)) _ _).symm
private theorem toSlice_map_box(d:ℕ×ℕ)(p:uF3 J)
  (hp:p∈uG5 J d):toSlice J p∈box J d.1 d.2:=by
 classical
 have hp' (m:Option (Fin n) →₀ ℕ):p.coeff m∈uGu J d:=hp m
 have hexpand:toSlice J p =
   ∑m∈p.support,toSlice J (monomial m (p.coeff m)):=by
  rw[←map_sum, ←as_sum]
 rw[hexpand]
 apply(box J d.1 d.2).sum_mem
 intro m _
 obtain⟨f,hf,hf'⟩:=mem_quotientBidegreeLE.mp (hp' m)
 have hm:C (Ideal.Quotient.mk J f) *
   MvPolynomial.map (algebraMap FX (Affine J)) (monomial m 1) =
   monomial m (p.coeff m):=by
  rw[map_monomial,map_one,C_mul_monomial,mul_one,hf']
 rw[←hm,toSlice_term]
 apply(box J d.1 d.2).smul_mem
 exact mem_quotientBidegreeLE.mpr ⟨_,mem_restrictBidegree.mpr fun v hv=>
  mem_restrictBidegree.mp hf v (MvPolynomial.support_map_subset _ _ hv),rfl⟩
private theorem uGg(d:ℕ×ℕ)(P:uF9 n)
  (hP:P∈restrictBidegree (Fin n) (dHM n) d.1 d.2)(s:dHM n)
  (hclear:∀m∈P.support, ∃r:SourceRing n,
   algebraMap (SourceRing n) (dHM n) r=s*P.coeff m):
  ∃p∈uG5 J d,toSlice J p=s•uGl J P:=by
 classical
 choose! r hr using hclear
 let term (m:Option (Fin n) →₀ ℕ):uF3 J:=
  C (Ideal.Quotient.mk J (monomial m 1))*MvPolynomial.map (algebraMap FX (Affine J)) (r m)
 refine⟨∑m∈P.support,term m,(uG5 J d).sum_mem ?_, ?_⟩
 · intro m hm
   have hmon:monomial m (1:FX)∈restrictBidegree (Fin n) FX d.1 d.2:=
    mem_restrictBidegree.mpr fun v hv=>by
     have hvm:v=m:=Finset.mem_singleton.mp (support_monomial_subset hv)
     exact hvm ▸ mem_restrictBidegree.mp hP m hm
   have hclass:Ideal.Quotient.mk J (monomial m 1)∈uGu J d:=
    mem_quotientBidegreeLE.mpr ⟨_,hmon,rfl⟩
   intro v
   change (term m).coeff v∈uGu J d
   dsimp only[term]
   rw[coeff_C_mul,coeff_map,mul_comm, ←Algebra.smul_def]
   exact(uGu J d).smul_mem ((r m).coeff v) hclass
 · rw[map_sum]
   calc
    (∑m∈P.support,toSlice J (term m)) =
      ∑m∈P.support,s•uGl J (monomial m (P.coeff m)):=by
     apply Finset.sum_congr rfl
     intro m hm
     dsimp only[term]
     rw[toSlice_term,hr m hm, ←smul_smul]
     congr 1
     let π:=(Ideal.Quotient.mkₐ (dHM n) (extendedIdeal J)).toLinearMap
     change P.coeff m•π (MvPolynomial.map (algebraMap FX (dHM n))
      (monomial m 1))=π (monomial m (P.coeff m))
     rw[←π.map_smul,map_monomial,map_one,smul_monomial,smul_eq_mul,mul_one]
    _=s•uGl J P:=by
     rw[←Finset.smul_sum, ←map_sum, ←as_sum]
private theorem toSlice_clear_boxes(d e:ℕ×ℕ)(x t:uF5 J)
  (hx:x∈box J d.1 d.2)(ht:t∈box J e.1 e.2):
  ∃(s:dHM n) (_:s≠0) (p q:uF3 J),
   p∈uG5 J d∧q∈uG5 J e ∧
    toSlice J p=s•x∧toSlice J q=s•t:=by
 classical
 obtain⟨P,hP,rfl⟩:=mem_quotientBidegreeLE.mp hx
 obtain⟨Q,hQ,rfl⟩:=mem_quotientBidegreeLE.mp ht
 let coeffs:=P.support.image P.coeff ∪ Q.support.image Q.coeff
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (SourceRing n)) coeffs id
 let s:=algebraMap (SourceRing n) (dHM n) (b:SourceRing n)
 have hs:s≠0:=by
  intro h
  apply mem_nonZeroDivisors_iff_ne_zero.mp b.property
  exact(IsFractionRing.injective (SourceRing n) (dHM n)) (h.trans (map_zero _).symm)
 have hclear (c:dHM n) (hc:c∈coeffs):
   ∃r:SourceRing n,algebraMap (SourceRing n) (dHM n) r=s*c:=by
  simpa only[s,IsLocalization.IsInteger,RingHom.mem_rangeS,id_eq,Algebra.smul_def]
   using hb c hc
 obtain⟨p,hp,hpx⟩:=uGg J d P hP s fun m hm=>
  hclear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
 obtain⟨q,hq,hqt⟩:=uGg J e Q hQ s fun m hm=>
  hclear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
 exact⟨s,hs,p,q,hp,hq,hpx,hqt⟩
theorem proof:mlR.c2:=by
 intro n J
 exact⟨{
  toSlice:=toSlice J
  uGL:=toSlice_injective J
  m5y:=toSlice_cut J
  uGR:=toSlice_map_box J
  uGh:=toSlice_clear_boxes J
 }⟩
end
end mlT
end
section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace mlS
noncomputable section
open a6C dHt mlR MvPolynomial
variable{n:ℕ}(J:Ideal (SourceRing n))
local instance:CommRing (uc4 J):=
 Subalgebra.toCommRing (R:=FX) (A:=AddMonoidAlgebra (Affine J) (ℕ×ℕ)) (uc4 J)
private theorem uG0(d:ℕ×ℕ){x:Affine J}(hx:x∈uGu J d)
  (h:x=0):d4m d x hx=0:=by
 subst x
 apply Subtype.ext
 change AddMonoidAlgebra.single d 0=0
 exact AddMonoidAlgebra.single_zero _
private def uGO(d:ℕ×ℕ)(p:uF3 J)(hp:p∈uG5 J d):
  MvPolynomial (Option (Fin n)) (uc4 J):=
 AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.support
  (fun m=>d4m d (p.coeff m) (hp m)) fun m hm=>by
   by_contra h
   have hz:=MvPolynomial.notMem_support_iff.mp h
   exact hm (uG0 J d (hp m) hz))
private theorem uGj(d:ℕ×ℕ)(p:uF3 J)(hp:p∈uG5 J d)
  (m:Option (Fin n) →₀ ℕ):
  (uGO J d p hp).coeff m=d4m d (p.coeff m) (hp m):=rfl
private def uGJ:MvPolynomial (Option (Fin n)) (uc4 J):=
 C (uHt J)-C (U J)*MvPolynomial.X none
private theorem uHn(d:ℕ×ℕ)(p:uF3 J)
  (hp:p∈uG5 J d)(m:Option (Fin n) →₀ ℕ):
  (uc4 J).val ((uGJ J*uGO J d p hp).coeff m) =
   AddMonoidAlgebra.single ((1,0)+d) ((uG6 J*p).coeff m):=by
 classical
 have hy:(uc4 J).val (uHt J)=AddMonoidAlgebra.single (1,0) (ordinate J):=rfl
 have hu:(uc4 J).val (U J)=AddMonoidAlgebra.single (1,0) 1:=rfl
 have hc:uG6 J*p=C (ordinate J)*p-MvPolynomial.X none*p:=by
  unfold uG6
  exact sub_mul (C (ordinate J)) (MvPolynomial.X none) p
 rw[uGJ,sub_mul,mul_assoc,hc]
 simp only[coeff_sub,coeff_C_mul,coeff_X_mul',uGj,map_sub,map_mul,uHp,hy,hu]
 split_ifs<;>simp only[uHp,map_zero,AddMonoidAlgebra.single_mul_single,
  AddMonoidAlgebra.single_sub,one_mul,mul_zero,sub_zero]
private theorem uGS{R:Type*} [CommRing R](q:uc4 J →+* R)
  (d:ℕ×ℕ)(N:ℕ)(hN:N≤d.1)(p:uF3 J)
  (hp:p∈uG5 J d):
  MvPolynomial.map q (uGO J d p hp) ∈
   (Ideal.span {C (q (uHt J)),C (q (U J))}:
    Ideal (MvPolynomial (Option (Fin n)) R))^N:=by
 classical
 let f:uc4 J →+* MvPolynomial (Option (Fin n)) R:=C.comp q
 have hI:(uGm J).map f =
   (Ideal.span {C (q (uHt J)),C (q (U J))}:
    Ideal (MvPolynomial (Option (Fin n)) R)):=by
  rw[uGm,Ideal.map_span,Set.image_pair,Set.pair_comm]
  rfl
 rw[←hI, ←Ideal.map_pow f (uGm J) N,
  ←support_sum_monomial_coeff (MvPolynomial.map q (uGO J d p hp))]
 refine Ideal.sum_mem _ fun m _=> ?_
 rw[coeff_map,uGj,monomial_eq,mul_comm]
 apply Ideal.mul_mem_left
 exact Ideal.mem_map_of_mem f
  (Ideal.pow_le_pow_right hN (uG1 J d.1 d.2 (hp m)))
private theorem uGs(e:ℕ×ℕ):
  ∃N:ℕ, ∀d:ℕ×ℕ,N≤(e+d).1 →
   ∀p∈uG5 J (e+d),
    uG6 J*p∈uG5 J ((1,0)+d) →
    p∈uG5 J d:=by
 classical
 let a:uc4 J:=d4m e 1 (ifk J e)
 let I:Ideal (uc4 J):=Ideal.span {a}
 let q:=Ideal.Quotient.mk I
 obtain⟨N,hN⟩:=uGD (σ:=Fin n) (q (uHt J)) (q (U J))
 refine⟨N,fun d hd p hp hpq=> ?_⟩
 let r:=uGO J (e+d) p hp
 have hkill:MvPolynomial.map q (uGJ J*r)=0:=by
  apply MvPolynomial.eq_zero_iff.mpr
  intro m
  rw[coeff_map,Ideal.Quotient.eq_zero_iff_mem]
  have hm:(uGJ J*r).coeff m =
    a*d4m ((1,0)+d) ((uG6 J*p).coeff m) (hpq m):=by
   apply Subtype.ext
   change (uc4 J).val ((uGJ J*r).coeff m) =
    (uc4 J).val (a*d4m ((1,0)+d) ((uG6 J*p).coeff m) (hpq m))
   rw[uHn,map_mul,show(uc4 J).val a=AddMonoidAlgebra.single e 1
    from rfl,uHp,AddMonoidAlgebra.single_mul_single,one_mul,add_left_comm e]
  rw[hm,mul_comm]
  exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton a))
 have hz:=hN (MvPolynomial.map q r) (uGS J q _ N hd p hp) (by
  have e:MvPolynomial.map q (uGJ J) =
    C (q (uHt J))-C (q (U J))*MvPolynomial.X none:=by
   have h1:MvPolynomial.map q (uGJ J) +
     MvPolynomial.map q (C (U J)*(MvPolynomial.X none:MvPolynomial (Option (Fin n)) (uc4 J))) =
     MvPolynomial.map q (C (uHt J)):=by
    rw[←RingHom.map_add]
    unfold uGJ
    rw[sub_add_cancel]
   have h2:MvPolynomial.map q (uGJ J)=MvPolynomial.map q (C (uHt J)) -
     MvPolynomial.map q (C (U J)*(MvPolynomial.X none:MvPolynomial (Option (Fin n)) (uc4 J))):=
    eq_sub_of_add_eq h1
   rw[h2,RingHom.map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X]
  rw[←e, ←RingHom.map_mul]
  exact hkill)
 intro m
 have hm:=MvPolynomial.eq_zero_iff.mp hz m
 rw[coeff_map] at hm
 exact(uG2 J e d (hp m)).mp
  (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only[r,uGj] using hm))
theorem proof:mlR.c1:=by
 intro n J _ _
 obtain⟨Nu,hu⟩:=uGs J (1,0)
 obtain⟨Nv,hv⟩:=uGs J (0,1)
 refine⟨max Nu Nv,fun u v hN _=>⟨?_, ?_⟩⟩
 · have hdeg:Nu≤((1,0)+(u,v):ℕ×ℕ).1:=by
    have h:=(le_max_left Nu Nv).trans hN
    change Nu≤1+u
    omega
   simpa only[Prod.mk_add_mk,Nat.zero_add,Nat.add_comm 1 u] using hu (u,v) hdeg
 · have hdeg:Nv≤((0,1)+(u,v):ℕ×ℕ).1:=by
    simpa only[Prod.mk_add_mk,Nat.zero_add] using (le_max_right Nu Nv).trans hN
   simpa only[Prod.mk_add_mk,Nat.zero_add,Nat.add_comm 1 u,Nat.add_comm 1 v] using
    hv (u,v) hdeg
end
end mlS
end
section
namespace mlO
noncomputable section
open a6C dHt mlN MvPolynomial
def c1:Prop:=
 ∀(n:ℕ) (k:Type) [Field k] (I:Ideal (MvPolynomial (Option (Fin n)) k)),
  (∀(u v:ℕ)(x:MvPolynomial (Option (Fin n)) k ⧸ I),
   x∈quotientBidegreeLE I u v↔
    ∃p:uF6 n k,uF1 p (u,v)∧uGn I p=x) ∧
  (∀(side:Bool),uF8 (lYq I side) ∧
   ∀(u v:ℕ) (p:uF6 n k),
    uF1 p ((u,v)+uHm side) →
     (p∈lYq I side↔uGn I p∈quotientBidegreeLE I u v))
def c2:Prop:=
 ∀(n:ℕ) (I:Ideal (uF6 n FX))
  (p:uF6 n (dHM n)),uGE n*p∈uGt I →
  ∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (uGU i)^e*p∈uGt I
private theorem uGp(n:ℕ):ljP (uGE n)=dJc n:=by
 simp[uGE,dJc,ljP,uGU,pad]
private theorem uGb(n:ℕ):uF1 (uGE n) (0,1):=by
 unfold uGE
 apply IsWeightedHomogeneous.sub
 · apply IsWeightedHomogeneous.sum
   intro j _
   exact(isWeightedHomogeneous_X (dHM n) (uGa n) (uGU (some j))).C_mul _
 · exact(isWeightedHomogeneous_X (dHM n) (uGa n) (uGU none)).C_mul _
private theorem uGW{n:ℕ}{k:Type} [Field k]
  {p:uF6 n k}{a b:ℕ}(hp:uF1 p (a,b)):
  p.IsWeightedHomogeneous (uGV n) b:=by
 intro d hd
 have hweight:Finsupp.weight (uGV n) d=(Finsupp.weight (uGa n) d).2:=by
  simp only[Finsupp.weight_apply,Finsupp.sum,Prod.snd_sum,Prod.smul_snd,uGV]
 exact hweight.trans (congrArg Prod.snd (hp hd))
private theorem uGd{n:ℕ}(J:Ideal (SourceRing n))(side:Bool):
  lYq (extendedIdeal J) side=uGt (lYq J side):=by
 simp only[lYq,uGt,Ideal.map_sup,Ideal.map_span,Set.image_singleton,
  MvPolynomial.map_X,uGG J]
theorem dIQ(h1:c1)(h2:c2):mlN.c1:=by
 intro n J _ _
 obtain⟨hlift,hboundary⟩:=h1 n (dHM n) (extendedIdeal J)
 have abw (side:Bool):
   ∃N:ℕ, ∀(v:ℕ) (p:uF6 n (dHM n)),N≤v →
    p.IsWeightedHomogeneous (uGV n) v →
    uGE n*p∈lYq (extendedIdeal J) side →
    p∈lYq (extendedIdeal J) side:=by
  apply uGN _ (uGE n) (hboundary side).1
  intro p hp i
  rw[uGd J side] at hp ⊢
  exact h2 n (lYq J side) p hp i
 obtain⟨Nu,hNu⟩:=abw false
 obtain⟨Nv,hNv⟩:=abw true
 have step (side:Bool) (u v:ℕ) (x:uF5 J)
   (hx:x∈box J ((u,v)+uHm side).1 ((u,v)+uHm side).2)
   (hqx:uGl J (dJc n)*x∈box J u (v+1))
   (hreg:∀(p:uF6 n (dHM n)),
    p.IsWeightedHomogeneous (uGV n) ((u,v)+uHm side).2 →
    uGE n*p∈lYq (extendedIdeal J) side →
    p∈lYq (extendedIdeal J) side):
   x∈box J u v:=by
  obtain⟨p,hp,he⟩:=(hlift _ _ _).mp hx
  have hprod:uF1 (uGE n*p) ((u,v+1)+uHm side):=by
   have ht:=(uGb n).mul hp
   convert ht using 1
   cases side<;>simp[uHm,Nat.add_comm,Nat.add_left_comm]
  have hq:uGn (extendedIdeal J) (uGE n)=uGl J (dJc n):=by
   change Ideal.Quotient.mk (extendedIdeal J) (ljP (uGE n))=_
   rw[uGp]
  have hmem:uGE n*p∈lYq (extendedIdeal J) side:=by
   apply((hboundary side).2 u (v+1) _ hprod).mpr
   simpa only[map_mul,hq,he] using hqx
  rw[←he]
  exact((hboundary side).2 u v p hp).mp (hreg p (uGW hp) hmem)
 refine⟨max Nu Nv, ?_⟩
 intro u v _ hv
 have hu':Nu≤v:=(le_max_left _ _).trans hv
 have hv':Nv≤v+1:=(le_max_right _ _).trans (hv.trans (Nat.le_succ _))
 constructor
 · intro x hx hqx
   exact step false u v x hx hqx (fun p=>hNu v p hu')
 · intro x hx hqx
   exact step true u v x hx hqx (fun p=>hNv (v+1) p hv')
end
end mlO
end
section
namespace mlQ
noncomputable section
open a6C dHt mlO MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
private theorem uGQ{R:Type*} [CommRing R](a b:R)(q:Polynomial R)
  (h:(Polynomial.C a*Polynomial.X+Polynomial.C b)*q=0):
  ∃e:ℕ,Polynomial.C a^e*q=0:=by
 let S:=Localization.Away a
 let M:Submonoid (Polynomial R):=(Submonoid.powers a).map Polynomial.C
 let:IsLocalization M (Polynomial S):=Polynomial.isLocalization _ _
 let f:=algebraMap (Polynomial R) (Polynomial S)
 have hz:f q=0:=by
  change Polynomial.map (algebraMap R S) q=0
  rcases subsingleton_or_nontrivial S with hS | hS
  · let:=hS
    exact Subsingleton.elim _ _
  · let:=hS
    have hu:IsUnit (algebraMap R S a):=
     IsLocalization.map_units S (⟨a,Submonoid.mem_powers a⟩:Submonoid.powers a)
    have hu':IsUnit
      (Polynomial.C (algebraMap R S a)*Polynomial.X +
       Polynomial.C (algebraMap R S b)).leadingCoeff:=by
     rwa[Polynomial.leadingCoeff_linear hu.ne_zero]
    apply(Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hu').mp
    have hm:=congrArg f h
    change Polynomial.map (algebraMap R S) _=Polynomial.map (algebraMap R S) 0 at hm
    simpa only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
     Polynomial.map_zero] using hm
 obtain⟨m,hm⟩:=(IsLocalization.map_eq_zero_iff M (Polynomial S) q).mp hz
 have hmem:=m.property
 change (m:Polynomial R)∈(Submonoid.powers a).map Polynomial.C at hmem
 rw[Submonoid.map_powers] at hmem
 obtain⟨e,he⟩:=hmem
 change Polynomial.C a^e=(m:Polynomial R) at he
 exact⟨e,by simpa only[he] using hm⟩
private theorem uGx{R σ:Type*} [CommRing R][Fintype σ]
  (a:σ→R)(q:MvPolynomial σ R)
  (h:(∑j,C (a j)*MvPolynomial.X j)*q=0)(i:σ):
  ∃e:ℕ,C (a i)^e*q=0:=by
 classical
 let E:=(renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
  (optionEquivLeft R {j:σ // j≠i})
 have hC (r:R):E (C r)=Polynomial.C (C r):=by
  simp[E,renameEquiv_apply]
 have hi:E (MvPolynomial.X i)=Polynomial.X:=by
  simp[E,renameEquiv_apply]
 let s:Finset σ:=Finset.univ.erase i
 let b:MvPolynomial {j:σ // j≠i} R:=
  ∑j∈s.attach,C (a j.val)*MvPolynomial.X ⟨j.val,(Finset.mem_erase.mp j.property).1⟩
 have hb:E (∑j∈s,C (a j)*MvPolynomial.X j)=Polynomial.C b:=by
  rw[←Finset.sum_attach s]
  simp only[b,map_sum,map_mul,hC]
  apply Finset.sum_congr rfl
  intro j _
  rw[show E (MvPolynomial.X (j:σ))=Polynomial.C (MvPolynomial.X ⟨j.val,
   (Finset.mem_erase.mp j.property).1⟩) by
   simp[E,renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_of_ne (Finset.mem_erase.mp j.property).1]]
 have hg:E (∑j,C (a j)*MvPolynomial.X j) =
   Polynomial.C (C (a i))*Polynomial.X+Polynomial.C b:=by
  rw[←Finset.sum_erase_add _ _ (Finset.mem_univ i),map_add,map_mul,hi,hC,hb,add_comm]
 have hz:(Polynomial.C (C (a i))*Polynomial.X+Polynomial.C b)*E q=0:=by
  simpa only[map_mul,map_zero,hg] using congrArg E h
 obtain⟨e,he⟩:=uGQ (C (a i)) b (E q) hz
 refine⟨e,E.injective ?_⟩
 simpa only[map_mul,map_pow,map_zero,hC] using he
private def uHa(n:ℕ):Option (Fin n)→uF6 n FX
 | none=> -MvPolynomial.X (uGU none)
 | some i=>MvPolynomial.X (uGU (some i))
theorem proof:mlO.c2:=by
 classical
 intro n I p hp i
 let A:=uF6 n FX
 let R:=SourceRing n
 let B:=uF6 n R
 let L:=uF6 n (dHM n)
 let M:Submonoid B:=(nonZeroDivisors R).map C
 let:IsLocalization M L:=MvPolynomial.isLocalization _ _
 let j:A →+* B:=MvPolynomial.map (C:FX →+* R)
 let J:Ideal B:=I.map j
 let g:B:= ∑k,j (uHa n k)*C (MvPolynomial.X k:R)
 let E:=(commAlgEquiv FX (uF7 n) (Option (Fin n))).toRingHom
 have hE:E.comp j=C:=by
  apply MvPolynomial.ringHom_ext
  · intro r
    change commAlgEquiv FX (uF7 n) (Option (Fin n)) (MvPolynomial.map C (C r))=C (C r)
    rw[map_C,commAlgEquiv_C,map_C]
  · intro k
    change commAlgEquiv FX (uF7 n) (Option (Fin n)) (MvPolynomial.map C (MvPolynomial.X k)) =
     C (MvPolynomial.X k)
    rw[map_X,commAlgEquiv_X]
 let Q:B →+* MvPolynomial (Option (Fin n)) (A ⧸ I):=
  (MvPolynomial.map (Ideal.Quotient.mk I)).comp E
 have hQ:RingHom.ker Q=J:=by
  change (RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I))).comap E=J
  rw[MvPolynomial.ker_map,Ideal.mk_ker, ←hE, ←Ideal.map_map]
  exact Ideal.comap_map_of_bijective E (commAlgEquiv FX (uF7 n) (Option (Fin n))).bijective
 have hQj (x:A):Q (j x)=C (Ideal.Quotient.mk I x):=by
  have hx:=RingHom.congr_fun hE x
  change E (j x)=C x at hx
  simp[Q,hx]
 have hQX (k:Option (Fin n)):Q (C (MvPolynomial.X k:R))=MvPolynomial.X k:=by
  change MvPolynomial.map (Ideal.Quotient.mk I)
   (commAlgEquiv FX (uF7 n) (Option (Fin n)) (C (MvPolynomial.X k)))=MvPolynomial.X k
  rw[commAlgEquiv_C_X,map_X]
 have hQg:Q g= ∑k,C (Ideal.Quotient.mk I (uHa n k))*MvPolynomial.X k:=by
  simp only[g,map_sum,map_mul,hQj,hQX]
 have hj:(algebraMap B L).comp j=MvPolynomial.map (algebraMap FX (dHM n)):=by
  apply RingHom.ext
  intro x
  change MvPolynomial.map (algebraMap R (dHM n)) (MvPolynomial.map C x)=_
  rw[MvPolynomial.map_map]<;>rfl
 have hJ:J.map (algebraMap B L)=uGt I:=by
  change (I.map j).map (algebraMap B L)=uGt I
  rw[Ideal.map_map,hj,uGt]
 have hg:algebraMap B L g=uGE n:=by
  have hj' (x:A):algebraMap B L (j x)=MvPolynomial.map (algebraMap FX (dHM n)) x:=
   RingHom.congr_fun hj x
  have hCX (k:Option (Fin n)):
    algebraMap B L (C (MvPolynomial.X k:R))=C (dLA k):=by
   change MvPolynomial.map (algebraMap R (dHM n)) (C (MvPolynomial.X k))=_
   rw[map_C]<;>rfl
  have hterm (k:Option (Fin n)):
    algebraMap B L (j (uHa n k)*C (MvPolynomial.X k:R)) =
     C (dLA k)*MvPolynomial.map (algebraMap FX (dHM n))
      (uHa n k):=by
   rw[map_mul,hj',hCX,mul_comm]
  calc
   algebraMap B L g= ∑k,C (dLA k) *
     MvPolynomial.map (algebraMap FX (dHM n)) (uHa n k):=by
    simp only[g,map_sum,hterm]
   _=uGE n:=by
    rw[Fintype.sum_option]
    simp only[uHa,map_X,map_neg,uGE,sub_eq_add_neg]
    rw[add_comm]
    exact congrArg (fun z:L=>
     (∑k:Fin n,C (dLA (some k))*MvPolynomial.X (uGU (some k)))+z)
     (mul_neg (C (dLA (n:=n) none):L) (MvPolynomial.X (uGU none)))
 obtain⟨q,s,rfl⟩:=IsLocalization.exists_mk'_eq M p
 rw[←hg, ←hJ,IsLocalization.mul_mk'_eq_mk'_of_mul,
  IsLocalization.mk'_mem_map_algebraMap_iff] at hp
 obtain⟨d,hd,hmem⟩:=hp
 have hz:Q g*Q (d*q)=0:=by
  rw[←map_mul, ←RingHom.mem_ker,hQ, ←mul_left_comm]
  exact hmem
 rw[hQg] at hz
 obtain⟨e,he⟩:=uGx (fun k=>Ideal.Quotient.mk I (uHa n k))
  (Q (d*q)) hz i
 have ht:d*(j (uHa n i)^e*q)∈J:=by
  rw[←hQ,RingHom.mem_ker,mul_left_comm,map_mul,map_pow,hQj]
  exact he
 have hpow:algebraMap B L (j (uHa n i))^e*IsLocalization.mk' L q s ∈
   uGt I:=by
  rw[←hJ, ←map_pow,IsLocalization.mul_mk'_eq_mk'_of_mul,
   IsLocalization.mk'_mem_map_algebraMap_iff]
  exact⟨d,hd,ht⟩
 refine⟨e, ?_⟩
 have hji:algebraMap B L (j (uHa n i)) =
   MvPolynomial.map (algebraMap FX (dHM n)) (uHa n i):=
  RingHom.congr_fun hj _
 rw[hji] at hpow
 cases i with
 | some k=>simpa[uHa] using hpow
 | none=>
  simp only[uHa,map_neg,map_X, ←neg_one_mul (MvPolynomial.X (uGU none):L),
   mul_pow,mul_assoc] at hpow
  exact((uGt I).unit_mul_mem_iff_mem (isUnit_one.neg.pow e)).mp hpow
end
end mlQ
end
section
namespace mlP
noncomputable section
open mlO MvPolynomial
private def tag:(ℕ×ℕ) →+ (Bool →₀ ℕ) where
 toFun d:=Finsupp.single false d.1+Finsupp.single true d.2
 map_zero':=by simp
 map_add' d e:=by
  ext i
  cases i<;>simp
@[simp] private theorem uHd (d:ℕ×ℕ):tag d false=d.1:=by
 simp[tag]
@[simp] private theorem uHf (d:ℕ×ℕ):tag d true=d.2:=by
 simp[tag]
private theorem tag_injective:Function.Injective tag:=by
 intro d e h
 exact Prod.ext (by simpa using DFunLike.congr_fun h false)
  (by simpa using DFunLike.congr_fun h true)
private theorem uHg(side:Bool):tag (uHm side)=Finsupp.single side 1:=by
 ext i
 cases side<;>cases i<;>simp[uHm]
private theorem uHe(m:Bool →₀ ℕ):tag (m false,m true)=m:=by
 ext i
 cases i<;>simp
variable{n:ℕ}{k:Type} [Field k]
private theorem uHs(e:Option (Fin n) →₀ ℕ)(t:Bool →₀ ℕ):
  Finsupp.weight (uGa n) (e.sumElim t)=(e none+t false,e.some.degree+t true):=by
 apply Prod.ext
 · simp[Finsupp.weight_eq_sum,Prod.fst_sum,Fintype.sum_sum_type,
    Fintype.sum_option,Fintype.univ_bool,uGa,group,uHm]
 · simp[Finsupp.weight_eq_sum,Prod.snd_sum,Fintype.sum_sum_type,
    Fintype.sum_option,Fintype.univ_bool,uGa,group,uHm,Finsupp.degree_eq_sum,
    Finsupp.some_apply]
private theorem uGr(e:Option (Fin n) →₀ ℕ)(t:Bool →₀ ℕ)(c:k):
  ljP (monomial (e.sumElim t) c)=monomial e c:=by
 rw[ljP,aeval_monomial,Finsupp.prod_sumElim,algebraMap_eq,monomial_eq]
 simp[Finsupp.prod]
private theorem uGq{p:uF6 n k}{u v:ℕ}
  (h:uF1 p (u,v)):
  ljP p∈restrictBidegree (Fin n) k u v:=by
 rw[p.as_sum,map_sum]
 apply Submodule.sum_mem
 intro d hd
 have hw:=h (mem_support_iff.mp hd)
 rw[←Finsupp.comapDomain_sumElim_comapDomain d,uHs] at hw
 rw[←Finsupp.comapDomain_sumElim_comapDomain d,uGr]
 apply mem_restrictBidegree.mpr
 intro m hm
 have he:=Finset.mem_singleton.mp (support_monomial_subset hm)
 subst m
 have hu:=congrArg Prod.fst hw
 have hv:=congrArg Prod.snd hw
 exact⟨(Nat.le_add_right _ _).trans_eq hu,(Nat.le_add_right _ _).trans_eq hv⟩
private theorem uGK(p:MvPolynomial (Option (Fin n)) k)(u v:ℕ)
  (h:p∈restrictBidegree (Fin n) k u v):
  ∃q:uF6 n k,uF1 q (u,v)∧ljP q=p:=by
 classical
 let lift (e:Option (Fin n) →₀ ℕ):uF6 n k:=
  monomial (e.sumElim (tag (u-e none,v-e.some.degree))) (p.coeff e)
 refine⟨∑e∈p.support,lift e, ?_, ?_⟩
 · apply IsWeightedHomogeneous.sum
   intro e he
   obtain⟨hu,hv⟩:=mem_restrictBidegree.mp h e he
   apply isWeightedHomogeneous_monomial
   rw[uHs,uHd,uHf,Nat.add_sub_of_le hu,Nat.add_sub_of_le hv]
 · rw[map_sum]
   conv_rhs=>rw[p.as_sum]
   exact Finset.sum_congr rfl fun e _=>uGr _ _ _
variable(I:Ideal (MvPolynomial (Option (Fin n)) k))
private theorem uGP(u v:ℕ)(x:MvPolynomial (Option (Fin n)) k ⧸ I):
  x∈quotientBidegreeLE I u v↔
   ∃p:uF6 n k,uF1 p (u,v)∧uGn I p=x:=by
 rw[mem_quotientBidegreeLE]
 constructor
 · rintro ⟨p,hp,rfl⟩
   obtain⟨q,hq,he⟩:=uGK p u v hp
   exact⟨q,hq,by simp[uGn,he]⟩
 · rintro ⟨p,hp,rfl⟩
   exact⟨ljP p,uGq hp,rfl⟩
@[simp] private theorem uGo (side:Bool):
  uGn I (MvPolynomial.X (pad side))=1:=by
 simp[uGn,ljP,pad]
private theorem uGz(i:uF7 n):
  uGy I (MvPolynomial.X i)=C (uGn I (MvPolynomial.X i))*MvPolynomial.X (group i):=by
 simp[uGy]
@[simp] private theorem uGC (side:Bool):
  uGy I (MvPolynomial.X (pad side))=MvPolynomial.X side:=by
 rw[uGz,uGo,map_one,one_mul]
 rfl
private theorem uGB(d:uF7 n →₀ ℕ)(c:k):
  uGy I (monomial d c) =
   monomial (tag (Finsupp.weight (uGa n) d)) (uGn I (monomial d c)):=by
 classical
 induction d using Finsupp.induction with
 | zero=>
   simp only[map_zero,monomial_zero']
   rw[←MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin n)) k ⧸ I),
    MvPolynomial.algebraMap_eq]
 | single_add i e d _ _ ih=>
   rw[add_comm (Finsupp.single i e) d]
   simp only[monomial_add_single,map_mul,map_pow,map_add,Finsupp.weight_single,ih]
   rw[uGz,C_mul_X_eq_monomial,monomial_pow,monomial_mul_monomial,
    map_nsmul tag,show uGa n i=uHm (group i) from rfl,uHg]
private theorem uGA{d:ℕ×ℕ}{p:uF6 n k}
  (hp:uF1 p d):
  uGy I p=monomial (tag d) (uGn I p):=by
 conv_lhs=>rw[p.as_sum,map_sum]
 conv_rhs=>rw[p.as_sum,map_sum,map_sum]
 exact Finset.sum_congr rfl fun e he=>by
  rw[uGB,hp (mem_support_iff.mp he)]
private theorem uGk{D:Type} [AddCommMonoid D][DecidableEq D]
  (w:uF7 n→D)(s:D)(d:uF7 n →₀ ℕ)(c:k):
  weightedHomogeneousComponent w s (monomial d c) =
   if Finsupp.weight w d=s then monomial d c else 0:=by
 classical
 ext e
 by_cases h:d=e
 · subst e
   by_cases hw:Finsupp.weight w d=s <;>
    simp[coeff_weightedHomogeneousComponent,hw]
 · by_cases hw:Finsupp.weight w d=s <;>
    simp[coeff_weightedHomogeneousComponent,h,hw]
private theorem uGi{D:Type} [AddCommMonoid D][DecidableEq D]
  (w:uF7 n→D)(f:ℕ×ℕ→D)
  (hf:∀d:uF7 n →₀ ℕ,Finsupp.weight w d=f (Finsupp.weight (uGa n) d))
  (s:D)(p:uF6 n k)(b:ℕ×ℕ):
  (uGy I (weightedHomogeneousComponent w s p)).coeff (tag b) =
   if f b=s then (uGy I p).coeff (tag b) else 0:=by
 classical
 induction p using MvPolynomial.induction_on' with
 | monomial d c=>
   rw[uGk,hf]
   by_cases h:Finsupp.weight (uGa n) d=b
   · rw[h]
     split<;>simp[uGB, *]
   · have ht:tag (Finsupp.weight (uGa n) d)≠tag b:=fun ht=>
      h (tag_injective ht)
     split<;>simp[uGB,ht]
 | add a b ha hb=>
   simp only[map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb]
   split<;>simp
private theorem uGI:uF8 (uGF I):=by
 intro p hp v
 change uGy I p=0 at hp
 change uGy I (weightedHomogeneousComponent (uGV n) v p)=0
 have hw (d:uF7 n →₀ ℕ):
   Finsupp.weight (uGV n) d=(Finsupp.weight (uGa n) d).2:=by
  simp only[Finsupp.weight_apply,Finsupp.sum,Prod.snd_sum,Prod.smul_snd,uGV]
 ext m
 rw[←uHe m,uGi I (uGV n) Prod.snd hw,hp]
 simp
private theorem uHb(side:Bool)(a:uF6 n k)(v:ℕ):
  weightedHomogeneousComponent (uGV n) v (a*MvPolynomial.X (pad side)) ∈
   Ideal.span ({MvPolynomial.X (pad side)}:Set (uF6 n k)):=by
 classical
 induction a using MvPolynomial.induction_on' with
 | monomial d c=>
   rw[show monomial d c*MvPolynomial.X (pad side) =
     monomial (d+Finsupp.single (pad side) 1) c by rw[monomial_add_single,pow_one],
    uGk]
   split
   · rw[monomial_add_single,pow_one]
     exact Ideal.mem_span_singleton'.mpr ⟨monomial d c,rfl⟩
   · exact(Ideal.span _).zero_mem
 | add a b ha hb=>
   rw[add_mul,map_add]
   exact(Ideal.span _).add_mem ha hb
private theorem uGf(side:Bool):uF8 (lYq I side):=by
 intro p hp v
 rw[lYq,sup_comm,Ideal.mem_span_singleton_sup] at hp
 obtain⟨a,b,hb,rfl⟩:=hp
 rw[map_add]
 exact(lYq I side).add_mem (Ideal.mem_sup_right (uHb side a v))
  (Ideal.mem_sup_left (uGI I b hb v))
private theorem uGe(side:Bool)(u v:ℕ)(p:uF6 n k)
  (hp:uF1 p ((u,v)+uHm side)):
  p∈lYq I side↔uGn I p∈quotientBidegreeLE I u v:=by
 classical
 rw[uGP,lYq,sup_comm,Ideal.mem_span_singleton_sup]
 constructor
 · rintro ⟨a,b,hb,he⟩
   change uGy I b=0 at hb
   have heval:uGy I a*MvPolynomial.X side=uGy I p:=by
    simpa only[map_add,map_mul,uGC,hb,add_zero] using congrArg (uGy I) he
   let q:=weightedHomogeneousComponent (uGa n) (u,v) a
   have hq:uF1 q (u,v):=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
   have hc:(uGy I a).coeff (tag (u,v))=uGn I p:=by
    have h:=congrArg (fun f:MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I)=>
     f.coeff (tag ((u,v)+uHm side))) heval
    rw[uGA I hp] at h
    simpa only[map_add,uHg,coeff_mul_X,coeff_monomial,Finsupp.single_apply,ite_true] using h
   refine⟨q,hq, ?_⟩
   have h:=uGi I (uGa n) id (fun _=>rfl) (u,v) a (u,v)
   simp only[id_eq,ite_true] at h
   change (uGy I q).coeff (tag (u,v))=_ at h
   simpa only[uGA I hq,coeff_monomial,Finsupp.single_apply,ite_true,hc] using h
 · rintro ⟨q,hq,he⟩
   have hmul:uF1 (q*MvPolynomial.X (pad side)) ((u,v)+uHm side):=
    hq.mul (isWeightedHomogeneous_X k (uGa n) (pad side))
   refine⟨q,p-q*MvPolynomial.X (pad side), ?_,by ring⟩
   change uGy I (p-q*MvPolynomial.X (pad side))=0
   rw[map_sub,uGA I hp,uGA I hmul]
   simp[he]
theorem proof:mlO.c1:=by
 intro n k _ I
 exact⟨uGP I,fun side=>⟨uGf I side,uGe I side⟩⟩
end
end mlP
end
end
end
end

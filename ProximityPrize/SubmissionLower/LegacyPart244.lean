-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart228
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
-- Adapted from the promoted 69.62 lower proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
namespace fAU.mTH
set_option autoImplicit true
open _root_.fAU.fA2
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
abbrev hOd(a b:ℕ):=Fin (a+1)×Fin (b+1)
def mKG{a b:ℕ}(d:ℕ)(m:hOd a b):ℕ:=d*m.1.val
private theorem mT2(a b d W:ℕ)(hW:d*a≤W):
  2*(∑m:hOd a b,(W-mKG d m))+d*(b+1)*a*(a+1) =
   2*((a+1)*(b+1))*W:=by
 have split:(∑m:hOd a b,(W-mKG d m)) +
   (∑m:hOd a b,mKG d m)=((a+1)*(b+1))*W:=by
  rw[←Finset.sum_add_distrib]
  calc
   _= ∑_:hOd a b,W:=Finset.sum_congr rfl (fun m _=>Nat.sub_add_cancel
    ((Nat.mul_le_mul_left d (Nat.le_of_lt_succ m.1.isLt)).trans hW))
   _=_:=by simp
 have weight:2*(∑m:hOd a b,mKG d m)=d*(b+1)*a*(a+1):=by
  rw[Fintype.sum_prod_type]
  simp only[mKG,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  simp only[←mul_assoc, ←Finset.mul_sum]
  have sum:(∑i:Fin (a+1),i.val)= ∑i∈range (a+1),i:=
   Fin.sum_univ_eq_sum_range (fun i=>i) (a+1)
  rw[sum]
  calc
   _=d*(b+1)*((∑i∈range (a+1),i)*2):=by ring
   _=_:=by rw[Finset.sum_range_id_mul_two,Nat.add_sub_cancel];ring
 calc
  _=2*((∑m:hOd a b,(W-mKG d m)) +
    (∑m:hOd a b,mKG d m)):=by rw[←weight, ←Nat.mul_add]
  _=_:=by rw[split];ring
def mTT(v:ℕ):ℕ:=36*v
def mTW(v:ℕ):ℕ:=35*v
def mTV(e:ℕ):ℕ:=6*e
def mTJ(e:ℕ):ℕ:=7*e
def mTQ(e d:ℕ):ℕ:=((6*e+4)/5)*d
def mTX(e d:ℕ):ℕ:=6*e*d+1
def width(e d:ℕ):ℕ:=mTQ e d+mTX e d
abbrev lMK(e v:ℕ):=hOd (mTJ e) (mTT v)
abbrev mTI(e v:ℕ):=hOd (mTV e) (mTW v)
private theorem mTM(e v d:ℕ)(he:2≤e)(hd:0<d):
  (Fintype.card (lMK e v)-Fintype.card (mTI e v))*width e d +
   (∑m:mTI e v,(mTX e d-mKG d m)) <
   ∑m:lMK e v,(width e d-mKG d m):=by
 let N:=(7*e+1)*(36*v+1)
 let K:=(6*e+1)*(35*v+1)
 have kN:K≤N:=Nat.mul_le_mul (by omega) (by omega)
 have aaS:d*(7*e)≤width e d:=by
  unfold width mTQ mTX
  have h1:7*e≤(6*e+4)/5+6*e:=by omega
  calc d*(7*e)=(7*e)*d:=Nat.mul_comm _ _
   _≤((6*e+4)/5+6*e)*d:=Nat.mul_le_mul_right d h1
   _=((6*e+4)/5)*d+6*e*d:=Nat.add_mul _ _ _
   _≤_:=by omega
 have small:d*(6*e)≤mTX e d:=by
  unfold mTX;rw[Nat.mul_comm d (6*e)];omega
 let src:= ∑m:lMK e v,(width e d-mKG d m)
 let qt:= ∑m:mTI e v,(mTX e d-mKG d m)
 have dl:2*src+d*(36*v+1)*(7*e)*(7*e+1)=2*N*width e d:=
  mT2 (7*e) (36*v) d (width e d) aaS
 have ds:2*qt+d*(35*v+1)*(6*e)*(6*e+1)=2*K*mTX e d:=
  mT2 (6*e) (35*v) d (mTX e d) small
 have total:2*N*width e d=2*((N-K)*width e d)+2*K*width e d:=by
  calc
   _=2*(N-K+K)*width e d:=by rw[Nat.sub_add_cancel kN]
   _=_:=by ring
 have hhc:12*e*d≤10*mTQ e d:=by
  unfold mTQ
  have h1:12*e≤10*((6*e+4)/5):=by omega
  calc 12*e*d≤(10*((6*e+4)/5))*d:=Nat.mul_le_mul_right d h1
   _=10*(((6*e+4)/5)*d):=by ring
 have h2Kw:5*(2*K*mTX e d)+12*e*d*K≤5*(2*K*width e d):=by
  have h1:=Nat.mul_le_mul_left K hhc
  unfold width
  linarith only[h1]
 have hdiff:5*(d*(36*v+1)*(7*e)*(7*e+1))+d*(7*e*(e+30*v+1)) =
   5*(d*(35*v+1)*(6*e)*(6*e+1))+12*e*d*K:=by
  dsimp only[K];ring
 have positive:0<d*(7*e*(e+30*v+1)):=by positivity
 have mTK:Fintype.card (lMK e v)=N∧Fintype.card (mTI e v)=K:=by
  constructor
  · change Fintype.card (Fin (7*e+1)×Fin (36*v+1))=(7*e+1)*(36*v+1)
    rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  · change Fintype.card (Fin (6*e+1)×Fin (35*v+1))=(6*e+1)*(35*v+1)
    rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
 rw[mTK.1,mTK.2]
 change (N-K)*width e d+qt<src
 omega
theorem mTZ{F:Type*} [Field F]{α:Type*} [Finite α]
  {e v d:ℕ}(he:2≤e)(hd:0<d)(A:Matrix α (lMK e v) (Polynomial F))
  (aFJ:∀i j,(A i j).natDegree≤mKG d j)
  (ker:Fintype.card (mTI e v)≤Module.finrank (FractionRing (Polynomial F))
   (LinearMap.ker (A.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))).mulVecLin)):
  Module.finrank F (mJF.Coeffs F
   (fun j:mTI e v=>mKG d j) (mTX e d)) <
   Module.finrank F (LinearMap.ker (mJF.evaluation A
    (mKG d) (width e d))):=by
 have lower:=mJF.mOh A (mKG d) (width e d)
  aFJ (Fintype.card (mTI e v)) ker
 have aaS:=mTM e v d he hd
 have dim:Module.finrank F (mJF.Coeffs F
   (fun j:mTI e v=>mKG d j) (mTX e d)) =
   ∑j:mTI e v,(mTX e d-mKG d j):=by
  simp[mJF.Coeffs,Module.finrank_pi_fintype,(degreeLTEquiv F _).finrank_eq]
 rw[dim]
 omega
end
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
noncomputable section
open Polynomial Matrix Finset
open scoped BigOperators Polynomial Matrix
private def mT3{A:Type*} [CommSemiring A]{a b:ℕ}(v:hOd a b→A):Curve A:=
 ∑m:hOd a b,MvPolynomial.monomial (exponent m) (v m)
private theorem mTL{A:Type*} [CommSemiring A]{a b:ℕ}
  (v:hOd a b→A)(j:hOd a b):(mT3 v).coeff (exponent j)=v j:=by
 classical
 rw[mT3,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
 · simp
 · intro k _ neq
   rw[MvPolynomial.coeff_monomial,if_neg (exponent_injective.ne neq)]
private theorem mT4{A:Type*} [CommSemiring A]{a b:ℕ}(v:hOd a b→A):
  mT3 v∈Box A a b:=by
 classical
 change ∀m∈(mT3 v).support,m∈l2w a b
 intro m mem
 by_contra fit
 apply MvPolynomial.mem_support_iff.mp mem
 rw[mT3,MvPolynomial.coeff_sum]
 apply Finset.sum_eq_zero
 intro j _
 rw[MvPolynomial.coeff_monomial]
 apply if_neg
 intro eq
 apply fit
 rw[←eq]
 exact⟨by simpa only[mLj] using Nat.le_of_lt_succ j.1.isLt,
  by simpa only[mLk] using Nat.le_of_lt_succ j.2.isLt⟩
private theorem mT5{A:Type*} [CommSemiring A]{a b:ℕ}(Q:Curve A)
  (fit:Q∈Box A a b):mT3 (fun j:hOd a b=>Q.coeff (exponent j))=Q:=by
 classical
 ext m
 by_cases has:∃j:hOd a b,exponent j=m
 · obtain⟨j,rfl⟩:=has
   exact mTL _ j
 have zero (W:Curve A) (hW:W∈Box A a b):W.coeff m=0:=by
  by_contra hn
  exact has (mLi (hW (MvPolynomial.mem_support_iff.mpr hn)))
 rw[zero _ (mT4 _),zero _ fit]
def fCI{F:Type*} [Field F](z:F)(S:(Polynomial F)):Curve (Polynomial F) →+* (Polynomial F):=
 MvPolynomial.eval (fun j:Index=>j.elim S (fun _=>C z))
def mTR{F α:Type*} [Field F](z:α→F)(S:α→(Polynomial F))(a b:ℕ):
  Matrix α (hOd a b) (Polynomial F):=
 Matrix.of fun i j=>S i^j.1.val*C (z i^j.2.val)
private theorem mTS{F α:Type*} [Field F]
  (z:α→F)(S:α→(Polynomial F))(d a b:ℕ)(deg:∀i,(S i).natDegree≤d):
  ∀i j,(mTR z S a b i j).natDegree≤mKG d j:=by
 intro i j
 have h:=Polynomial.natDegree_mul_le
  (p:=S i^j.1.val) (q:=C (z i^j.2.val))
 rw[natDegree_C,add_zero] at h
 exact h.trans ((Polynomial.natDegree_pow_le_of_le _ (deg i)).trans_eq (Nat.mul_comm _ _))
private theorem mTP{A:Type*} [CommSemiring A]{a b:ℕ}
  (s z:A)(V:hOd a b→A):
  MvPolynomial.eval (fun j:Index=>j.elim s (fun _=>z)) (mT3 V) =
   ∑j:hOd a b,(s^j.1.val*z^j.2.val)*V j:=by
 classical
 rw[mT3,map_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
  Fintype.prod_option]
 simp only[Option.elim_none,Option.elim_some,mLj,Fintype.prod_unique,mLk]
 ac_rfl
private theorem mTN{F:Type*} [Field F](z:F)(S:(Polynomial F))(Q:Curve (Polynomial F)):
  MvPolynomial.eval (fun j:Index=>j.elim
    (algebraMap (Polynomial F) (FractionRing (Polynomial F)) S)
    (fun _=>algebraMap (Polynomial F) (FractionRing (Polynomial F)) (C z)))
   (MvPolynomial.map (algebraMap (Polynomial F) (FractionRing (Polynomial F))) Q) =
   algebraMap (Polynomial F) (FractionRing (Polynomial F)) (fCI z S Q):=by
 let incl:=algebraMap (Polynomial F) (FractionRing (Polynomial F))
 have ring:(MvPolynomial.eval (fun j:Index=>j.elim (incl S) (fun _=>incl (C z)))).comp
   (MvPolynomial.map incl)=incl.comp (fCI z S):=by
  apply MvPolynomial.ringHom_ext
  · intro r;simp[fCI]
  · intro i;cases i<;>simp[fCI]
 exact DFunLike.congr_fun ring Q
theorem mTY{F α:Type*} [Field F][Finite α]
  (z:α→F)(S:α→(Polynomial F))(f:Curve (Polynomial F))(fn:f≠0)(e v:ℕ)
  (box:f∈Box (Polynomial F) e v)(marks:∀i,fCI (z i) (S i) f=0):
  Fintype.card (mTI e v)≤Module.finrank (FractionRing (Polynomial F))
   (LinearMap.ker ((mTR z S (mTJ e) (mTT v)).map
    (algebraMap (Polynomial F) (FractionRing (Polynomial F)))).mulVecLin):=by
 classical
 let E:=FractionRing (Polynomial F)
 let j:=algebraMap (Polynomial F) E
 let g:=MvPolynomial.map j f
 let W:=mTR z S (mTJ e) (mTT v)
 have gn:g≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial F) E))).mpr fn
 have gbox:g∈Box E e v:=by
  change ∀m∈g.support,m∈l2w e v
  have supp:g.support=f.support:=
   MvPolynomial.support_map_of_injective f (IsFractionRing.injective (Polynomial F) E)
  rw[supp]
  exact box
 let mulVec:(mTI e v→E) →ₗ[E] (lMK e v→E):={
  toFun:=fun u m=>(g*mT3 u).coeff (exponent m)
  map_add':=fun u w=>by
   funext m
   have add:mT3 (u+w)=mT3 u+mT3 w:=by
    simp only[mT3,Pi.add_apply,map_add,Finset.sum_add_distrib]
   change (g*mT3 (u+w)).coeff (exponent m)=_
   rw[add,mul_add,MvPolynomial.coeff_add]
   rfl
  map_smul':=fun a u=>by
   funext m
   have smul:mT3 (a•u)=a•mT3 u:=by
    simp only[mT3,Pi.smul_apply,Finset.smul_sum,MvPolynomial.smul_monomial]
   change (g*mT3 (a•u)).coeff (exponent m)=_
   rw[smul,mul_smul_comm,MvPolynomial.coeff_smul]
   rfl }
 have recovered (u:mTI e v→E):mT3 (mulVec u)=g*mT3 u:=by
  apply mT5
  have h:=(bfC _ _ _).mp gbox
  have hs:=(bfC _ _ _).mp (mT4 u)
  apply(bfC _ _ _).mpr
  refine⟨(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_,(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_⟩
  · exact(Nat.add_le_add h.1 hs.1).trans (by unfold mTJ mTV;omega)
  · exact(Nat.add_le_add h.2 hs.2).trans (by unfold mTT mTW;omega)
 have kernel (u:mTI e v→E):mulVec u∈LinearMap.ker (W.map j).mulVecLin:=by
  rw[LinearMap.mem_ker]
  funext i
  have h:=mTP (j (S i)) (j (C (z i))) (mulVec u)
  have eq:(W.map j).mulVecLin (mulVec u) i =
    MvPolynomial.eval (fun v:Index=>v.elim (j (S i)) (fun _=>j (C (z i))))
     (mT3 (mulVec u)):=by
   rw[h]
   change (∑m:lMK e v,j (W i m)*mulVec u m)=_
   simp only[W,mTR,Matrix.of_apply,map_mul,map_pow,C_pow]
  rw[eq,recovered,map_mul]
  change MvPolynomial.eval _ (MvPolynomial.map j f)*_=0
  rw[mTN,marks i,map_zero,zero_mul]
 have kdP:Function.Injective (mulVec.codRestrict _ kernel):=by
  intro u w eq
  have eu:mulVec u=mulVec w:=congrArg Subtype.val eq
  have ew:=congrArg mT3 eu
  rw[recovered,recovered] at ew
  have V:=mul_left_cancel₀ gn ew
  funext j
  exact(mTL _ j).symm.trans ((congrArg (fun P:Curve E=>P.coeff (exponent j)) V).trans (mTL _ j))
 have dim:=LinearMap.finrank_le_finrank_of_injective kdP
 simpa only[Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,card_univ,
  nsmul_eq_mul,mul_one,Nat.cast_id,W,j,E] using dim
private theorem mTO{F α:Type*} [Field F]
  (z:α→F)(S:α→(Polynomial F)){a b d W:ℕ}
  (u:mJF.Coeffs F (fun j:hOd a b=>mKG d j) W)(i:α):
  fCI (z i) (S i) (mMB F a b d W u) =
   mJF.evaluation (mTR z S a b) (mKG d) W u i:=by
 change fCI (z i) (S i) (mT3 (fun j=>(u j:(Polynomial F))))=_
 unfold fCI
 rw[mTP]
 simp[mJF.evaluation,mTR,C_pow]
theorem escape{F α:Type*} [Field F][Finite α]
  (z:α→F)(S:α→(Polynomial F))(d:ℕ)(hd:0<d)(degree:∀i,(S i).natDegree≤d)
  (f:Curve (Polynomial F))(fn:f≠0){e v:ℕ}(he:2≤e)
  (ed:f.degreeOf ordinate=e)(vd:f.degreeOf parameter=v)
  (marks:∀i,fCI (z i) (S i) f=0)(abw:mTQ e d<height d f):
  ∃G:Curve (Polynomial F),G≠0∧ ¬ f∣G∧G∈Box (Polynomial F) (mTJ e) (mTT v) ∧
   height d G<width e d∧ ∀i,fCI (z i) (S i) G=0:=by
 classical
 let A:=mTR z S (mTJ e) (mTT v)
 let ker:=LinearMap.ker (mJF.evaluation A (mKG d) (width e d))
 let pack:=mMB F (mTJ e) (mTT v) d (width e d)
 let mult:=(LinearMap.mulLeft F f).comp (mMB F (mTV e) (mTW v) d (mTX e d))
 have ker_size:Module.finrank F (mJF.Coeffs F
   (fun j:mTI e v=>mKG d j) (mTX e d))<Module.finrank F ker:=
  mTZ he hd A (mTS z S d _ _ degree)
   (mTY z S f fn e v ((bfC _ _ _).mpr ⟨ed.le,vd.le⟩) marks)
 by_contra! h
 have all (u:ker):f∣pack u.val:=by
  by_cases zero:pack u.val=0
  · rw[zero];exact dvd_zero f
  by_contra! bad
  obtain⟨i,ayG⟩:=h (pack u.val) zero bad (mMC u.val)
   (mMD (by unfold width mTX;omega) u.val)
  apply ayG
  change fCI (z i) (S i) (mMB F (mTJ e) (mTT v) d (width e d) u.val)=0
  rw[mTO]
  exact congrFun (LinearMap.mem_ker.mp u.property) i
 have fits (u:ker):pack u.val∈LinearMap.range mult:=by
  by_cases zero:pack u.val=0
  · exact zero ▸ Submodule.zero_mem _
  obtain⟨Q,eq⟩:=all u
  have qn:Q≠0:=fun no=>zero (by rw[eq,no,mul_zero])
  have dQ:Q∈Box (Polynomial F) (mTV e) (mTW v):=by
   have fit:=(bfC _ _ _).mp (mMC u.val)
   change (pack u.val).degreeOf ordinate≤_∧(pack u.val).degreeOf parameter≤_ at fit
   rw[eq,MvPolynomial.degreeOf_mul_eq fn qn,MvPolynomial.degreeOf_mul_eq fn qn,ed,vd] at fit
   apply(bfC _ _ _).mpr
   unfold mTJ mTV mTT mTW at *
   omega
  have wQ:height d Q<mTX e d:=by
   have top:=mMD (by unfold width mTX;omega) u.val
   change height d (pack u.val)<width e d at top
   rw[eq,fQX d fn qn] at top
   unfold width at top
   omega
  obtain⟨w,hw⟩:=mNe Q dQ wQ
  refine⟨w,?_⟩
  change f*(mMB F (mTV e) (mTW v) d (mTX e d) w)=_
  rw[hw,eq]
 let emb:=(pack.comp ker.subtype).codRestrict _ fits
 have hn:Function.Injective emb:=by
  intro u v eq
  apply Subtype.ext
  exact mME _ _ _ _ (congrArg Subtype.val eq)
 have short:=LinearMap.finrank_le_finrank_of_injective hn
 exact(not_lt_of_ge (short.trans mult.finrank_range_le)) ker_size
end
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
noncomputable section
open Polynomial Finset
open a6C (L)
open fDl (fDq mEQ mEi)
open scoped Polynomial
private def raw{A:Type*} [CommSemiring A]:Curve A ≃+* Polynomial (Polynomial A):=
 (MvPolynomial.optionEquivLeft A PUnit).toRingEquiv.trans
  (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv A PUnit).toRingEquiv)
private theorem mNa{A:Type*} [CommSemiring A](Q:Curve A):
  (raw Q).natDegree=Q.degreeOf ordinate:=by
 change (((MvPolynomial.optionEquivLeft A PUnit Q).map
  (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).natDegree)=_
 trans (MvPolynomial.optionEquivLeft A PUnit Q).natDegree
 · exact natDegree_map_eq_of_injective
    (f:=(MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom)
    (MvPolynomial.uniqueAlgEquiv A PUnit).injective _
 · exact MvPolynomial.natDegree_optionEquivLeft A Q
private theorem mKy{A:Type*} [CommSemiring A](Q:Curve A)(i j:ℕ):
  ((raw Q).coeff i).coeff j =
   Q.coeff ((Finsupp.single (PUnit.unit:PUnit) j).optionElim i):=by
 change (((MvPolynomial.optionEquivLeft A PUnit Q).map
  (MvPolynomial.uniqueAlgEquiv A PUnit).toRingHom).coeff i).coeff j=_
 rw[coeff_map]
 change ((MvPolynomial.uniqueAlgEquiv A PUnit)
  ((MvPolynomial.optionEquivLeft A PUnit Q).coeff i)).coeff j=_
 rw[MvPolynomial.coeff_uniqueAlgEquiv,MvPolynomial.optionEquivLeft_coeff_coeff]
private theorem mM7{A:Type*} [CommSemiring A](Q:Curve A)(i:ℕ):
  ((raw Q).coeff i).natDegree≤Q.degreeOf parameter:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[mKy]
 by_contra nz
 have deg:=MvPolynomial.le_degreeOf_of_mem_support parameter (MvPolynomial.mem_support_iff.mpr nz)
 simp[parameter] at deg
 exact(not_lt_of_ge (show j≤Q.degreeOf parameter from deg)) hj
private theorem mLc{F:Type*} [Field F](z:F)(S:(Polynomial F))(Q:Curve (Polynomial F)):
  fCI z S Q=((raw Q).map (evalRingHom (C z))).eval S:=by
 rw[fCI,MvPolynomial.optionEquivLeft_elim_eval]
 change ((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map (MvPolynomial.eval (fun _=>C z))).eval S =
  ((((MvPolynomial.optionEquivLeft (Polynomial F) PUnit Q).map
   (MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit).toRingHom).map (evalRingHom (C z)))).eval S
 rw[Polynomial.map_map]
 congr 2
 apply RingHom.ext
 intro a
 change MvPolynomial.eval (fun _:PUnit=>C z) a =
  (((MvPolynomial.uniqueAlgEquiv (Polynomial F) PUnit) a:Polynomial (Polynomial F))).eval (C z)
 exact(MvPolynomial.eval₂_const_uniqueAlgEquiv (φ:=RingHom.id (Polynomial F)) (f:=a) (a:=C z)).symm
private theorem mT0{R:Type*} [CommRing R][IsDomain R][IsGCDMonoid R]
  (P Q:(Polynomial R))(ir:Irreducible P)(positive:0<P.natDegree)(cut:¬ P∣Q):
  P.resultant Q≠0:=by
 let φ:=algebraMap R (FractionRing R)
 have ph:=ir.isPrimitive (ne_of_gt positive)
 have irr:Irreducible (P.map φ):=ph.irreducible_iff_irreducible_map_fraction_map.mp ir
 have cop:IsCoprime (P.map φ) (Q.map φ):=
  irr.coprime_iff_not_dvd.mpr (fun dvd=>cut (ph.dvd_of_fraction_map_dvd_fraction_map dvd))
 have rn:=Polynomial.resultant_ne_zero _ _ cop
 intro zero
 apply rn
 have injective:=IsFractionRing.injective R (FractionRing R)
 rw[natDegree_map_eq_of_injective injective,natDegree_map_eq_of_injective injective,
  Polynomial.resultant_map_map,zero,map_zero]
theorem mTU{F:Type} [Field F]{ι:Type*}(T:Finset ι)
  (z:ι→F)(S:ι→ Polynomial F)(inj:Set.InjOn z (T:Set ι))
  (f g:Curve (Polynomial F))(ir:Irreducible f)(cut:¬ f∣g){e v:ℕ}(he:0<e)
  (fy:f.degreeOf ordinate=e)(fz:f.degreeOf parameter=v)
  (gy:g.degreeOf ordinate≤7*e)(gz:g.degreeOf parameter≤36*v)
  (fmarks:∀i∈T,fCI (z i) (S i) f=0)
  (gmarks:∀i∈T,fCI (z i) (S i) g=0):
  T.card≤43*e*v:=by
 classical
 let P:=raw f
 let Q:=raw g
 have pd:P.natDegree=e:=(mNa f).trans fy
 have qd:Q.natDegree≤7*e:=(mNa g).trans_le gy
 have irr:Irreducible P:=(MulEquiv.irreducible_iff (raw (A:=(Polynomial F)))).mpr ir
 have notdvd:¬ P∣Q:=by
  rintro ⟨a,h⟩
  apply cut
  refine⟨(raw (A:=(Polynomial F))).symm a,(raw (A:=(Polynomial F))).injective ?_⟩
  rw[map_mul,RingEquiv.apply_symm_apply]
  exact h
 let R:=P.resultant Q
 have rn:R≠0:=mT0 P Q irr (by rw[pd];exact he) notdvd
 have rdeg:R.natDegree≤43*e*v:=by
  have hp i:=(mM7 f i).trans_eq fz
  have hq i:=(mM7 g i).trans gz
  have bound:=natDegree_resultant_le_of_coeff_natDegree_le P Q P.natDegree Q.natDegree v (36*v) hp hq
  calc
   R.natDegree≤Q.natDegree*v+P.natDegree*(36*v):=bound
   _≤(7*e)*v+e*(36*v):=Nat.add_le_add (Nat.mul_le_mul_right _ qd) (Nat.mul_le_mul_right _ pd.le)
   _=_:=by ring
 have sn:Bivariate.swap R≠0:=(map_ne_zero_iff _ Bivariate.swap.injective).mpr rn
 let coeff:=(Bivariate.swap R).leadingCoeff
 have cn:coeff≠0:=leadingCoeff_ne_zero.mpr sn
 have cdeg:coeff.natDegree≤R.natDegree:=by
  have h:=fDl.mEh (Bivariate.swap R) (Bivariate.swap R).natDegree
  simpa only[fDl.height,Bivariate.swap_swap_apply,coeff_natDegree] using h
 have roots:T.image z⊆coeff.roots.toFinset:=by
  intro u hu
  obtain⟨i,hi,rfl⟩:=mem_image.mp hu
  apply Multiset.mem_toFinset.mpr
  apply(mem_roots cn).mpr
  have mJ1:=Polynomial.map_resultant_eq_zero_of_common_root
   (evalRingHom (C (z i))) P Q (m:=P.natDegree) (n:=Q.natDegree) le_rfl le_rfl
   (Or.inl (by omega)) (S i) ((mLc (z i) (S i) f).symm.trans (fmarks i hi))
   ((mLc (z i) (S i) g).symm.trans (gmarks i hi))
  change R.eval (C (z i))=0 at mJ1
  have mT1:(Bivariate.swap R).map (evalRingHom (z i))=0:=by
   have e:=fDs (Bivariate.swap R) (z i)
   rw[Bivariate.swap_swap_apply,mJ1] at e
   exact e.symm
  have killed:=congrArg (fun A:(Polynomial F)=>A.coeff (Bivariate.swap R).natDegree) mT1
  simpa only[Polynomial.IsRoot,coeff_map,coeff_natDegree,coeff_zero,coe_evalRingHom] using killed
 rw[←card_image_of_injOn inj]
 exact(card_le_card roots).trans ((Multiset.toFinset_card_le ..).trans
  ((Polynomial.card_roots' coeff).trans (cdeg.trans rdeg)))
end
end
end fAU.mTH

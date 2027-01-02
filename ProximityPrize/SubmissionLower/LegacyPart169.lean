-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart164
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.mvx
set_option autoImplicit false
open Polynomial MvPolynomial Finset
open K1 (K)
open a6C (L a7X)
open lEO (kbC lEJ)
open lYW (lYV)
open lYX (Exponent lYT dLq l0O lZI)
open lYY (Grade l0X l0Y l1L squarefree mj5 line l0p l1z)
open mtD (Family mtF mtW mtP mtH mtS mtX mtZ mtY mtJ mtR mtU)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z mji mjj)
open scoped BigOperators Pointwise
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable local instance:CommRing bdH:=inferInstance
noncomputable section
private lemma mv0(m:Fin 4 →₀ ℕ)(i:Fin 4):
  Finsupp.mapDomain Fin.castSucc m i.castSucc=m i:=by
 rw[Finsupp.mapDomain_apply,Finsupp.sum]
 by_cases hi:i∈m.support
 · rw[Finset.sum_eq_single i]
   · simp
   · intro j _ hji
     exact Finsupp.single_eq_of_ne (fun h=>hji (Fin.castSucc_injective 4 h).symm)
   · intro hnot;exact(hnot hi).elim
 · have h0:m i=0:=Finsupp.notMem_support_iff.mp hi
   rw[h0]
   refine Finset.sum_eq_zero fun j hj=> ?_
   have hji:j≠i:=fun h=>hi (h ▸ hj)
   exact Finsupp.single_eq_of_ne (fun h=>hji (Fin.castSucc_injective 4 h).symm)
def mvJ:(Fin 4 →₀ ℕ) ↪ Exponent where
 toFun m:=Finsupp.mapDomain Fin.castSucc m
 inj':=by
  intro a b h
  ext i
  have hi:=congrArg (fun f:Exponent=>f i.castSucc) h
  simpa only[mv0] using hi
lemma mvL(m:Fin 4 →₀ ℕ)(i:Fin 4):
  mvJ m i.castSucc=m i:=
 mv0 m i
lemma mvM(m:Fin 4 →₀ ℕ):mvJ m 4=0:=by
 change Finsupp.mapDomain Fin.castSucc m (Fin.last 4)=0
 exact Finsupp.mapDomain_of_notMem_range m (Fin.last 4) (by
  rintro ⟨i,hi⟩
  have:=congrArg Fin.val hi
  simp only[Fin.val_castSucc,Fin.val_last] at this
  omega)
lemma mvO:mvJ 0=0:=Finsupp.mapDomain_zero (f:=Fin.castSucc)
lemma mvK(m n:Fin 4 →₀ ℕ):mvJ (m+n)=mvJ m+mvJ n:=
 Finsupp.mapDomain_add
lemma mvN(i:Fin 4)(k:ℕ):
  mvJ (Finsupp.single i k)=Finsupp.single i.castSucc k:=
 Finsupp.mapDomain_single
def toGeo5:bdH →+* lYV:=
 (MvPolynomial.rename Fin.castSucc).toRingHom.comp
  (MvPolynomial.map (algebraMap dVZ lEJ))
def mv7:lYV →ₐ[lEJ] MvPolynomial (Fin 4) lEJ:=
 MvPolynomial.aeval (Fin.lastCases 0 MvPolynomial.X)
def mvP(I:Ideal bdH):Ideal lYV:=
 I.map toGeo5⊔Ideal.span {MvPolynomial.X (4:Fin 5)}
lemma mwc(f:bdH):
  mv7 (toGeo5 f)=MvPolynomial.map (algebraMap dVZ lEJ) f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[mv7,toGeo5]
 | add p q hp hq=>simp[map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,map_mul,hp]
  congr 1
  simp[toGeo5,mv7,Fin.lastCases_castSucc]
lemma mv8:mv7 (MvPolynomial.X (4:Fin 5))=0:=by
 change mv7 (MvPolynomial.X (Fin.last 4))=0
 rw[mv7,MvPolynomial.aeval_X,Fin.lastCases_last]
lemma mwb(g:MvPolynomial (Fin 4) lEJ):
  mv7 (MvPolynomial.rename Fin.castSucc g)=g:=by
 induction g using MvPolynomial.induction_on with
 | C c=>simp[mv7]
 | add p q hp hq=>simp[map_add,hp,hq]
 | mul_X p i hp=>
  rw[map_mul,map_mul,hp]
  congr 1
  simp[mv7,Fin.lastCases_castSucc]
private lemma mv9(m4:Fin 4 →₀ ℕ)(c:lEJ):
  mv7 (MvPolynomial.monomial (mvJ m4) c)=MvPolynomial.monomial m4 c:=by
 have hren:MvPolynomial.monomial (mvJ m4) c =
   MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial m4 c):=by
  rw[MvPolynomial.rename_monomial];rfl
 rw[hren,mwb]
private lemma mwa{m:Exponent}(hm4:m 4≠0)(c:lEJ):
  mv7 (MvPolynomial.monomial m c)=0:=by
 have hsplit:m=(m-Finsupp.single (4:Fin 5) 1)+Finsupp.single (4:Fin 5) 1:=by
  ext i
  by_cases hi:i=4
  · subst hi;simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  · simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
     ite_eq_right (Ne.symm hi),Nat.sub_zero,add_zero]
 have hmul:MvPolynomial.monomial m c =
   MvPolynomial.monomial (m-Finsupp.single (4:Fin 5) 1) c*MvPolynomial.X 4:=by
  have hX4:(MvPolynomial.X (4:Fin 5):lYV)=MvPolynomial.monomial (Finsupp.single 4 1) 1:=rfl
  rw[hX4,MvPolynomial.monomial_mul_monomial,mul_one, ←hsplit]
 rw[hmul,map_mul,mv8,mul_zero]
lemma mvW:RingHom.ker mv7.toRingHom=Ideal.span {MvPolynomial.X (4:Fin 5)}:=by
 apply le_antisymm
 · intro g hg
   rw[RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe] at hg
   have hsum:g= ∑m∈g.support,MvPolynomial.monomial m (g.coeff m):=
    g.support_sum_monomial_coeff.symm
   have hzero4:∀m∈g.support,m 4=0→False:=by
    intro m hm hm4
    let m4:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3]
    have hm_eq:mvJ m4=m:=by
     ext i;fin_cases i
     · exact mvL m4 0
     · exact mvL m4 1
     · exact mvL m4 2
     · exact mvL m4 3
     · change mvJ m4 4=m 4;rw[mvM];exact hm4.symm
    have hc:(mv7 g).coeff m4=g.coeff m:=by
     conv_lhs=>rw[hsum]
     rw[map_sum,MvPolynomial.coeff_sum]
     rw[Finset.sum_eq_single m]
     · rw[←hm_eq,mv9,MvPolynomial.coeff_monomial,ite_eq_left rfl,hm_eq]
     · intro k _ hkm
       by_cases hk4:k 4=0
       · let k4:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![k 0,k 1,k 2,k 3]
         have hk_eq:mvJ k4=k:=by
          ext i;fin_cases i
          · exact mvL k4 0
          · exact mvL k4 1
          · exact mvL k4 2
          · exact mvL k4 3
          · change mvJ k4 4=k 4;rw[mvM];exact hk4.symm
         have hne4:k4≠m4:=fun heq=>hkm (by rw[←hk_eq, ←hm_eq,heq])
         rw[←hk_eq,mv9,MvPolynomial.coeff_monomial,ite_eq_right hne4]
       · rw[mwa hk4];simp
     · intro hnot;exact(hnot hm).elim
    rw[hg] at hc
    simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hc
    exact(MvPolynomial.mem_support_iff.mp hm) hc.symm
   rw[hsum]
   apply Ideal.sum_mem
   intro m hm
   have hm4:0< m 4:=Nat.pos_of_ne_zero (hzero4 m hm)
   have hsplit_m:m=(m-Finsupp.single (4:Fin 5) 1)+Finsupp.single (4:Fin 5) 1:=by
    ext i;by_cases hi:i=4
    · subst hi;simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
    · simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
       ite_eq_right (Ne.symm hi),Nat.sub_zero,add_zero]
   have hmul_m:MvPolynomial.monomial m (g.coeff m) =
     MvPolynomial.monomial (m-Finsupp.single (4:Fin 5) 1) (g.coeff m)*MvPolynomial.X 4:=by
    have hX4:(MvPolynomial.X (4:Fin 5):lYV)=MvPolynomial.monomial (Finsupp.single 4 1) 1:=rfl
    rw[hX4,MvPolynomial.monomial_mul_monomial,mul_one, ←hsplit_m]
   rw[hmul_m]
   exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
 · rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
   exact mv8
theorem mv1(I:Ideal bdH)(g:lYV):
  g∈mvP I↔mv7 g∈I.map (MvPolynomial.map (algebraMap dVZ lEJ)):=by
 let ι:=algebraMap dVZ lEJ
 constructor
 · intro hg
   refine Submodule.mem_sup.mp hg |>.elim fun a ha=> ?_
   rcases ha with ⟨ha,b,hb,rfl⟩
   rw[map_add,show mv7 b=0 from (RingHom.mem_ker.mp (mvW ▸ hb)),add_zero]
   have hle:(I.map toGeo5).map mv7.toRingHom≤I.map (MvPolynomial.map ι):=by
    rw[Ideal.map_map]
    have hcomp:mv7.toRingHom.comp toGeo5=MvPolynomial.map ι:=by
     apply MvPolynomial.ringHom_ext
     · intro c;exact mwc (MvPolynomial.C c)
     · intro i;exact mwc (MvPolynomial.X i)
    rw[hcomp]
   exact hle (Ideal.mem_map_of_mem mv7.toRingHom ha)
 · intro hproj
   have hker:g-MvPolynomial.rename Fin.castSucc (mv7 g) ∈
     Ideal.span {MvPolynomial.X (4:Fin 5)}:=by
    rw[←mvW,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
     map_sub,mwb,sub_self]
   have hren:MvPolynomial.rename Fin.castSucc (mv7 g)∈I.map toGeo5:=by
    have hle:(I.map (MvPolynomial.map ι)).map (MvPolynomial.rename Fin.castSucc).toRingHom ≤
      I.map toGeo5:=by
     rw[Ideal.map_map];rfl
    exact hle (Ideal.mem_map_of_mem _ hproj)
   have hsum:g=MvPolynomial.rename Fin.castSucc (mv7 g) +
     (g-MvPolynomial.rename Fin.castSucc (mv7 g)):=by ring
   rw[hsum]
   exact Ideal.add_mem _ (Ideal.mem_sup_left hren) (Ideal.mem_sup_right hker)
private noncomputable def mvC{ιB:Type*}(b:Module.Basis ιB dVZ lEJ)
  (α:ιB):MvPolynomial (Fin 4) lEJ →ₗ[dVZ] bdH where
 toFun p:= ∑m∈p.support,MvPolynomial.monomial m (b.repr (p.coeff m) α)
 map_add' p q:=by
  classical
  ext m
  have hc:∀r:MvPolynomial (Fin 4) lEJ,
    (∑k∈r.support,MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
     b.repr (r.coeff m) α:=by
   intro r
   rw[MvPolynomial.coeff_sum]
   simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
   split_ifs with hm
   · rfl
   · rw[MvPolynomial.notMem_support_iff.mp hm,map_zero,Finsupp.zero_apply]
  have hadd_pq:(p+q).coeff m=p.coeff m+q.coeff m:=by
   rw[AddMonoidAlgebra.coeff_add];rfl
  change (∑k∈(p+q).support,MvPolynomial.monomial k (b.repr ((p+q).coeff k) α)).coeff m =
   ((∑k∈p.support,MvPolynomial.monomial k (b.repr (p.coeff k) α)) +
    ∑k∈q.support,MvPolynomial.monomial k (b.repr (q.coeff k) α)).coeff m
  rw[hc (p+q),hadd_pq,map_add,Finsupp.add_apply, ←hc p, ←hc q, ←Finsupp.add_apply,
   ←AddMonoidAlgebra.coeff_add]
 map_smul' c p:=by
  classical
  ext m
  have hc:∀r:MvPolynomial (Fin 4) lEJ,
    (∑k∈r.support,MvPolynomial.monomial k (b.repr (r.coeff k) α)).coeff m =
     b.repr (r.coeff m) α:=by
   intro r
   rw[MvPolynomial.coeff_sum]
   simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
   split_ifs with hm
   · rfl
   · rw[MvPolynomial.notMem_support_iff.mp hm,map_zero,Finsupp.zero_apply]
  change (∑k∈(c•p).support,MvPolynomial.monomial k (b.repr ((c•p).coeff k) α)).coeff m =
   (c • ∑k∈p.support,MvPolynomial.monomial k (b.repr (p.coeff k) α)).coeff m
  rw[hc (c•p),MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,hc p,map_smul,
   Finsupp.smul_apply]
private lemma mvD{ιB:Type*}(b:Module.Basis ιB dVZ lEJ)
  (α:ιB)(p:MvPolynomial (Fin 4) lEJ)(m:Fin 4 →₀ ℕ):
  (mvC b α p).coeff m=b.repr (p.coeff m) α:=by
 classical
 simp only[mvC,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.coeff_sum,
  MvPolynomial.coeff_monomial,Finset.sum_ite_eq']
 split_ifs with hm
 · rfl
 · rw[MvPolynomial.notMem_support_iff.mp hm,map_zero,Finsupp.zero_apply]
private lemma mvE{ιB:Type*}(b:Module.Basis ιB dVZ lEJ)
  (α:ιB)(p:MvPolynomial (Fin 4) lEJ)(a:bdH):
  mvC b α (p*MvPolynomial.map (algebraMap dVZ lEJ) a) =
   mvC b α p*a:=by
 classical
 ext m
 rw[mvD,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,map_sum,
  Finsupp.finsetSum_apply]
 refine Finset.sum_congr rfl fun xy _=> ?_
 rw[MvPolynomial.coeff_map,mul_comm (p.coeff xy.1), ←Algebra.smul_def,map_smul,
  Finsupp.smul_apply,smul_eq_mul,mul_comm,mvD]
private lemma mvF{ιB:Type*}(b:Module.Basis ιB dVZ lEJ)
  (p:MvPolynomial (Fin 4) lEJ):
  ∃S:Finset ιB,
   p= ∑α∈S,MvPolynomial.C (b α) *
    MvPolynomial.map (algebraMap dVZ lEJ) (mvC b α p):=by
 classical
 let S:Finset ιB:=p.support.biUnion fun m=>(b.repr (p.coeff m)).support
 refine⟨S, ?_⟩
 ext m
 rw[MvPolynomial.coeff_sum]
 have hsum: ∑α∈S,(MvPolynomial.C (b α) *
   MvPolynomial.map (algebraMap dVZ lEJ) (mvC b α p)).coeff m =
   ∑α∈S,(b.repr (p.coeff m) α)•b α:=by
  refine Finset.sum_congr rfl fun α _=> ?_
  rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,mvD,
   Algebra.smul_def,mul_comm]
 rw[hsum]
 by_cases hm:m∈p.support
 · have hsub:(b.repr (p.coeff m)).support⊆S:=
    Finset.subset_biUnion_of_mem (fun m=>(b.repr (p.coeff m)).support) hm
   rw[←Finset.sum_subset hsub (fun α _ hα=>by
    rw[Finsupp.notMem_support_iff.mp hα,zero_smul])]
   have hrep:=b.linearCombination_repr (p.coeff m)
   rw[Finsupp.linearCombination_apply,Finsupp.sum] at hrep
   exact hrep.symm
 · have h0:p.coeff m=0:=MvPolynomial.notMem_support_iff.mp hm
   rw[h0,map_zero]
   simp
theorem mv2{ιB:Type*}(b:Module.Basis ιB dVZ lEJ)
  (I:Ideal bdH)(p:MvPolynomial (Fin 4) lEJ):
  p∈I.map (MvPolynomial.map (algebraMap dVZ lEJ))↔
   ∀α,mvC b α p∈I:=by
 let ι:=algebraMap dVZ lEJ
 let Jb:Ideal (MvPolynomial (Fin 4) lEJ):=
  { carrier:={q | ∀α,mvC b α q∈I}
    add_mem':=fun {x y} hx hy α=>by rw[map_add];exact I.add_mem (hx α) (hy α)
    zero_mem':=fun α=>by simp[map_zero]
    smul_mem':=fun g {x} hx α=>by
     obtain⟨S,hS⟩:=mvF b x
     have hmul:g*x= ∑β∈S,(g*MvPolynomial.C (b β)) *
       MvPolynomial.map ι (mvC b β x):=by
      conv_lhs=>rw[hS]
      rw[Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _=>by ring
     change mvC b α (g*x)∈I
     rw[hmul,map_sum]
     refine I.sum_mem fun β _=> ?_
     rw[mvE]
     exact I.mul_mem_left _ (hx β) }
 constructor
 · intro hp
   have hle:I.map (MvPolynomial.map ι)≤Jb:=by
    rw[Ideal.map_le_iff_le_comap]
    intro f hf α
    have h1:=mvE b α 1 f
    rw[one_mul] at h1
    change mvC b α (MvPolynomial.map ι f)∈I
    rw[h1]
    exact I.mul_mem_left _ hf
   exact hle hp
 · intro hα
   obtain⟨S,hS⟩:=mvF b p
   rw[hS]
   refine Ideal.sum_mem _ fun α _=> ?_
   exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα α))
theorem mvR{J Q:Ideal bdH}{a:bdH}(ha:∀x:bdH,x*a∈J↔x∈Q):
  ∀x:lYV,x*toGeo5 a∈mvP J↔x∈mvP Q:=by
 let b:=Module.Basis.ofVectorSpace dVZ lEJ
 intro x
 rw[mv1,mv1,map_mul,mwc,mv2 b,
  mv2 b]
 refine forall_congr' fun α=> ?_
 rw[mvE,ha]
theorem mvS{P:Ideal bdH}{D:bdH}
  (hreg:IsLeftRegular (Ideal.Quotient.mk P D)):
  IsLeftRegular (Ideal.Quotient.mk (mvP P) (toGeo5 D)):=by
 have ha:∀x:bdH,x*D∈P↔x∈P:=by
  intro x
  constructor
  · intro h
    have h0:Ideal.Quotient.mk P D*Ideal.Quotient.mk P x=0:=by
     rw[←map_mul,mul_comm,Ideal.Quotient.eq_zero_iff_mem]
     exact h
    have hmul:Ideal.Quotient.mk P D*Ideal.Quotient.mk P x =
      Ideal.Quotient.mk P D*0:=by rw[h0,mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg hmul)
  · intro hx;exact P.mul_mem_right D hx
 intro y1 y2 hy
 obtain⟨x1,rfl⟩:=Ideal.Quotient.mk_surjective y1
 obtain⟨x2,rfl⟩:=Ideal.Quotient.mk_surjective y2
 have hsub:(x1-x2)*toGeo5 D∈mvP P:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_sub,mul_comm]
  change Ideal.Quotient.mk (mvP P) (toGeo5 D) *
    (Ideal.Quotient.mk (mvP P) x1-Ideal.Quotient.mk (mvP P) x2)=0
  rw[mul_sub,sub_eq_zero]
  exact hy
 have hmem:=(mvR ha (x1-x2)).mp hsub
 exact sub_eq_zero.mp (by rw[←map_sub];exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
theorem mvT(P:Ideal bdH)(D:bdH):
  mvP (P⊔Ideal.span {D})=dLq (mvP P) (toGeo5 D):=by
 unfold mvP dLq
 rw[Ideal.map_sup,Ideal.map_span,Set.image_singleton]
 ac_rfl
theorem mvQ:mvP (⊥ : Ideal bdH)=Ideal.span {MvPolynomial.X (4:Fin 5)}:=by
 simp[mvP]
private lemma mvU(I:Ideal bdH)
  (T:Set (Fin 4 →₀ ℕ))[Finite T]:
  Module.finrank lEJ
   ((MvPolynomial.restrictSupport lEJ T).map
    (Ideal.Quotient.mkₐ lEJ (I.map (MvPolynomial.map (algebraMap dVZ lEJ)))).toLinearMap) =
  Module.finrank dVZ
   ((MvPolynomial.restrictSupport dVZ T).map
    (Ideal.Quotient.mkₐ dVZ I).toLinearMap):=by
 classical
 let ι:=algebraMap dVZ lEJ
 let b:=Module.Basis.ofVectorSpace dVZ lEJ
 let V:=MvPolynomial.restrictSupport dVZ T
 let Vg:=MvPolynomial.restrictSupport lEJ T
 let W:Submodule dVZ V:=
  Submodule.comap V.subtype (I.restrictScalars dVZ)
 obtain⟨C,hC⟩:= @Submodule.exists_isCompl dVZ V _ _ _ W
 let qK:V →ₗ[dVZ] (bdH ⧸ I):=
  (Ideal.Quotient.mkₐ dVZ I).toLinearMap.comp V.subtype
 have hkerK:LinearMap.ker qK=W:=by
  ext x
  simp[qK,W,Ideal.Quotient.eq_zero_iff_mem]
 have hinjC:Function.Injective (qK.domRestrict C):=by
  intro x y hxy
  have hsub:x.1-y.1∈LinearMap.ker qK:=by
   rw[LinearMap.mem_ker,map_sub,sub_eq_zero];exact hxy
  rw[hkerK] at hsub
  have hbot:x.1-y.1∈W⊓C:=⟨hsub,C.sub_mem x.2 y.2⟩
  rw[hC.inf_eq_bot] at hbot
  exact Subtype.ext (sub_eq_zero.mp hbot)
 have hfinV:Module.Finite dVZ V:=by
  let bV:=MvPolynomial.basisRestrictSupport dVZ T
  exact Module.Finite.of_basis bV
 have:Module.Finite dVZ C:=Module.Finite.of_injective C.subtype Subtype.val_injective
 let eC:=Module.Basis.ofVectorSpace dVZ C
 have hdimK:Module.finrank dVZ (V.map (Ideal.Quotient.mkₐ dVZ I).toLinearMap) =
   Module.finrank dVZ C:=by
  have hrange:LinearMap.range (qK.domRestrict C) =
    V.map (Ideal.Quotient.mkₐ dVZ I).toLinearMap:=by
   ext y
   constructor
   · rintro ⟨⟨c,hc⟩,rfl⟩
     exact⟨c.1,c.2,rfl⟩
   · rintro ⟨x,hx,rfl⟩
     have hx':(⟨x,hx⟩:V)∈W⊔C:=by rw[hC.sup_eq_top];trivial
     obtain⟨w,hw,c,hc,hwc⟩:=Submodule.mem_sup.mp hx'
     refine⟨⟨c,hc⟩, ?_⟩
     change qK c=qK ⟨x,hx⟩
     rw[←hwc,map_add,show qK w=0 from LinearMap.mem_ker.mp (hkerK ▸ hw),zero_add]
  rw[←hrange]
  exact(LinearEquiv.ofInjective (qK.domRestrict C) hinjC).finrank_eq.symm
 let Ig:=I.map (MvPolynomial.map ι)
 let Qtarget:=Vg.map (Ideal.Quotient.mkₐ lEJ Ig).toLinearMap
 let img (j:Module.Basis.ofVectorSpaceIndex dVZ C):Qtarget:=
  ⟨Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC j).1.1),
   ⟨MvPolynomial.map ι (eC j).1.1,by
    rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    exact((MvPolynomial.mem_restrictSupport_iff dVZ).mp (eC j).1.2)
     (MvPolynomial.support_map_subset ι _ hm),rfl⟩⟩
 have hli:LinearIndependent lEJ img:=by
  rw[linearIndependent_iff']
  intro s g hsum j hj
  have hmem:(∑i∈s,MvPolynomial.C (g i)*MvPolynomial.map ι (eC i).1.1)∈Ig:=by
   have h0:Ideal.Quotient.mk Ig (∑i∈s,MvPolynomial.C (g i)*MvPolynomial.map ι (eC i).1.1)=0:=by
    have hval:=congrArg Subtype.val hsum
    rw[Submodule.coe_sum] at hval
    simp only[SetLike.val_smul,img,Algebra.smul_def,ZeroMemClass.coe_zero] at hval
    rw[map_sum]
    convert hval using 1
    refine Finset.sum_congr rfl fun i _=> ?_
    rw[map_mul];rfl
   exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw[mv2 b] at hmem
  have hcoord:∀α,(∑i∈s,b.repr (g i) α•(eC i).1.1)∈I:=by
   intro α
   have hα:=hmem α
   rw[map_sum] at hα
   have heq:(∑i∈s,mvC b α (MvPolynomial.C (g i)*MvPolynomial.map ι (eC i).1.1)) =
     ∑i∈s,b.repr (g i) α•(eC i).1.1:=by
    refine Finset.sum_congr rfl fun i _=> ?_
    rw[mvE]
    have hC:mvC b α (MvPolynomial.C (g i))=MvPolynomial.C (b.repr (g i) α):=by
     ext m;rw[mvD,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
     split_ifs<;>simp
    rw[hC,MvPolynomial.smul_eq_C_mul]
   rwa[heq] at hα
  have hzero_α:∀α,b.repr (g j) α=0:=by
   intro α
   have hW:(⟨∑i∈s,b.repr (g i) α•(eC i).1.1,
     V.sum_mem fun i _=>V.smul_mem _ (eC i).1.2⟩:V)∈W:=hcoord α
   have hCmem:(⟨∑i∈s,b.repr (g i) α•(eC i).1.1,
     V.sum_mem fun i _=>V.smul_mem _ (eC i).1.2⟩:V)∈C:=by
    have:(∑i∈s,b.repr (g i) α•(eC i).1:V)∈C:=
     C.sum_mem fun i _=>C.smul_mem _ (eC i).2
    convert this using 1
    apply Subtype.ext;simp
   have hbot:(⟨∑i∈s,b.repr (g i) α•(eC i).1.1,
     V.sum_mem fun i _=>V.smul_mem _ (eC i).1.2⟩:V)∈W⊓C:=⟨hW,hCmem⟩
   rw[hC.inf_eq_bot] at hbot
   have hsumC: ∑i∈s,b.repr (g i) α•eC i=0:=by
    apply Subtype.ext;apply Subtype.ext
    simpa using congrArg Subtype.val hbot
   exact(linearIndependent_iff'.mp eC.linearIndependent s (fun i=>b.repr (g i) α) hsumC) j hj
  have hrep:=b.linearCombination_repr (g j)
  rw[Finsupp.linearCombination_apply,Finsupp.sum] at hrep
  rw[←hrep]
  exact Finset.sum_eq_zero fun α _=>by rw[hzero_α α,zero_smul]
 have hsp: ⊤ ≤ Submodule.span lEJ (Set.range img):=by
  rintro ⟨y,⟨p,hp,rfl⟩⟩ _
  obtain⟨S,hS⟩:=mvF b p
  have hcoord_mem:∀α∈S,mvC b α p∈V:=by
   intro α _
   rw[MvPolynomial.mem_restrictSupport_iff]
   intro m hm
   rw[Finset.mem_coe,MvPolynomial.mem_support_iff,mvD] at hm
   have hpm:p.coeff m≠0:=fun h0=>hm (by rw[h0,map_zero,Finsupp.zero_apply])
   exact((MvPolynomial.mem_restrictSupport_iff lEJ).mp (SetLike.mem_coe.mp hp))
    (MvPolynomial.mem_support_iff.mpr hpm)
  have hdecomp:∀α (hα:α∈S),
    ∃(w:bdH) (f:Module.Basis.ofVectorSpaceIndex dVZ C →₀ dVZ),
     w∈I∧mvC b α p=w + ∑i∈f.support,f i•(eC i).1.1:=by
   intro α hα
   have hv:(⟨mvC b α p,hcoord_mem α hα⟩:V)∈W⊔C:=by
    rw[hC.sup_eq_top];trivial
   obtain⟨w,hw,c,hc,hwc⟩:=Submodule.mem_sup.mp hv
   refine⟨w.1,eC.repr ⟨c,hc⟩,hw, ?_⟩
   have hc_eq:c=(∑i∈(eC.repr ⟨c,hc⟩).support,(eC.repr ⟨c,hc⟩ i)•eC i).1:=by
    have hrep:=eC.linearCombination_repr ⟨c,hc⟩
    rw[Finsupp.linearCombination_apply,Finsupp.sum] at hrep
    exact congrArg Subtype.val hrep.symm
   have hval:mvC b α p=w.1+c.1:=(congrArg Subtype.val hwc).symm
   rw[hval]
   conv_lhs=>rw[hc_eq]
   simp only[Submodule.coe_sum,SetLike.val_smul]
  choose w_of f_of hw_of hdecomp_eq using hdecomp
  have hmk_eq:(⟨(Ideal.Quotient.mkₐ lEJ Ig).toLinearMap p,⟨p,hp,rfl⟩⟩:Qtarget) =
    ∑α∈S.attach, ∑i∈(f_of α.1 α.2).support,
     (b α.1*ι (f_of α.1 α.2 i))•img i:=by
   apply Subtype.ext
   rw[Submodule.coe_sum]
   simp only[Submodule.coe_sum,SetLike.val_smul]
   change Ideal.Quotient.mk Ig p =
    ∑α∈S.attach, ∑i∈(f_of α.1 α.2).support,
     (b α.1*ι (f_of α.1 α.2 i))•Ideal.Quotient.mk Ig (MvPolynomial.map ι (eC i).1.1)
   conv_lhs=>rw[hS]
   rw[map_sum, ←Finset.sum_attach S]
   refine Finset.sum_congr rfl fun α _=> ?_
   rw[hdecomp_eq α.1 α.2,map_add,mul_add,map_add,
    show Ideal.Quotient.mk Ig (MvPolynomial.C (b α.1)*MvPolynomial.map ι (w_of α.1 α.2))=0 from
     Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hw_of α.1 α.2))),
    zero_add,map_sum,Finset.mul_sum,map_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[MvPolynomial.smul_eq_C_mul,map_mul,map_mul,MvPolynomial.map_C,map_mul,
    ←mul_assoc, ←map_mul (Ideal.Quotient.mk Ig), ←map_mul MvPolynomial.C]
   exact(Algebra.smul_def (R:=lEJ) (A:=MvPolynomial (Fin 4) lEJ ⧸ Ig)
    (b α.1*ι (f_of α.1 α.2 i)) _).symm
  rw[hmk_eq]
  refine Submodule.sum_mem _ fun α _=>Submodule.sum_mem _ fun i _=> ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 let bTarget:=Module.Basis.mk hli hsp
 rw[hdimK,Module.finrank_eq_card_basis bTarget,Module.finrank_eq_card_basis eC]
private lemma mwe{F R S:Type*} [Field F][CommRing R][CommRing S]
  [Algebra F R][Algebra F S](V:Submodule F R)(I:Ideal R)(J:Ideal S)
  (φ:R →ₐ[F] S)(hle:I≤J.comap φ)(hmem:∀x∈V,φ x∈J→x∈I):
  Module.finrank F (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) =
  Module.finrank F ((V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap):=by
 let ψ:(R ⧸ I) →ₐ[F] (S ⧸ J):=Ideal.quotientMapₐ J φ hle
 have hmap:(V.map (Ideal.Quotient.mkₐ F I).toLinearMap).map ψ.toLinearMap =
   (V.map φ.toLinearMap).map (Ideal.Quotient.mkₐ F J).toLinearMap:=by
  ext y;simp[Submodule.mem_map,ψ]
 rw[←hmap]
 have hinj:Function.Injective (ψ.toLinearMap.domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap)):=by
  rintro ⟨_,⟨x1,hx1,rfl⟩⟩ ⟨_,⟨x2,hx2,rfl⟩⟩ heq
  apply Subtype.ext
  change Ideal.Quotient.mk I x1=Ideal.Quotient.mk I x2
  rw[←sub_eq_zero, ←map_sub,Ideal.Quotient.eq_zero_iff_mem]
  apply hmem (x1-x2) (V.sub_mem hx1 hx2)
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_sub,sub_eq_zero]
  exact heq
 rw[←LinearMap.range_domRestrict (V.map (Ideal.Quotient.mkₐ F I).toLinearMap) ψ.toLinearMap]
 exact(LinearEquiv.ofInjective _ hinj).finrank_eq
theorem mvA(I:Ideal bdH)(S:Set (Fin 4 →₀ ℕ))[Finite S]
  (h0:(0:Fin 4 →₀ ℕ)∈S)(N:ℕ):
  MvPolynomial.affineHilbertFunction
   ((mvP I).comap (MvPolynomial.monomialMap lEJ (mvJ '' S))) N =
  MvPolynomial.affineHilbertFunction
   (I.comap (MvPolynomial.monomialMap dVZ S)) N:=by
 classical
 let ι:=algebraMap dVZ lEJ
 have hS5_0:(0:Exponent)∈mvJ '' S:=⟨0,h0,mvO⟩
 have himg_nsmul:N•(mvJ '' S)=mvJ '' (N•S):=by
  induction N with
  | zero=>
   ext m
   simp only[zero_smul,Set.mem_zero,Set.mem_image]
   constructor
   · rintro rfl;exact⟨0,rfl,mvO⟩
   · rintro ⟨a,rfl,rfl⟩;exact mvO
  | succ n ih=>
   rw[succ_nsmul,succ_nsmul,ih]
   ext m
   constructor
   · rintro ⟨a,⟨a4,ha4,rfl⟩,b,⟨b4,hb4,rfl⟩,rfl⟩
     exact⟨a4+b4,Set.add_mem_add ha4 hb4,mvK a4 b4⟩
   · rintro ⟨c4,⟨a4,ha4,b4,hb4,rfl⟩,rfl⟩
     exact⟨mvJ a4,⟨a4,ha4,rfl⟩,mvJ b4,⟨b4,hb4,rfl⟩,(mvK a4 b4).symm⟩
 have hRHS:=mwe
  (MvPolynomial.restrictTotalDegree S dVZ N)
  (I.comap (MvPolynomial.monomialMap dVZ S)) I
  (MvPolynomial.monomialMap dVZ S) le_rfl (fun _ _ h=>h)
 have hLHS:=mwe
  (MvPolynomial.restrictTotalDegree (mvJ '' S) lEJ N)
  ((mvP I).comap (MvPolynomial.monomialMap lEJ (mvJ '' S))) (mvP I)
  (MvPolynomial.monomialMap lEJ (mvJ '' S)) le_rfl (fun _ _ h=>h)
 have haffK:(MvPolynomial.restrictTotalDegree S dVZ N).map
   (MvPolynomial.monomialMap dVZ S).toLinearMap =
   MvPolynomial.restrictSupport dVZ (N•S):=by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0
     (MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mp hp)
  · rw[MvPolynomial.restrictSupport_eq_span,Submodule.span_le]
    rintro _ ⟨m,hm,rfl⟩
    have hex:∀(k:ℕ) {m:Fin 4 →₀ ℕ},m∈k•S →
      ∃p:MvPolynomial S dVZ,p.totalDegree≤k ∧
       MvPolynomial.monomialMap dVZ S p=MvPolynomial.monomial m 1:=by
     intro k
     induction k with
     | zero=>
      intro m hm;simp only[zero_smul,Set.mem_zero] at hm;subst hm
      exact⟨1,by simp,by simp⟩
     | succ k ih=>
      intro m hm
      rw[succ_nsmul] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩
      obtain⟨p,hp,hmp⟩:=ih ha
      refine⟨p*MvPolynomial.X ⟨b,hb⟩, ?_, ?_⟩
      · exact(MvPolynomial.totalDegree_mul _ _).trans (by simp[MvPolynomial.totalDegree_X];omega)
      · rw[map_mul,hmp,MvPolynomial.monomialMap_X,MvPolynomial.monomial_mul_monomial,mul_one]
    obtain⟨p,hp,hmp⟩:=hex N hm
    exact⟨p,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp,hmp⟩
 have haffG:(MvPolynomial.restrictTotalDegree (mvJ '' S) lEJ N).map
   (MvPolynomial.monomialMap lEJ (mvJ '' S)).toLinearMap =
   MvPolynomial.restrictSupport lEJ (N•(mvJ '' S)):=
  mjC.affine_image (mvJ '' S) hS5_0 N
 change Module.finrank lEJ
   ((MvPolynomial.restrictTotalDegree (mvJ '' S) lEJ N).map
    (Ideal.Quotient.mkₐ lEJ ((mvP I).comap (MvPolynomial.monomialMap lEJ (mvJ '' S)))).toLinearMap) =
  Module.finrank dVZ
   ((MvPolynomial.restrictTotalDegree S dVZ N).map
    (Ideal.Quotient.mkₐ dVZ (I.comap (MvPolynomial.monomialMap dVZ S))).toLinearMap)
 rw[hLHS,hRHS,haffG,haffK,himg_nsmul]
 let Ig:=I.map (MvPolynomial.map ι)
 let eqv:(lYV ⧸ mvP I) ≃ₗ[lEJ] (MvPolynomial (Fin 4) lEJ ⧸ Ig):=
  LinearEquiv.ofBijective
   (Ideal.Quotient.liftₐ (mvP I) ((Ideal.Quotient.mkₐ lEJ Ig).comp mv7) (fun g hg=>by
    change Ideal.Quotient.mk Ig (mv7 g)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mv1 I g).mp hg))).toLinearMap
   ⟨by
    intro x y hxy
    obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
    obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
    have hsub:mv7 (a-b)∈Ig:=by
     rw[map_sub, ←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
     exact hxy
    exact sub_eq_zero.mp (by
     rw[←map_sub]
     exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mv1 I (a-b)).mpr hsub)),
    by
    intro y
    obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective y
    refine⟨Ideal.Quotient.mk (mvP I) (MvPolynomial.rename Fin.castSucc q), ?_⟩
    change Ideal.Quotient.mk Ig (mv7 (MvPolynomial.rename Fin.castSucc q))=Ideal.Quotient.mk Ig q
    rw[mwb]⟩
 have hmap_eq:((MvPolynomial.restrictSupport lEJ (mvJ '' (N•S))).map
   (Ideal.Quotient.mkₐ lEJ (mvP I)).toLinearMap).map eqv.toLinearMap =
   (MvPolynomial.restrictSupport lEJ (N•S)).map
    (Ideal.Quotient.mkₐ lEJ Ig).toLinearMap:=by
  ext y
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    refine⟨mv7 p, ?_,rfl⟩
    rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff] at hp ⊢
    intro m4 hm4
    have hc:(mv7 p).coeff m4=p.coeff (mvJ m4):=by
     have hsum:=p.support_sum_monomial_coeff
     conv_lhs=>rw[←hsum,map_sum,MvPolynomial.coeff_sum]
     by_cases hmem:mvJ m4∈p.support
     · rw[Finset.sum_eq_single (mvJ m4)]
       · rw[mv9,MvPolynomial.coeff_monomial,ite_eq_left rfl]
       · intro k hk hkne
         obtain⟨k4,_,rfl⟩:=hp hk
         have hne4:k4≠m4:=fun h=>hkne (congrArg mvJ h)
         rw[mv9,MvPolynomial.coeff_monomial,ite_eq_right hne4]
       · intro hnot;exact(hnot hmem).elim
     · have h0:p.coeff (mvJ m4)=0:=MvPolynomial.notMem_support_iff.mp hmem
       rw[h0]
       apply Finset.sum_eq_zero
       intro k hk
       obtain⟨k4,_,rfl⟩:=hp hk
       have hne4:k4≠m4:=fun h=>hmem (h ▸ hk)
       rw[mv9,MvPolynomial.coeff_monomial,ite_eq_right hne4]
    have hne:p.coeff (mvJ m4)≠0:=by
     rw[←hc];exact MvPolynomial.mem_support_iff.mp hm4
    obtain⟨k4,hk4,hEq⟩:=hp (MvPolynomial.mem_support_iff.mpr hne)
    exact(mvJ.injective hEq) ▸ hk4
  · rintro ⟨q,hq,rfl⟩
    refine⟨Ideal.Quotient.mk (mvP I) (MvPolynomial.rename Fin.castSucc q),
     ⟨MvPolynomial.rename Fin.castSucc q, ?_,rfl⟩, ?_⟩
    · rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff] at hq ⊢
      intro m hm
      rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hm
      obtain⟨m4,hm4,rfl⟩:=Finset.mem_image.mp hm
      exact⟨m4,hq hm4,rfl⟩
    · change Ideal.Quotient.mk Ig (mv7 (MvPolynomial.rename Fin.castSucc q))=Ideal.Quotient.mk Ig q
      rw[mwb]
 have hfin_eq:Module.finrank lEJ
   ((MvPolynomial.restrictSupport lEJ (mvJ '' (N•S))).map
    (Ideal.Quotient.mkₐ lEJ (mvP I)).toLinearMap) =
   Module.finrank lEJ
    ((MvPolynomial.restrictSupport lEJ (N•S)).map
     (Ideal.Quotient.mkₐ lEJ Ig).toLinearMap):=by
  rw[←hmap_eq]
  exact(Submodule.equivMapOfInjective eqv.toLinearMap eqv.injective _).finrank_eq
 rw[hfin_eq]
 have hfinNS:(N•S).Finite:=by
  have hstep:∀k:ℕ,(k•S).Finite:=fun k=>by
   induction k with
   | zero=>simp
   | succ n ih=>rw[succ_nsmul];exact ih.add (Set.toFinite S)
  exact hstep N
 have:Finite ↑(N•S):=hfinNS.to_subtype
 exact mvU I (N•S)
theorem mvB(I:Ideal bdH)(S:Set (Fin 4 →₀ ℕ))[Finite S]
  (h0:(0:Fin 4 →₀ ℕ)∈S):
  MvPolynomial.affineHilbertPolynomial
   ((mvP I).comap (MvPolynomial.monomialMap lEJ (mvJ '' S))) =
  MvPolynomial.affineHilbertPolynomial
   (I.comap (MvPolynomial.monomialMap dVZ S)):=by
 obtain⟨N0,hN0⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial
  (I.comap (MvPolynomial.monomialMap dVZ S))
 symm
 refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀:=N0) fun N hN=> ?_
 rw[hN0 N hN,mvA I S h0 N]
def mvX:Set Exponent:={0,Finsupp.single (4:Fin 5) 1}
lemma mvY:mvX.Finite:=
 (Set.finite_singleton _).union (Set.finite_singleton _)
instance mvV:Finite mvX:=mvY.to_subtype
lemma mvZ(k:ℕ):(k•mvX).Finite:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[succ_nsmul];exact ih.add mvY
lemma mwg(k:ℕ):(0:Exponent)∈k•mvX:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[succ_nsmul]
  have h0:(0:Exponent)∈mvX:=Or.inl rfl
  simpa only[add_zero] using Set.add_mem_add ih h0
def mvz(J P:Ideal bdH)(hP:P.IsPrime):ℕ∞ :=
 letI:=hP
 let A:=Localization.AtPrime P
 Module.length A (A ⧸ J.map (algebraMap bdH A))
def mvy(P:Ideal bdH)(d:ℕ):Prop:=lYT (mvP P) d
theorem mvH:mvy (⊥ : Ideal bdH) 4:=by
 unfold mvy
 rw[mvQ]
 have h5:lYT (⊥ : Ideal lYV) 5:=lYX.lZh
 have hreg:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal lYV) (MvPolynomial.X (4:Fin 5))):=by
  intro a b hab
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective b
  have hq:Ideal.Quotient.mk (⊥ : Ideal lYV) (MvPolynomial.X (4:Fin 5)*(p-q))=0:=by
   rw[map_mul,map_sub,mul_sub,sub_eq_zero];exact hab
  have h0:MvPolynomial.X (4:Fin 5)*(p-q)=0:=
   Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hpq:p-q=0:=(mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _)
  exact congrArg (Ideal.Quotient.mk ⊥) (sub_eq_zero.mp hpq)
 have hd:=lZI (P:=(⊥ : Ideal lYV)) (D:=MvPolynomial.X (4:Fin 5))
  (d:=4) hreg h5
 simpa[dLq] using hd
theorem mvI{P Q:Ideal bdH}{d:ℕ}(h:P≤Q)(hP:mvy P d):mvy Q d:=
 lYZ.dim_mono (sup_le_sup_right (Ideal.map_mono h) _) hP
theorem mvG{P:Ideal bdH}{D:bdH}{d:ℕ}
  (hreg:IsLeftRegular (Ideal.Quotient.mk P D))(hd:mvy P (d+1)):
  mvy (P⊔Ideal.span {D}) d:=by
 unfold mvy
 rw[mvT]
 exact lZI (mvS hreg) hd
theorem mv3{J P:Ideal bdH}(h:J.IsMinimalPrime P):
  (1:ℕ∞)≤ mvz J P h.isPrime:=by
 have:=h.isPrime
 let A:=Localization.AtPrime P
 have hne:J.map (algebraMap bdH A)≠ ⊤ := by
  have hle:=Ideal.map_mono (f:=algebraMap bdH A) h.le
  rw[IsLocalization.AtPrime.map_eq_maximalIdeal P A] at hle
  exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hle
 have:Nontrivial (A ⧸ J.map (algebraMap bdH A)):=Ideal.Quotient.nontrivial_iff.mpr hne
 exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
def mv4(x:Fin 4→dVZ):Ideal bdH:=
 RingHom.ker (MvPolynomial.eval x)
theorem mv5:Function.Injective mv4:=by
 intro x y h
 funext i
 have hx:MvPolynomial.X i-MvPolynomial.C (x i)∈mv4 x:=by
  simp[mv4,RingHom.mem_ker]
 have hy:=RingHom.mem_ker.mp (h ▸ hx:_∈mv4 y)
 rw[map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hy
 exact hy.symm
theorem mv6{C:Ideal bdH}(hprime:C.IsPrime)(hdim:mvy C 1)
  {z:Fin 4→dVZ}(hz:C≤ mv4 z){D:bdH}(hprop:D∉C)
  (hD:MvPolynomial.eval z D=0):
  ∃hm:(C⊔Ideal.span {D}).IsMinimalPrime (mv4 z),
   (1:ℕ∞)≤ mvz (C⊔Ideal.span {D}) (mv4 z) hm.isPrime:=by
 have hmax:(mv4 z).IsMaximal:=by
  have hsurj:Function.Surjective (MvPolynomial.eval z):=fun c=>⟨MvPolynomial.C c,by simp⟩
  let eqv:=RingHom.quotientKerEquivOfSurjective hsurj
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
   (eqv.toMulEquiv.isField (Field.toIsField dVZ))
 have:=hprime
 have hreg:IsLeftRegular (Ideal.Quotient.mk C D):=
  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hprop)
 have hdim0:mvy (C⊔Ideal.span {D}) 0:=mvG hreg hdim
 have hmin:(C⊔Ideal.span {D}).IsMinimalPrime (mv4 z):=by
  refine⟨⟨hmax.isPrime,sup_le hz ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hD))⟩, ?_⟩
  intro P hP hPle
  have:=hP.1
  have hP0:mvy P 0:=mvI hP.2 hdim0
  let S1:Set (Fin 4 →₀ ℕ):=mji 1 1 1 1
  have h0S1:(0:Fin 4 →₀ ℕ)∈S1:=by simp[S1,mji]
  have hP_hilb:(MvPolynomial.affineHilbertPolynomial
    (P.comap (MvPolynomial.monomialMap dVZ S1))).natDegree=0:=by
   rw[←mvB P S1 h0S1]
   let φ:=Ideal.quotientMapₐ (mvP P) (MvPolynomial.monomialMap lEJ (mvJ '' S1)) le_rfl
   have hdeg:=(MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective φ
    Ideal.quotientMap_injective).trans (lYZ.l0b hP0)
   omega
  have hfinS1:Module.Finite dVZ
    (MvPolynomial S1 dVZ ⧸ P.comap (MvPolynomial.monomialMap dVZ S1)):=
   MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hP_hilb
  have hsurjS1:Function.Surjective (MvPolynomial.monomialMap dVZ S1):=by
   apply MvPolynomial.monomialMap_surjective
   intro i
   fin_cases i<;>simp[S1,mji]
  let ψ:=(Ideal.Quotient.mkₐ dVZ P).comp (MvPolynomial.monomialMap dVZ S1)
  have hψ:Function.Surjective ψ:=Ideal.Quotient.mk_surjective.comp hsurjS1
  have hkerψ:RingHom.ker ψ=P.comap (MvPolynomial.monomialMap dVZ S1):=by
   ext f;simp[ψ,RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
  let eqvP:=(Ideal.quotientEquivAlgOfEq dVZ hkerψ.symm).trans
   (Ideal.quotientKerAlgEquivOfSurjective hψ)
  have hfinP:Module.Finite dVZ (bdH ⧸ P):=
   Module.Finite.equiv eqvP.toLinearEquiv
  have hdomP:IsDomain (bdH ⧸ P):=Ideal.Quotient.isDomain P
  have:Algebra.IsIntegral dVZ (bdH ⧸ P):=Algebra.IsIntegral.of_finite dVZ (bdH ⧸ P)
  have hfieldP:IsField (bdH ⧸ P):=
   (Algebra.IsIntegral.isField_iff_isField (R:=dVZ) (S:=bdH ⧸ P)
    (RingHom.injective (algebraMap dVZ (bdH ⧸ P)))).mp
    (Field.toIsField dVZ)
  have hPmax:P.IsMaximal:=Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr hfieldP
  exact(hPmax.eq_of_le hmax.ne_top hPle).ge
 exact⟨hmin,mv3 hmin⟩
end
end dRo.mvx

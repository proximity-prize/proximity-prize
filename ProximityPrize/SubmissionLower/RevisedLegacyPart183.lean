-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart178
import ProximityPrize.SubmissionLower.RevisedLegacyPart181
import ProximityPrize.SubmissionLower.LegacyPart182
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace bd8.rUL
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial MvPolynomial Finset
open K1 (I K)
open a6C (L a7X)
open dZW (dZ0 dZR kbG)
open lEO (lEJ)
open lYW (lYV)
open lYX (Exponent)
open lYY (Grade)
open mtD (Family mtF mtW mtP mtH mtS mtJ)
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (myM dTi ge9 ge8)
open bd8.dTf (dTg mwh geX mwW myk mwX myl myB myx myC myy mwU mwC mwV myj mx3 mx4 J4 M4 M4Z mw0 I4 mxd mxc mw7 mw6 mw9 mw8 mxa mwJ mwL mwM mwI mwK mwz mwA mwB mww mwy mwO mxt mxu mxv myD mwi mxi mya mwv mxR mxU myn mxb myb myd myi mxo mxr mye mxj myc mxk mxm mxl mxp)
open dRo.mvx (mvP mvz mvy mvH mvI mvG mv3 mv4 mv5)
open dRo.mCk (mDk mCn mDj mCE mDn mDp mDq mDD)
open dRo.rUK (mDI kbK mDO mDT mDV mDY)
open scoped Polynomial BigOperators Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable local instance:CommRing bdH:=inferInstance
noncomputable section
private lemma finrank_restrictSupport_mono_mod_X4'(I:Ideal bdH){S T:Set Exponent}
  [Finite S][Finite T](hsub:∀m∈S,m 4=0→m∈T):
  Module.finrank lEJ
   ((MvPolynomial.restrictSupport lEJ S).map (Ideal.Quotient.mkₐ lEJ (mvP I)).toLinearMap) ≤
  Module.finrank lEJ
   ((MvPolynomial.restrictSupport lEJ T).map (Ideal.Quotient.mkₐ lEJ (mvP I)).toLinearMap):=by
 have hfinT:Module.Finite lEJ (MvPolynomial.restrictSupport lEJ T):=
  Module.Finite.of_basis (MvPolynomial.basisRestrictSupport lEJ T)
 haveI:Module.Finite lEJ
   ((MvPolynomial.restrictSupport lEJ T).map (Ideal.Quotient.mkₐ lEJ (mvP I)).toLinearMap):=
  Module.Finite.map _ _
 refine Submodule.finrank_mono ?_
 rintro _ ⟨p,hp,rfl⟩
 let q:lYV:= ∑m∈p.support.filter (fun m=>m 4=0),MvPolynomial.monomial m (p.coeff m)
 refine⟨q, ?_, ?_⟩
 · rw[SetLike.mem_coe,MvPolynomial.mem_restrictSupport_iff]
   intro m hm
   have hsup:q.support⊆p.support.filter (fun m=>m 4=0):=by
    intro k hk
    rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_sum] at hk
    obtain⟨k',hk',hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero hk
    rw[MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · exact heq ▸ hk'
    · exact(hne rfl).elim
   have hms:=Finset.mem_filter.mp (hsup hm)
   exact hsub m (((MvPolynomial.mem_restrictSupport_iff lEJ).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
 · change Ideal.Quotient.mk (mvP I) q=Ideal.Quotient.mk (mvP I) p
   symm
   rw[←sub_eq_zero, ←map_sub,Ideal.Quotient.eq_zero_iff_mem,dRo.mvx.mv1,map_sub]
   have hpq:dRo.mvx.mv7 p=dRo.mvx.mv7 q:=by
    conv_lhs=>rw[←p.support_sum_monomial_coeff]
    rw[map_sum,map_sum, ←Finset.sum_filter_add_sum_filter_not p.support (fun m=>m 4=0)]
    have hzero: ∑m∈p.support.filter (fun m=> ¬m 4=0),
      dRo.mvx.mv7 (MvPolynomial.monomial m (p.coeff m))=0:=
     Finset.sum_eq_zero fun m hm=>by
      have hm4:m 4≠0:=(Finset.mem_filter.mp hm).2
      rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
      have h4mem:(4:Fin 5)∈m.support:=Finsupp.mem_support_iff.mpr hm4
      rw[←Finset.mul_prod_erase _ _ h4mem,map_pow,dRo.mvx.mv8,
       zero_pow hm4,zero_mul,mul_zero]
    rw[hzero,add_zero]
   rw[hpq,sub_self];exact Submodule.zero_mem _
private lemma m4_zero_of_mem_support4Cap5_add_last'{c:mwh}{k:ℕ}{m:Exponent}
  (hm:m∈mwO c+k•dRo.mvx.mvX)(hm4:m 4=0):
  m∈mwO c:=by
 rcases hm with ⟨a,ha,b,hb,rfl⟩
 have hlast:∀(n:ℕ) {b:Exponent},b∈n•dRo.mvx.mvX→ ∀i:Fin 4,b i.castSucc=0:=by
  intro n
  induction n with
  | zero=>intro b hb i;simp only[zero_smul,Set.mem_zero] at hb;subst hb;simp
  | succ n ih=>
   intro b hb i;rw[succ_nsmul] at hb
   rcases hb with ⟨x,hx,y,hy,rfl⟩
   rw[Finsupp.add_apply,ih hx i,zero_add]
   rcases hy with rfl | rfl
   · simp
   · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
 have hb4:b 4=0:=by rw[Finsupp.add_apply,ha.2.2.2.2.2,zero_add] at hm4;exact hm4
 have hb0:b=0:=by ext i;exact Fin.lastCases hb4 (fun j=>hlast k hb j) i
 simpa[hb0] using ha
private lemma mEY{a0 b0 c0 a1 b1 c1:ℚ}{N0:ℕ}
  (hle:∀N:ℕ,N0≤N→a0*(N:ℚ)^2+b0*N+c0≤a1*(N:ℚ)^2+b1*N+c1):
  a0≤a1:=by
 by_contra hgt;push Not at hgt
 have hdiff:0<a0-a1:=sub_pos.mpr hgt
 obtain⟨K,hK⟩:=exists_nat_gt ((|b1-b0| + |c1-c0| + 1)/(a0-a1))
 let N:ℕ:=max (max N0 K) 1
 have hN1:(1:ℚ)≤(N:ℚ):=by exact_mod_cast le_max_right (max N0 K) 1
 have hNK:(K:ℚ)≤(N:ℚ):=by exact_mod_cast (le_max_right N0 K).trans (le_max_left _ 1)
 have hN0:N0≤N:=(le_max_left N0 K).trans (le_max_left _ 1)
 have h1:=hle N hN0
 have hmul: |b1-b0| + |c1-c0| + 1<(a0-a1)*(N:ℚ):=by
  have:=(div_lt_iff₀ hdiff).mp (hK.trans_le hNK)
  linarith
 have hNsq:(a0-a1)*(N:ℚ)^2≥(a0-a1)*(N:ℚ)*(N:ℚ):=by linarith [sq (N:ℚ)]
 have hb:(b1-b0)*(N:ℚ)≤ |b1-b0| * (N:ℚ):=
  mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
 have hc:c1-c0≤ |c1-c0| * (N:ℚ):=
  (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)
 nlinarith
private def grade5'(a0 a1 a2 a3 a4:ℕ):Grade:=
 Finsupp.equivFunOnFinite.symm ![a0,a1,a2,a3,a4]
@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 0=a0:=rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 1=a1:=rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 2=a2:=rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 3=a3:=rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 4=a4:=rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0:Fin 4))=a0:=rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1:Fin 4))=a1:=rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2:Fin 4))=a2:=rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4:ℕ):grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3:Fin 4))=a3:=rfl
private lemma finset_sum_mem_sum'{ι:Type*} [DecidableEq ι](s:Finset ι)
  {f:ι→Exponent}{S:ι→ Set Exponent}(h:∀i∈s,f i∈S i):
  (∑i∈s,f i)∈ ∑i∈s,S i:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih=>
  rw[Finset.sum_insert hi,Finset.sum_insert hi]
  exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
   (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
private lemma diagonalExponents_family4'(cs:Fin 4→mwh)(hc:∀i,geX (cs i).1)
  (t:Grade):
  mtF (mxt cs) t =
   mwO (myl 2 (myn cs (fun i=>t i.castSucc))) +
    (t (Fin.last 4))•dRo.mvx.mvX:=by
 classical
 have hsum4:∀(s:Finset (Fin 4)),
   (∑i∈s,(t i.castSucc)•mwO (myl 2 (cs i))) =
    mwO (myl 2
     ((∑i∈s,t i.castSucc*(cs i).1.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.1,
      ∑i∈s,t i.castSucc*(cs i).1.2.2.2),
      ∑i∈s,t i.castSucc*(cs i).2)):=by
  intro s
  induction s using Finset.induction_on with
  | empty=>
   simp only[Finset.sum_empty]
   simpa[myl,myk,myC,myB] using bd8.dTf.myu.symm
  | insert i s hi ih=>
   rw[Finset.sum_insert hi,ih,bd8.dTf.myt (mxa (hc i) 2)]
   have hch1:geX (myl (t i.castSucc) (myl 2 (cs i))).1:=
    mxa (mxa (hc i) 2) _
   have hch2:geX (myl 2
     ((∑j∈s,t j.castSucc*(cs j).1.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.1,
      ∑j∈s,t j.castSucc*(cs j).1.2.2.2),
      ∑j∈s,t j.castSucc*(cs j).2)).1:=by
    apply mxa
    refine⟨Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).1,
     Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
    · refine max_le (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
      rw[Finset.mul_sum]
      refine Finset.sum_le_sum fun j _=> ?_
      calc 2*(t j.castSucc*(cs j).1.2.2.1)=t j.castSucc*(2*(cs j).1.2.2.1):=by ring
       _≤t j.castSucc*(cs j).1.2.2.2:=Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
    · rw[←Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _=> ?_
      rw[←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (hc j).2.2.2
   rw[bd8.dTf.myp hch1 hch2]
   congr 1
   simp only[mwX,mwW,myl,myk,Finset.sum_insert hi]
   refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_<;>ring
 have hdiag:mtF (mxt cs) t =
   ∑i:Fin 5,(t i)•mxt cs i:=by
  ext m
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hmem:∀i:Fin 5,(∑j:Fin (t i),u i j)∈(t i)•mxt cs i:=by
     intro i
     have hstep:∀(k:ℕ) (f:Fin k→Exponent),(∀j,f j∈mxt cs i) →
       (∑j:Fin k,f j)∈k•mxt cs i:=by
      intro k
      induction k with
      | zero=>intro f _;simp
      | succ k ih=>
       intro f hf
       rw[Fin.sum_univ_castSucc,succ_nsmul]
       exact Set.add_mem_add (ih _ fun j=>hf j.castSucc) (hf (Fin.last k))
     exact hstep (t i) (u i) (hu i)
    exact finset_sum_mem_sum' Finset.univ (fun i _=>hmem i)
  · intro hm
    have hex:∀(s:Finset (Fin 5)) {m:Exponent},m∈ ∑i∈s,(t i)•mxt cs i →
      ∃u:(i:Fin 5)→Fin (t i)→Exponent,
       (∀i∈s, ∀j,u i j∈mxt cs i)∧m= ∑i∈s, ∑j,u i j:=by
     intro s
     induction s using Finset.induction_on with
     | empty=>
      intro m hm;simp only[Finset.sum_empty,Set.mem_zero] at hm;subst hm
      exact⟨fun _ _=>0,fun _ h=>(Finset.notMem_empty _ h).elim,by simp⟩
     | insert i s hi ih=>
      intro m hm
      rw[Finset.sum_insert hi] at hm
      rcases hm with ⟨a,ha,b,hb,rfl⟩
      obtain⟨u,hu,rfl⟩:=ih hb
      have h1:∀(k:ℕ) {a:Exponent},a∈k•mxt cs i →
        ∃v:Fin k→Exponent,(∀j,v j∈mxt cs i)∧a= ∑j,v j:=by
       intro k
       induction k with
       | zero=>
        intro a ha;simp only[zero_smul,Set.mem_zero] at ha;subst ha
        exact⟨fun j=>j.elim0,fun j=>j.elim0,by simp⟩
       | succ k ihk=>
        intro a ha;rw[succ_nsmul] at ha
        rcases ha with ⟨a1,ha1,a2,ha2,rfl⟩
        obtain⟨v,hv,rfl⟩:=ihk ha1
        refine⟨Fin.snoc v a2,fun j=>Fin.lastCases (by simpa using ha2) (fun j'=>by simpa using hv j') j, ?_⟩
        rw[Fin.sum_univ_castSucc];simp
      obtain⟨v,hv,rfl⟩:=h1 (t i) ha
      refine⟨Function.update u i v, ?_, ?_⟩
      · intro k hk j
        rcases Finset.mem_insert.mp hk with rfl | hks
        · simp[hv j]
        · have hne:k≠i:=fun he=>hi (he ▸ hks)
          simp[Function.update_of_ne hne,hu k hks j]
      · rw[Finset.sum_insert hi,Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk=> ?_
        have hne:k≠i:=fun he=>hi (he ▸ hk)
        simp[Function.update_of_ne hne]
    obtain⟨u,hu,rfl⟩:=hex Finset.univ hm
    exact⟨u,fun i j=>hu i (Finset.mem_univ i) j,rfl⟩
 rw[hdiag,Fin.sum_univ_castSucc]
 have hcast:(∑i:Fin 4,(t i.castSucc)•mxt cs i.castSucc) =
   ∑i:Fin 4,(t i.castSucc)•mwO (myl 2 (cs i)):=by
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[mxu]
 rw[hcast,hsum4 Finset.univ,mxv]
 rfl
private lemma mET(P:MvPolynomial (Fin 5) ℚ)(hdeg:P.totalDegree≤2)
  (k c:ℕ):
  ∃b0 c0:ℚ, ∀N:ℕ,
   P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)) =
    (P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
     P.coeff (Finsupp.single 1 2)*(k:ℚ)^2)*(N:ℚ)^2+b0*(N:ℚ)+c0:=by
 let qN:Polynomial ℚ:=
  ∑α∈P.support,
   Polynomial.C (P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4)) *
    Polynomial.X^(α 0+α 1)
 have hqN_deg:qN.natDegree≤2:=by
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα=> ?_)
  have hle:=(MvPolynomial.le_totalDegree hα).trans hdeg
  rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
  exact(Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
 have hqN_ev:∀N:ℕ,qN.eval (N:ℚ)=P.eval (fun i=>((grade5' N (k*N) c c c i:ℕ):ℚ)):=fun N=>by
  dsimp only[qN];rw[←Polynomial.coe_evalRingHom,map_sum,MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α _=> ?_
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,Fin.prod_univ_five,
   grade5'_0,grade5'_1,grade5'_2,grade5'_3,grade5'_4,Nat.cast_mul]
  rw[mul_pow,pow_add,pow_add,pow_add];ring
 have hqN_c2:qN.coeff 2 =
   P.coeff (Finsupp.single 0 2)+P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=by
  dsimp only[qN];rw[Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  let e20:Fin 5 →₀ ℕ:=Finsupp.single 0 2
  let e11:Fin 5 →₀ ℕ:=Finsupp.single 0 1+Finsupp.single 1 1
  let e02:Fin 5 →₀ ℕ:=Finsupp.single 1 2
  have hsub:P.support.filter (fun α=>α 0+α 1=2)⊆({e20,e11,e02}:Finset (Fin 5 →₀ ℕ)):=by
   intro α hα
   obtain⟨hαs,h01⟩:=Finset.mem_filter.mp hα
   have hle:=(MvPolynomial.le_totalDegree hαs).trans hdeg
   rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_five] at hle
   have h2:α 2=0:=by omega
   have h3:α 3=0:=by omega
   have h4:α 4=0:=by omega
   have hcases:(α 0=2∧α 1=0)∨(α 0=1∧α 1=1)∨(α 0=0∧α 1=2):=by omega
   rcases hcases with ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩ | ⟨ha0,ha1⟩
   · have hEq:α=e20:=by ext j;fin_cases j<;>simp[e20,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_self _ _
   · have hEq:α=e11:=by ext j;fin_cases j<;>simp[e11,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
   · have hEq:α=e02:=by ext j;fin_cases j<;>simp[e02,ha0,ha1,h2,h3,h4]
     rw[hEq];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsplit: ∑α∈P.support,P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4) *
    (if 2=α 0+α 1 then (1:ℚ) else 0) =
    ∑α∈P.support.filter (fun α=>α 0+α 1=2),
     P.coeff α*(k:ℚ)^α 1*(c:ℚ)^(α 2+α 3+α 4):=by
   rw[Finset.sum_filter]
   refine Finset.sum_congr rfl fun α _=> ?_
   by_cases h:α 0+α 1=2
   · rw[ite_eq_left h.symm,ite_eq_left h,mul_one]
   · rw[ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]
  rw[hsplit]
  rw[Finset.sum_subset hsub (fun α _ hnot=>by
   have h0:P.coeff α=0:=by
    by_contra hne
    have hmem:α∈P.support:=MvPolynomial.mem_support_iff.mpr hne
    have h01:α 0+α 1=2:=by
     rcases Finset.mem_insert.mp ‹_› with rfl | h'
     · simp[e20]
     · rcases Finset.mem_insert.mp h' with rfl | h''
       · simp[e11]
       · rw[Finset.mem_singleton.mp h''];simp[e02]
    exact hnot (Finset.mem_filter.mpr ⟨hmem,h01⟩)
   simp[h0])]
  have hne1:e20≠e11:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e11] at this
  have hne2:e20≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e20,e02] at this
  have hne3:e11≠e02:=fun h=>by have:=congrArg (fun f:Fin 5 →₀ ℕ=>f 0) h;simp[e11,e02] at this
  rw[Finset.sum_insert (by simp[hne1,hne2]),Finset.sum_insert (by simp[hne3]),Finset.sum_singleton]
  simp only[e20,e11,e02,Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq, ↓reduceIte,
   add_zero,zero_add,pow_zero,pow_one,mul_one];ring
 refine⟨qN.coeff 1,qN.coeff 0,fun N=> ?_⟩
 rw[←hqN_ev N,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqN_deg),Finset.sum_range_succ,
  Finset.sum_range_succ,Finset.sum_range_one,hqN_c2]
 simp only[pow_zero,pow_one,mul_one];ring
theorem mEX{S:Ideal bdH}(hdim:mvy S 2)
  {c0 c1 p1 p2:mwh}(hc0:geX c0.1)(hc1:geX c1.1)
  (hp1:geX p1.1)(hp2:geX p2.1)
  (hcov:mx4 myy (mwX p1 p2)):
  mya ![c0,c1,myy,myy] S {0,1} =
   mya ![p1,p2,c0,c1] S {2,3}:=by
 let e:Fin 4 ≃ Fin 4:=
  { toFun:= ![2,3,0,1]
    invFun:= ![2,3,0,1]
    left_inv:=fun i=>by fin_cases i<;>rfl
    right_inv:=fun i=>by fin_cases i<;>rfl }
 have hswap:mya ![p1,p2,c0,c1] S {2,3}=mya ![c0,c1,p1,p2] S {0,1}:=by
  have hcomp:(![p1,p2,c0,c1]:Fin 4→mwh) ∘ e= ![c0,c1,p1,p2]:=by
   funext i;fin_cases i<;>rfl
  have himg:({2,3}:Finset (Fin 4)).map e.symm.toEmbedding={0,1}:=by decide
  have h:=mDj e ![p1,p2,c0,c1] S {2,3}
  rw[hcomp,himg] at h;exact h.symm
 rw[hswap]
 let cs0:Fin 4→mwh:= ![c0,c1,myy,myy]
 let cs1:Fin 4→mwh:= ![c0,c1,p1,p2]
 have hch0:∀i,geX (cs0 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact mxc
 have hch1:∀i,geX (cs1 i).1:=fun i=>by
  fin_cases i<;>first | exact hc0 | exact hc1 | exact hp1 | exact hp2
 have hex_poly:∀(cs:Fin 4→mwh),
   ∃(P:MvPolynomial (Fin 5) ℚ) (N0:ℕ),
    P.totalDegree≤2 ∧
    mya cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4 ∧
    ∀t:Grade,(∀i,N0≤t i) →
     P.eval (fun i=>(t i:ℚ)) =
      (Module.finrank lEJ ((MvPolynomial.restrictSupport lEJ (mtF (mxt cs) t)).map
       (Ideal.Quotient.mkₐ lEJ (mvP S)).toLinearMap):ℚ):=fun cs=>by
  obtain⟨P,_,hp,_,_⟩:=lYY.mj5 mjB.proof
   (mtD.Generator (mxt cs)) (mtD.anp (mxt cs))
   (mtP (mxt cs) (mvP S)) (mtP (mxt cs) (mvP S))
   (mtS (mxt cs) (mvP S))
   (mtS (mxt cs) (mvP S)) le_rfl
  have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=
   mtJ (mxt cs) (myD cs) (mvP S) t n
  have hP_deg:P.totalDegree≤2:=
   mtD.mtR (mxt cs) (mvP S) hdim hp hdiag
  obtain⟨N0,hN0⟩:=hp
  have hmd_eq:mya cs S {0,1}=P.coeff (Finsupp.single 0 1+Finsupp.single 1 1)/4:=by
   unfold mya
   rw[mtD.mtX (mxt cs) (mvP S) _ ⟨N0,hN0⟩ hdiag]
   have hcard:(({0,1}:Finset (Fin 4)).image Fin.castSucc).card=2:=by decide
   have hsq:lYY.squarefree (({0,1}:Finset (Fin 4)).image Fin.castSucc) =
     Finsupp.single 0 1+Finsupp.single 1 1:=by
    have himg:(({0,1}:Finset (Fin 4)).image Fin.castSucc)=({0,1}:Finset (Fin 5)):=by decide
    rw[himg,lYY.squarefree,Finset.sum_pair (by decide)];rfl
   rw[hcard,hsq];norm_num
  refine⟨P,N0,hP_deg,hmd_eq,fun t ht=> ?_⟩
  rw[hN0 t ht]
  have h1:=mtJ (mxt cs) (myD cs) (mvP S) t 1
  rw[one_smul] at h1
  have haff:=mjC.mky
   (MvPolynomial.restrictTotalDegree (mtF (mxt cs) t) lEJ 1)
   (mtH (mxt cs) (mvP S) t) (mvP S)
   (MvPolynomial.monomialMap lEJ (mtF (mxt cs) t)) le_rfl (fun _ _ h=>h)
  have hzero_d:(0:Exponent)∈mtF (mxt cs) t:=
   ⟨fun _ _=>0,fun i _=>myD cs i,by simp⟩
  have himg:=mjC.affine_image (mtF (mxt cs) t) hzero_d 1
  rw[one_smul] at himg
  change (lYY.l0a (mtD.anp (mxt cs)) (mtP (mxt cs) (mvP S)) t:ℚ)=_
  rw[h1]
  change (Module.finrank lEJ
   ((MvPolynomial.restrictTotalDegree (mtF (mxt cs) t) lEJ 1).map
    (Ideal.Quotient.mkₐ lEJ (mtH (mxt cs) (mvP S) t)).toLinearMap):ℚ)=_
  rw[haff,himg]
 obtain⟨P0,N0,hdeg0,hmd0,hev0⟩:=hex_poly cs0
 obtain⟨P1,N1,hdeg1,hmd1,hev1⟩:=hex_poly cs1
 let R:=mwX p1 p2
 let M:ℕ:=max (max R.1.1 (max R.1.2.2.2 R.2)) 1
 have hR_le:mx4 R (myl M myy):=by
  have hchR:geX R.1:=mw8 hp1 hp2
  have h1:=hchR.1;have h2:=hchR.2.1;have h3:=hchR.2.2.1;have h4:=hchR.2.2.2
  simp only[mx4,mx3,myl,myk,myy,myx,M]
  omega
 let B0:ℕ:=max (max N0 N1) 1
 have hray_eq:∀k:ℕ,1≤k →
   P0.coeff (Finsupp.single 0 2)+P0.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P0.coeff (Finsupp.single 1 2)*(k:ℚ)^2 =
   P1.coeff (Finsupp.single 0 2)+P1.coeff (Finsupp.single 0 1+Finsupp.single 1 1)*(k:ℚ) +
    P1.coeff (Finsupp.single 1 2)*(k:ℚ)^2:=fun k hk=>by
  apply le_antisymm
  · obtain⟨b0,d0,hq0⟩:=mET P0 hdeg0 k B0
    obtain⟨b1,d1,hq1⟩:=mET P1 hdeg1 k (2*B0)
    apply mEY (b0:=b0) (c0:=d0) (b1:=b1) (c1:=d1) (N0:=B0)
    intro N hN
    rw[←hq0 N, ←hq1 N]
    let t0:=grade5' N (k*N) B0 B0 B0
    let t1:=grade5' N (k*N) (2*B0) (2*B0) (2*B0)
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤B0;omega
     · change N0≤B0;omega
     · change N0≤B0;omega
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
     · change N1≤2*B0;omega
    rw[hev0 t0 ht0,hev1 t1 ht1]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs0 hch0 t0] at hm
     rw[diagonalExponents_family4' cs1 hch1 t1]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:mx4 (myl 2 (myn cs0 fun i=>t0 i.castSucc))
       (myl 2 (myn cs1 fun i=>t1 i.castSucc)):=by
      have h1:=hcov.1.1;have h2:=hcov.1.2.1;have h3:=hcov.1.2.2.1
      have h4:=hcov.1.2.2.2;have h5:=hcov.2
      simp only[mwX,mwW,myy,myx] at h1 h2 h3 h4 h5
      simp only[mx4,mx3,myl,myk,myn,Fin.sum_univ_four,
       cs0,cs1,t0,t1,myy,myx,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (bd8.dTf.mys hle_sum hm0)
      (dRo.mvx.mwg _)
  · obtain⟨b1,d1,hq1⟩:=mET P1 hdeg1 k B0
    obtain⟨b0,d0,hq0⟩:=mET P0 hdeg0 k (M*B0)
    apply mEY (b0:=b1) (c0:=d1) (b1:=b0) (c1:=d0) (N0:=B0)
    intro N hN
    rw[←hq1 N, ←hq0 N]
    let t1:=grade5' N (k*N) B0 B0 B0
    let t0:=grade5' N (k*N) (M*B0) (M*B0) (M*B0)
    have hM1:1≤M:=le_max_right _ 1
    have hB0_N0:N0≤B0:=(le_max_left N0 N1).trans (le_max_left _ 1)
    have hB0_N1:N1≤B0:=(le_max_right N0 N1).trans (le_max_left _ 1)
    have ht1:∀i,N1≤t1 i:=fun i=>by
     fin_cases i
     · change N1≤N;omega
     · change N1≤k*N;nlinarith
     · change N1≤B0;omega
     · change N1≤B0;omega
     · change N1≤B0;omega
    have ht0:∀i,N0≤t0 i:=fun i=>by
     fin_cases i
     · change N0≤N;omega
     · change N0≤k*N;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
     · change N0≤M*B0;nlinarith
    rw[hev1 t1 ht1,hev0 t0 ht0]
    exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4=>by
     rw[diagonalExponents_family4' cs1 hch1 t1] at hm
     rw[diagonalExponents_family4' cs0 hch0 t0]
     have hm0:=m4_zero_of_mem_support4Cap5_add_last' hm hm4
     have hle_sum:mx4 (myl 2 (myn cs1 fun i=>t1 i.castSucc))
       (myl 2 (myn cs0 fun i=>t0 i.castSucc)):=by
      have h1:=hR_le.1.1;have h2:=hR_le.1.2.1;have h3:=hR_le.1.2.2.1
      have h4:=hR_le.1.2.2.2;have h5:=hR_le.2
      simp only[R,mwX,mwW,myl,myk,myy,myx] at h1 h2 h3 h4 h5
      simp only[mx4,mx3,myl,myk,myn,Fin.sum_univ_four,
       cs0,cs1,t0,t1,myy,myx,Matrix.cons_val_zero,Matrix.cons_val_one,
       Matrix.cons_val,grade5'_cs0,grade5'_cs1,grade5'_cs2,grade5'_cs3]
      refine⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,by nlinarith⟩
     simpa using Set.add_mem_add (bd8.dTf.mys hle_sum hm0)
      (dRo.mvx.mwg _)
 have h1:=hray_eq 1 (by decide)
 have h2:=hray_eq 2 (by decide)
 have h3:=hray_eq 3 (by decide)
 rw[hmd0,hmd1]
 push_cast at h1 h2 h3
 linarith
private lemma mEU{P1 P2:bdH}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal bdH}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S)
  (w:ℕ)(h1:(w:ℕ∞)≤ mvz (Ideal.span {P1,P2}) S hmin.isPrime):
  ∀N:ℕ,((N*w:ℕ):ℕ∞)≤ mvz (Ideal.span {P1,P2^N}) S hmin.isPrime:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 intro N
 induction N with
 | zero=>simp
 | succ k ih=>
  have:=hmin.isPrime
  let A:=Localization.AtPrime S
  let f:bdH →+* A:=algebraMap bdH A
  have ha:∀x:bdH,x*P2^k∈Ideal.span {P1,P2^(k+1)}↔x∈Ideal.span {P1,P2}:=fun x=>by
   constructor
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     have hmem1:(x-v*P2)*P2^k∈Ideal.span {P1}:=by
      rw[Ideal.mem_span_singleton]
      refine⟨u, ?_⟩
      rw[pow_succ'] at huv
      linear_combination -huv
     have hpow_not:P2^k∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem k hp)
     have hsub:x-v*P2∈Ideal.span {P1}:=(hP1_prime.mem_or_mem hmem1).resolve_right hpow_not
     obtain⟨w,hw⟩:=Ideal.mem_span_singleton.mp hsub
     exact⟨w,v,by linear_combination -hw⟩
   · intro hx
     rw[Ideal.mem_span_pair] at hx ⊢
     obtain⟨u,v,huv⟩:=hx
     refine⟨u*P2^k,v, ?_⟩
     rw[pow_succ']
     linear_combination huv*P2^k
  have hsup:Ideal.span {P1,P2^(k+1)}⊔Ideal.span {P2^k}=Ideal.span {P1,P2^k}:=by
   apply le_antisymm
   · refine sup_le ?_ ?_
     · rw[Ideal.span_le];rintro g (rfl | rfl)
       · exact Ideal.subset_span (by simp)
       · rw[pow_succ'];exact Ideal.mul_mem_left _ P2 (Ideal.subset_span (by simp))
     · rw[Ideal.span_singleton_le_iff_mem];exact Ideal.subset_span (by simp)
   · rw[Ideal.span_le];rintro g (rfl | rfl)
     · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
     · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hf:=mhq.mhF (mhq.mhz (S:=A) S.primeCompl ha)
  have hlen_eq:mvz (Ideal.span {P1,P2^(k+1)}) S hmin.isPrime =
    mvz (Ideal.span {P1,P2}) S hmin.isPrime +
    mvz (Ideal.span {P1,P2^k}) S hmin.isPrime:=by
   change Module.length A (A ⧸ (Ideal.span {P1,P2^(k+1)}).map f) =
    Module.length A (A ⧸ (Ideal.span {P1,P2}).map f) +
    Module.length A (A ⧸ (Ideal.span {P1,P2^k}).map f)
   rw[←hsup,Ideal.map_sup]
   rw[Ideal.map_span f {P2^k},Set.image_singleton]
   exact hf
  rw[hlen_eq,Nat.succ_mul,Nat.cast_add,add_comm]
  exact add_le_add h1 ih
lemma mE0{x y E0 E1:mwh}
  (hx:geX x.1)(hy:geX y.1)(hE0:geX E0.1)(hE1:geX E1.1)
  {P1 P2:bdH}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:mwv P1 x)(hP2_cap:mwv P2 y)
  (Surfs:Finset (Ideal bdH))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S)
  (W:Ideal bdH→ℕ)
  (hw:∀S, ∀hS:S∈Surfs,
   (W S:ℕ∞)≤ mvz (Ideal.span {P1,P2}) S (hSurfs S hS).isPrime):
  ∑S∈Surfs,(W S:ℚ)*mya ![E0,E1,myy,myy] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdim_P1:mvy (Ideal.span {P1}) 3:=by
  have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal bdH) P1):=
   IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
  simpa using mvG hr mvH
 have hstepN:∀N:ℕ,1≤N →
   (N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mya ![E0,E1,myy,myy] S {0,1}) ≤
    (N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x myy E0 E1:ℚ):=fun N hN=>by
  let yN:mwh:=mwX (myl N y) myy
  have hyN_ch:geX yN.1:=mw8 (mxa hy N) mxc
  have hcov_yN:mx4 myy yN:=by
   simp only[yN,mx4,mx3,mwX,mwW,myl,myk,myy,myx];omega
  have hcov_xyN:mx4 myy (mwX x yN):=by
   have h1:=hcov_yN.1.1;have h2:=hcov_yN.1.2.1;have h3:=hcov_yN.1.2.2.1
   have h4:=hcov_yN.1.2.2.2;have h5:=hcov_yN.2
   simp only[mx4,mx3,mwX,mwW,myy,myx] at h1 h2 h3 h4 h5 ⊢;omega
  let cs:Fin 4→mwh:= ![x,yN,E0,E1]
  have hcov_cs:mwi cs:=mxi (i:=1) hcov_yN
  have hch_cs:∀i,geX (cs i).1:=fun i=>by
   fin_cases i<;>first | exact hx | exact hyN_ch | exact hE0 | exact hE1
  have hP2N_not:P2^N∉Ideal.span {P1}:=fun hp=>hP2_not (hP1_prime.mem_of_pow_mem N hp)
  have hspan_eq:Ideal.span {P1,P2^N}=Ideal.span {P1}⊔Ideal.span {P2^N}:=by
   rw[Ideal.span_insert,sup_comm]
  have hdim_12N:mvy (Ideal.span {P1,P2^N}) 2:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   exact mvG hr hdim_P1
  have hmin_iff:∀Q:Ideal bdH,Q.IsPrime →
    (Ideal.span {P1,P2^N}≤Q↔Ideal.span {P1,P2}≤Q):=fun Q hQ=>by
   simp only[Ideal.span_le,Set.subset_def,Set.mem_insert_iff,Set.mem_singleton_iff,forall_eq_or_imp,forall_eq]
   exact⟨fun ⟨h1,h2⟩=>⟨h1,hQ.mem_of_pow_mem N h2⟩,fun ⟨h1,h2⟩=>⟨h1,Q.pow_mem_of_mem h2 N (by omega)⟩⟩
  have hSurfsN:∀S∈Surfs,(Ideal.span {P1,P2^N}).IsMinimalPrime S:=fun S hS=>by
   have hm:=hSurfs S hS
   refine⟨⟨hm.isPrime,(hmin_iff S hm.isPrime).mpr hm.le⟩,fun Q ⟨hQp,hQle⟩ hQS=>
    hm.2 ⟨hQp,(hmin_iff Q hQp).mp hQle⟩ hQS⟩
  have hsum_eq:(N:ℚ)*(∑S∈Surfs,(W S:ℚ)*mya ![E0,E1,myy,myy] S {0,1}) =
    ∑S∈Surfs,((N*W S:ℕ):ℚ)*mya cs S {2,3}:=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun S hS=> ?_
   rw[Nat.cast_mul,mul_assoc]
   congr 1
   congr 1
   exact mEX (mvI (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
  rw[hsum_eq]
  have hstep1:=mxo hcov_cs (Ideal.span {P1,P2^N}) {2,3} (by simpa using hdim_12N)
   Surfs id (fun S=>N*W S) (Set.injOn_id _)
   (fun S hS=>⟨hSurfsN S hS,mEU hP1_irr hndvd (hSurfs S hS) (W S) (hw S hS) N⟩)
  have hP2N_cap:mwv (P2^N) yN:=by
   have hp:=mxU hP2_cap N
   exact mxR (by
    simp only[yN,mx4,mx3,mwX,mwW,myl,myk,myy,myx];omega) hp
  have hstep2:mya cs (Ideal.span {P1,P2^N}) {2,3}≤ mya cs (Ideal.span {P1}) {1,2,3}:=by
   rw[hspan_eq]
   have hr:IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2^N)):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
   simpa[show insert (1:Fin 4) ({2,3}:Finset (Fin 4))={1,2,3} by decide] using
    myi cs (Ideal.span {P1}) {2,3} 1 (by decide) (by simpa using hdim_P1) (P2^N) (by simpa[cs] using hP2N_cap) hr
  have hstep3:mya cs (Ideal.span {P1}) {1,2,3}≤ mya cs ⊥ {0,1,2,3}:=by
   have hr:IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal bdH) P1):=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
   simpa[show insert (0:Fin 4) ({1,2,3}:Finset (Fin 4))={0,1,2,3} by decide] using
    myi cs ⊥ {1,2,3} 0 (by decide) (by simpa using mvH) P1 (by simpa[cs] using hP1_cap) hr
  have hbot:mya cs ⊥ {0,1,2,3}=(I4 x yN E0 E1:ℚ):=by
   simpa[cs,show({0,1,2,3}:Finset (Fin 4))=Finset.univ by decide] using myb cs hch_cs
  have hI4_lin:(I4 x yN E0 E1:ℚ)=(N:ℚ)*(I4 x y E0 E1:ℚ)+(I4 x myy E0 E1:ℚ):=by
   have hZ:I4 x yN E0 E1=(N:ℤ)*I4 x y E0 E1+I4 x myy E0 E1:=by
    rw[mwz x yN,mww,mwy,mwz y x,mwz myy x]
   exact_mod_cast hZ
  dsimp only[id] at hstep1
  linarith [hstep1,hstep2,hstep3,hbot,hI4_lin]
 by_contra hgt;push Not at hgt
 set S_val:= ∑S∈Surfs,(W S:ℚ)*mya ![E0,E1,myy,myy] S {0,1}
 set diff:=S_val-(I4 x y E0 E1:ℚ)
 have hdiff_pos:0<diff:=sub_pos.mpr hgt
 obtain⟨N0,hN0⟩:=exists_nat_gt ((I4 x myy E0 E1:ℚ)/diff)
 let N:=max N0 1
 have hN_pos:(0:ℚ)<(N:ℚ):=by exact_mod_cast le_max_right N0 1
 have hN_gt:(I4 x myy E0 E1:ℚ)/diff<(N:ℚ):=
  hN0.trans_le (by exact_mod_cast le_max_left N0 1)
 have hmul:(I4 x myy E0 E1:ℚ)<(N:ℚ)*diff:=by
  have:=(div_lt_iff₀ hdiff_pos).mp hN_gt;linarith
 have hbd:=hstepN N (le_max_right N0 1)
 dsimp only[S_val,diff] at hmul
 linarith
lemma mEZ{x y E0 E1:mwh}
  (hx:geX x.1)(hy:geX y.1)(hE0:geX E0.1)(hE1:geX E1.1)
  {P1 P2:bdH}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  (hP1_cap:mwv P1 x)(hP2_cap:mwv P2 y)
  (Surfs:Finset (Ideal bdH))
  (hSurfs:∀S∈Surfs,(Ideal.span {P1,P2}).IsMinimalPrime S):
  ∑S∈Surfs,mya ![E0,E1,myy,myy] S {0,1}≤(I4 x y E0 E1:ℚ):=by
 simpa using mE0 hx hy hE0 hE1 hP1_irr hndvd hP1_cap hP2_cap
  Surfs hSurfs (fun _=>1) (fun S hS=>by simpa using mv3 (hSurfs S hS))
lemma mEV{P1 P2:bdH}(hP1_irr:Irreducible P1)(hndvd:¬ (P1∣P2))
  {S:Ideal bdH}(hmin:(Ideal.span {P1,P2}).IsMinimalPrime S):
  mvy S 2∧ ¬ mvy S 1:=by
 have hP1_prime:(Ideal.span {P1}).IsPrime:=
  (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
 have hP2_not:P2∉Ideal.span {P1}:=fun h=>hndvd (Ideal.mem_span_singleton.mp h)
 have hdeg0:(MvPolynomial.affineHilbertPolynomial (mvP (⊥ : Ideal bdH))).natDegree=4:=by
  rw[dRo.mCk.mDm,
   MvPolynomial.natDegree_affineHilbertPolynomial_bot]
  simp
 have hmin1:((⊥ : Ideal bdH)⊔Ideal.span {P1}).IsMinimalPrime (Ideal.span {P1}):=by
  rw[bot_sup_eq]
  exact⟨⟨hP1_prime,le_rfl⟩,fun _ hQ _=>hQ.2⟩
 have hbot_prime:(⊥ : Ideal bdH).IsPrime:=
  ⟨by simp,fun {a b} h=>by simpa using mul_eq_zero.mp (by simpa using h)⟩
 have hdeg1:=mDn hbot_prime
  (by simpa using hP1_irr.ne_zero:P1∉(⊥ : Ideal bdH)) hmin1
 have hspan_eq:Ideal.span {P1,P2}=Ideal.span {P1}⊔Ideal.span {P2}:=by
  rw[Ideal.span_insert,sup_comm]
 rw[hspan_eq] at hmin
 have hdeg2:=mDn hP1_prime hP2_not hmin
 have hdegS:(MvPolynomial.affineHilbertPolynomial (mvP S)).natDegree=2:=by omega
 rw[mCE hmin.isPrime.ne_top,mCE hmin.isPrime.ne_top]
 omega
lemma mEW{S C:Ideal bdH}(hP:S.IsPrime)(hdim2:mvy S 2)
  (hnd1:¬ mvy S 1){D:bdH}(hprop:D∉S)
  (hmin:(S⊔Ideal.span {D}).IsMinimalPrime C):
  mvy C 1∧ ¬ mvy C 0:=by
 have hdegS:(MvPolynomial.affineHilbertPolynomial (mvP S)).natDegree=2:=by
  rw[mCE hP.ne_top] at hdim2 hnd1;omega
 have hdegC:=mDn hP hprop hmin
 rw[mCE hmin.isPrime.ne_top,mCE hmin.isPrime.ne_top]
 omega
end
end bd8.rUL

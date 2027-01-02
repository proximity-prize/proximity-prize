-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart054
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lsg
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing k4t gfm gfn gfq
open lcD los lpK lrO
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section ContractedData
structure lsh(S:k6J C K) (E:S.toProjModel.gfg)
  (S':ProjModel C K)(H':S.Div) where
 lsL:lcD.lcC S E
 ad4:2≤S'.k7N
 lr4:∀i,S'.coords i∈lov S H'
 lst:S.k7P E (S'.coords 0)= -H' E
 lsu:S.k7P E (S'.coords 1)= -H' E+1
 lsv:S.k7P E (S'.coords 2)= -H' E+1
 ltc:∀i:Fin (S'.k7N+1),i≠0→ -H' E+1≤S.k7P E (S'.coords i)
 lr3:∀P:S.toProjModel.k6E,
  IsUnit (⟨S'.coords 0/lqr S P H',lrT S P H' (lr4 0)⟩:P.1) ∨
  IsUnit (⟨S'.coords 1/lqr S P H',lrT S P H' (lr4 1)⟩:P.1) ∨
  IsUnit (⟨S'.coords 2/lqr S P H',lrT S P H' (lr4 2)⟩:P.1)
 ltd:∀P:S.toProjModel.k6E,P.k7O E →
  IsUnit (⟨S'.coords 0/lqr S P H',lrT S P H' (lr4 0)⟩:P.1)
 P_u:S.toProjModel.k6E
 P_v:S.toProjModel.k6E
 lsU:P_u.k7O E
 lsW:P_v.k7O E
 lsV:P_u≠P_v
 ltg:∀P:S.toProjModel.k6E,P.k7O E →
  S'.coords 1/(lqr S P H'*(kZy S P E).1)∈P.1
 ltj:∀P:S.toProjModel.k6E,P.k7O E →
  S'.coords 2/(lqr S P H'*(kZy S P E).1)∈P.1
 lte:∀P:S.toProjModel.k6E,(hPE:P.k7O E)→ P≠P_u →
  IsUnit (⟨S'.coords 1/(lqr S P H'*(kZy S P E).1),ltg P hPE⟩:P.1)
 ltf:k4t.k4H P_u.1
  ⟨S'.coords 1/(lqr S P_u H'*(kZy S P_u E).1),ltg P_u lsU⟩ (kZy S P_u E)=1
 lti:k4t.k4H P_v.1
  ⟨S'.coords 2/(lqr S P_v H'*(kZy S P_v E).1),ltj P_v lsW⟩ (kZy S P_v E)=1
 lth:IsUnit (⟨S'.coords 2/(lqr S P_u H'*(kZy S P_u E).1),ltj P_u lsU⟩:P_u.1)
 lta:∀P:S.toProjModel.k6E, ¬ P.k7O E →
  ∃α:Fin (S'.k7N+1),α≠0 ∧
   IsUnit (⟨S'.coords α/lqr S P H',lrT S P H' (lr4 α)⟩:P.1)
namespace lsh
variable{S:k6J C K}{E:S.toProjModel.gfg}
variable{S':ProjModel C K}{H':S.Div}
def u(_D:lsh S E S' H'):K:=S'.coords 1/S'.coords 0
def v(_D:lsh S E S' H'):K:=S'.coords 2/S'.coords 0
def t(D:lsh S E S' H'):K:=D.v/D.u
lemma ltN(D:lsh S E S' H'):D.u≠0:=
 div_ne_zero (S'.k6P 1) (S'.k6P 0)
lemma ltU(D:lsh S E S' H'):D.v≠0:=
 div_ne_zero (S'.k6P 2) (S'.k6P 0)
lemma ltF(D:lsh S E S' H'):D.t=S'.coords 2/S'.coords 1:=by
 unfold t v u;field_simp [S'.k6P 0,S'.k6P 1]
lemma ltz(D:lsh S E S' H'):S.k7P E D.u=1:=by
 unfold u
 rw[gfo.lci S E (S'.k6P 1) (S'.k6P 0),
  D.lsu,D.lst];omega
lemma ltA(D:lsh S E S' H'):S.k7P E D.v=1:=by
 unfold v
 rw[gfo.lci S E (S'.k6P 2) (S'.k6P 0),
  D.lsv,D.lst];omega
lemma lty(D:lsh S E S' H'):S.k7P E D.t=0:=by
 unfold t
 rw[gfo.lci S E D.ltU D.ltN,D.ltA,D.ltz];omega
lemma ltG(D:lsh S E S' H'):D.t∈E.1:=by
 have ht0:D.t≠0:=div_ne_zero D.ltU D.ltN
 exact(lpy S E ht0).mp (by rw[D.lty])
lemma ltK(D:lsh S E S' H'):D.u∈E.1:=
 (lpy S E D.ltN).mp (by rw[D.ltz];omega)
lemma ltR(D:lsh S E S' H'):D.v∈E.1:=
 (lpy S E D.ltU).mp (by rw[D.ltA];omega)
lemma ltH(D:lsh S E S' H'){P:S.toProjModel.k6E}
  (hPE:P.k7O E)(hne:P≠D.P_u):D.t∈P.1:=by
 have hu1:=D.lte P hPE hne
 obtain⟨w,hw⟩:=hu1
 have hden0:S'.coords 1/(lqr S P H'*(kZy S P E).1)≠0:=
  div_ne_zero (S'.k6P 1) (mul_ne_zero (lqs S P H') (k8A S P E))
 have hwinv:(w⁻¹:P.1ˣ).1.1=(S'.coords 1/(lqr S P H'*(kZy S P E).1))⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=S'.coords 1/(lqr S P H'*(kZy S P E).1):=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hden0;rw[mul_inv_cancel₀ hden0, ←h2];exact h1
 have hteq:D.t=(S'.coords 2/(lqr S P H'*(kZy S P E).1))*(w⁻¹:P.1ˣ).1.1:=by
  rw[hwinv,D.ltF]
  field_simp [lqs S P H',k8A S P E,S'.k6P 1]
 rw[hteq]
 exact P.1.mul_mem (D.ltj P hPE) (w⁻¹:P.1ˣ).1.2
private lemma lsp(S:k6J C K)(E:S.toProjModel.gfg)
  {P:S.toProjModel.k6E}(hPE:P.k7O E)
  {a:P.1}(ha0:a≠0)(ha_ordE:S.k7P E a.1=0):
  ∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ (a∈p∧kZy S P E∈p):=by
 intro p hp hht ⟨hap,heP⟩
 have hq:=k8H S P E hPE
 have hq_span:=k8z S P E hPE
 have hpr:(Ideal.span ({kZy S P E}:Set P.1)).IsPrime:=hq_span ▸ hq.1
 have hne_bot:Ideal.span ({kZy S P E}:Set P.1)≠ ⊥ := hq_span ▸ hq.2.1
 have hspan_lt_max:Ideal.span ({kZy S P E}:Set P.1)< maximalIdeal P.1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpr.ne_top) (hq_span ▸ hq.2.2.1)
 have hle:Ideal.span ({kZy S P E}:Set P.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr heP
 have hp_lt_max:p< maximalIdeal P.1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((k4s.k4A p).mp hht).2
 have hEq_p:p=Ideal.span ({kZy S P E}:Set P.1):=
  (k4s.k4v hne_bot hp_lt_max hle).symm
 rw[hEq_p] at hap
 obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
 have hq0:q.1≠0:=fun h0=>ha0 (by
  have hq_zero:q=0:=Subtype.ext h0
  rw[hq_zero,mul_zero] at hq_eq;exact hq_eq)
 have hval:a.1=(kZy S P E).1*q.1:=congr_arg Subtype.val hq_eq
 rw[hval,lco S E (k8A S P E) hq0,k8G S P E hPE] at ha_ordE
 have hq_nn:0≤S.k7P E q.1:=(lpy S E hq0).mpr (hPE q.2)
 omega
lemma ltE(D:lsh S E S' H'):
  ∃hmem:D.t⁻¹∈D.P_u.1,
   k4t.k4H D.P_u.1 ⟨D.t⁻¹,hmem⟩ (kZy S D.P_u E)=1:=by
 have hu2:=D.lth
 obtain⟨w,hw⟩:=hu2
 have hden0:S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1)≠0:=
  div_ne_zero (S'.k6P 2) (mul_ne_zero (lqs S D.P_u H') (k8A S D.P_u E))
 have hwinv:(w⁻¹:D.P_u.1ˣ).1.1=(S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1))⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=S'.coords 2/(lqr S D.P_u H'*(kZy S D.P_u E).1):=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hden0;rw[mul_inv_cancel₀ hden0, ←h2];exact h1
 have hteq:D.t⁻¹=(S'.coords 1/(lqr S D.P_u H'*(kZy S D.P_u E).1))*(w⁻¹:D.P_u.1ˣ).1.1:=by
  rw[hwinv,D.ltF,inv_div]
  field_simp [lqs S D.P_u H',k8A S D.P_u E,S'.k6P 2]
 have hmem:D.t⁻¹∈D.P_u.1:=hteq ▸ D.P_u.1.mul_mem (D.ltg D.P_u D.lsU) (w⁻¹:D.P_u.1ˣ).1.2
 refine⟨hmem, ?_⟩
 let f1:D.P_u.1:=⟨S'.coords 1/(lqr S D.P_u H'*(kZy S D.P_u E).1),D.ltg D.P_u D.lsU⟩
 have hprod:(⟨D.t⁻¹,hmem⟩:D.P_u.1)=f1*(w⁻¹:D.P_u.1ˣ).1:=Subtype.ext hteq
 rw[hprod]
 have hf1_ne0:f1≠0:=fun h0=>by
  have:S'.coords 1/(lqr S D.P_u H'*(kZy S D.P_u E).1)=0:=congr_arg Subtype.val h0
  exact div_ne_zero (S'.k6P 1)
   (mul_ne_zero (lqs S D.P_u H') (k8A S D.P_u E)) this
 have hord_f1:S.k7P E f1.1=0:=by
  change S.k7P E (S'.coords 1/(lqr S D.P_u H'*(kZy S D.P_u E).1))=0
  rw[gfo.lci S E (S'.k6P 1)
   (mul_ne_zero (lqs S D.P_u H') (k8A S D.P_u E)),
   lco S E (lqs S D.P_u H') (k8A S D.P_u E),
   lqz S D.P_u H' E D.lsU,k8G S D.P_u E D.lsU,D.lsu];omega
 have hcop_f1:=lsp S E D.lsU hf1_ne0 hord_f1
 have hcop_w:∀(p:Ideal D.P_u.1) [p.IsPrime],p.height=1→ ¬ ((w⁻¹:D.P_u.1ˣ).1∈p∧kZy S D.P_u E∈p):=
  fun p hp _ ⟨hwm,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hwm (w⁻¹:D.P_u.1ˣ).isUnit)
 rw[k4t.k4J hf1_ne0 (w⁻¹:D.P_u.1ˣ).ne_zero (k8x S D.P_u E)
  hcop_f1 hcop_w,k4t.k4L D.P_u.1 (w⁻¹:D.P_u.1ˣ).isUnit,add_zero]
 exact D.ltf
omit [IsAlgClosed C] in
private lemma lgU{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L][IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:ge2.Place C L){x:L}(hx:x≠0)(m:ℕ):
  ge2.Place.ord C L v (x^m)=(m:ℤ)*ge2.Place.ord C L v x:=by
 induction m with
 | zero=>simp[ge2.Place.ord_one]
 | succ m ih=>
  rw[pow_succ,ge2.Place.ord_mul C L v (pow_ne_zero m hx) hx,ih]
  push_cast;ring
private lemma ltD{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L][IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  [ge2.k1z C L]
  (v0:ge2.Place C L)(tRes:L)(htRes_ne0:tRes≠0)
  (hord_v0:ge2.Place.ord C L v0 tRes= -1)
  (hord_nn:∀v,v≠v0→0≤ge2.Place.ord C L v tRes)
  (n:ℕ)(f:L)(hf:f∈ge2.k3Y C L (Finsupp.single v0 (n:ℤ))):
  ∃p:C[X],f=Polynomial.aeval tRes p:=by
 let Dn:ge2.Divisor C L:=Finsupp.single v0 (n:ℤ)
 have hDn_nn:(0:ge2.Divisor C L)≤Dn:=by
  intro v;dsimp only[Dn];by_cases hv:v=v0
  · subst hv;simp
  · rw[Finsupp.single_eq_of_ne hv];rfl
 have hspec_le:ge2.k36 C L Dn≤ge2.k2z C L:=by
  have hle:ge2.k1x.k38 C L 0≤ge2.k1x.k38 C L Dn:=
   sup_le_sup_right (ge2.k1x.k3y C L hDn_nn) _
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
 have hrr_le:ge2.k3V C L Dn≤n+1:=by
  have hrr:=ge2.k3U C L Dn
  have hdeg:ge2.Divisor.deg C L Dn=(n:ℤ):=by
   rw[ge2.Divisor.k1Y,ge2.Place.k1T C L,Nat.cast_one,mul_one]
  rw[hdeg] at hrr
  omega
 have hval_t0:ge2.Place.val C L v0 tRes=WithZero.exp (1:ℤ):=by
  have:=ge2.Place.ggk C L v0 htRes_ne0
  rw[hord_v0] at this;simpa using this
 have hpow_mem:∀k:Fin (n+1),tRes^k.1∈ge2.k3Y C L Dn:=fun k v=>by
  rw[map_pow]
  by_cases hv:v=v0
  · subst hv
    rw[hval_t0, ←WithZero.exp_nsmul]
    dsimp only[Dn];rw[Finsupp.single_eq_same]
    exact WithZero.exp_le_exp.mpr (by simp;omega)
  · have hval_le1:ge2.Place.val C L v tRes≤1:=by
     rw[ge2.Place.ggk C L v htRes_ne0]
     exact WithZero.exp_le_exp.mpr (by have:=hord_nn v hv;omega)
    calc (ge2.Place.val C L v tRes)^k.1≤1^k.1:=pow_le_pow_left' hval_le1 k.1
     _=1:=one_pow k.1
     _=WithZero.exp (Dn v):=by
      dsimp only[Dn];rw[Finsupp.single_eq_of_ne hv];rfl
 let φ:(Fin (n+1)→ C) →ₗ[C] ge2.k3Y C L Dn:=
  { toFun:=fun c=>⟨∑k:Fin (n+1),algebraMap C L (c k)*tRes^k.1,
     Submodule.sum_mem _ fun k _=>by
      rw[←Algebra.smul_def];exact Submodule.smul_mem _ (c k) (hpow_mem k)⟩
    map_add':=fun a b=>Subtype.ext (by simp[add_mul,Finset.sum_add_distrib])
    map_smul':=fun r a=>Subtype.ext (by simp[Algebra.smul_def,Finset.mul_sum,mul_assoc]) }
 have hφ_inj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro c hc0
  by_contra hc_ne0
  let S_nz:=Finset.univ.filter (fun k:Fin (n+1)=>c k≠0)
  have hSnz_ne:S_nz.Nonempty:=by
   by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
   apply hc_ne0;ext k
   have:k∉S_nz:=hemp ▸ Finset.notMem_empty k
   simpa[S_nz] using this
  let kmax:=S_nz.max' hSnz_ne
  have hkmax_ne0:c kmax≠0:=(Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz_ne)).2
  have hsum0: ∑k:Fin (n+1),algebraMap C L (c k)*tRes^k.1=0:=congr_arg Subtype.val hc0
  have hlead:algebraMap C L (c kmax)*tRes^kmax.1 =
    -(∑k∈Finset.univ.erase kmax,algebraMap C L (c k)*tRes^k.1):=
   eq_neg_of_add_eq_zero_left (by
    rw[Finset.add_sum_erase Finset.univ (fun k:Fin (n+1)=>algebraMap C L (c k)*tRes^k.1) (Finset.mem_univ kmax)]
    exact hsum0)
  have hval_lhs:ge2.Place.val C L v0 (algebraMap C L (c kmax)*tRes^kmax.1) =
    WithZero.exp (kmax.1:ℤ):=by
   rw[map_mul,map_pow,ge2.Place.k4h C L v0 hkmax_ne0,one_mul,
    hval_t0, ←WithZero.exp_nsmul];simp
  have hval_rhs:ge2.Place.val C L v0
    (-(∑k∈Finset.univ.erase kmax,algebraMap C L (c k)*tRes^k.1)) <
    WithZero.exp (kmax.1:ℤ):=by
   rw[Valuation.map_neg]
   have hlt_all:∀k∈Finset.univ.erase kmax,
     ge2.Place.val C L v0 (algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ):=by
    intro k hk
    by_cases hck:c k=0
    · rw[hck,map_zero,zero_mul,map_zero];exact WithZero.zero_lt_coe _
    · have hk_lt:k<kmax:=lt_of_le_of_ne
       (Finset.le_max' S_nz k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hck⟩))
       (Finset.mem_erase.mp hk).1
      rw[map_mul,map_pow,ge2.Place.k4h C L v0 hck,one_mul,
       hval_t0, ←WithZero.exp_nsmul]
      exact WithZero.exp_lt_exp.mpr (by simp;exact hk_lt)
   have hsum_lt:∀(T:Finset (Fin (n+1))),
     (∀k∈T,ge2.Place.val C L v0 (algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ)) →
     ge2.Place.val C L v0 (∑k∈T,algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ):=by
    intro T hT
    induction T using Finset.induction_on with
    | empty=>simp
    | insert k T hkT ih=>
     rw[Finset.sum_insert hkT]
     exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (hT k (Finset.mem_insert_self _ _))
       (ih fun k' hk'=>hT k' (Finset.mem_insert_of_mem hk')))
   exact hsum_lt _ hlt_all
  rw[hlead] at hval_lhs
  exact(ne_of_lt hval_rhs) hval_lhs
 have hφ_surj:Function.Surjective φ:=by
  have hdim_eq:Module.finrank C (Fin (n+1)→ C)=Module.finrank C (ge2.k3Y C L Dn):=by
   have hle1:Module.finrank C (Fin (n+1)→ C)≤Module.finrank C (ge2.k3Y C L Dn):=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
   rw[Module.finrank_fin_fun] at hle1 ⊢
   exact le_antisymm hle1 hrr_le
  exact(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hφ_inj
 obtain⟨c,hc⟩:=hφ_surj ⟨f,hf⟩
 refine⟨∑k:Fin (n+1),Polynomial.monomial k.1 (c k), ?_⟩
 rw[map_sum]
 have hval: ∑k:Fin (n+1),algebraMap C L (c k)*tRes^k.1=f:=congr_arg Subtype.val hc
 rw[←hval]
 refine Finset.sum_congr rfl fun k _=> ?_
 rw[Polynomial.aeval_monomial]
private lemma lss{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L][IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  [ge2.k1z C L]
  (v0:ge2.Place C L)(tRes:L)(htRes_ne0:tRes≠0)
  (ht_nc:tRes∉Set.range (algebraMap C L))
  (hord_v0:ge2.Place.ord C L v0 tRes= -1)
  (hord_ne_v0:∀v:ge2.Place C L,v≠v0 →
   0≤ge2.Place.ord C L v tRes ∧
   ∃c:C,1≤ge2.Place.ord C L v (tRes-algebraMap C L c))
  (y:L):
  ∃p q:C[X],Polynomial.aeval tRes q≠0∧y=Polynomial.aeval tRes p/Polynomial.aeval tRes q:=by
 by_cases hy0:y=0
 · exact⟨0,1,by simp,by simp[hy0]⟩
 let Sp:=(ge2.k3D C L y).support.filter (fun v=>v≠v0∧ge2.Place.ord C L v y<0)
 choose cv hcv using fun v:{v:ge2.Place C L // v≠v0}=>(hord_ne_v0 v.1 v.2).2
 let q:C[X]:= ∏v∈Sp.attach,
  (Polynomial.X-Polynomial.C (cv ⟨v.1,(Finset.mem_filter.mp v.2).2.1⟩)) ^
   (-ge2.Place.ord C L v.1 y).toNat
 let qL:L:=Polynomial.aeval tRes q
 have hqL_eq:qL= ∏v∈Sp.attach,
   (tRes-algebraMap C L (cv ⟨v.1,(Finset.mem_filter.mp v.2).2.1⟩)) ^
    (-ge2.Place.ord C L v.1 y).toNat:=by
  dsimp only[qL,q];rw[map_prod]
  refine Finset.prod_congr rfl fun v _=>by simp
 have hqL_ne0:qL≠0:=by
  rw[hqL_eq]
  exact Finset.prod_ne_zero_iff.mpr fun v _=>
   pow_ne_zero _ (fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩)
 let n:ℕ:=(-ge2.Place.ord C L v0 (qL*y)).toNat
 have hqy_mem:qL*y∈ge2.k3Y C L (Finsupp.single v0 (n:ℤ)):=by
  intro v
  have hqy0:qL*y≠0:=mul_ne_zero hqL_ne0 hy0
  rw[ge2.Place.ggk C L v hqy0]
  refine WithZero.exp_le_exp.mpr ?_
  by_cases hv0:v=v0
  · subst hv0;rw[Finsupp.single_eq_same];dsimp only[n];omega
  · rw[Finsupp.single_eq_of_ne hv0,neg_le,neg_zero,ge2.Place.ord_mul C L v hqL_ne0 hy0]
    have hord_fac_nn:∀w:{x // x∈Sp},
      0≤ge2.Place.ord C L v
       ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
        (-ge2.Place.ord C L w.1 y).toNat):=fun w=>by
     have hne_w:tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)≠0:=
      fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩
     rw[lgU v hne_w]
     refine mul_nonneg (Nat.cast_nonneg _) ?_
     have hval_le:ge2.Place.val C L v
       (tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩))≤1:=by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw[ge2.Place.ggk C L v htRes_ne0]
        exact WithZero.exp_le_exp.mpr (by have:=(hord_ne_v0 v hv0).1;omega)
      · by_cases hcw:cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩=0
        · simp[hcw]
        · rw[ge2.Place.k4h C L v hcw]
     rw[ge2.Place.ggk C L v hne_w] at hval_le
     have:=WithZero.exp_le_exp.mp hval_le;omega
    have hord_qL:ge2.Place.ord C L v qL =
      ∑w∈Sp.attach,ge2.Place.ord C L v
       ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
        (-ge2.Place.ord C L w.1 y).toNat):=by
     rw[hqL_eq]
     have hprod:∀(T:Finset {x // x∈Sp}) (g:{x // x∈Sp}→ L),
       (∀w∈T,g w≠0) →
       ge2.Place.ord C L v (∏w∈T,g w)= ∑w∈T,ge2.Place.ord C L v (g w):=by
      intro T g hg
      induction T using Finset.induction_on with
      | empty=>simp[ge2.Place.ord_one]
      | insert w T hwT ih=>
       rw[Finset.prod_insert hwT,Finset.sum_insert hwT,
        ge2.Place.ord_mul C L v (hg w (Finset.mem_insert_self _ _))
         (Finset.prod_ne_zero_iff.mpr fun w' hw'=>hg w' (Finset.mem_insert_of_mem hw')),
        ih fun w' hw'=>hg w' (Finset.mem_insert_of_mem hw')]
     exact hprod Sp.attach _ fun w _=>
      pow_ne_zero _ (fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩)
    rw[hord_qL]
    by_cases hneg:ge2.Place.ord C L v y<0
    · have hv_mem:v∈Sp:=Finset.mem_filter.mpr
       ⟨Finsupp.mem_support_iff.mpr (by rw[ge2.k3E C L hy0 v];omega),hv0,hneg⟩
      let gTerm:{x // x∈Sp}→ℤ:=fun w=>
       ge2.Place.ord C L v
        ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
         (-ge2.Place.ord C L w.1 y).toNat)
      have hterm_ge: -ge2.Place.ord C L v y≤gTerm ⟨v,hv_mem⟩:=by
       dsimp only[gTerm]
       have hne_w:tRes-algebraMap C L (cv ⟨v,hv0⟩)≠0:=
        fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩
       rw[lgU v hne_w]
       have hge1:=hcv ⟨v,hv0⟩
       have htoNat:((-ge2.Place.ord C L v y).toNat:ℤ)= -ge2.Place.ord C L v y:=
        Int.toNat_of_nonneg (by omega)
       rw[htoNat];nlinarith
      have hsum_ge:gTerm ⟨v,hv_mem⟩≤ ∑w∈Sp.attach,gTerm w:=
       Finset.single_le_sum (fun w _=>hord_fac_nn w) (Finset.mem_attach Sp ⟨v,hv_mem⟩)
      change 0≤(∑w∈Sp.attach,gTerm w)+ge2.Place.ord C L v y
      omega
    · have hsum_nn:0≤ ∑w∈Sp.attach,ge2.Place.ord C L v
        ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
         (-ge2.Place.ord C L w.1 y).toNat):=
       Finset.sum_nonneg fun w _=>hord_fac_nn w
      omega
 obtain⟨p,hp⟩:=ltD v0 tRes htRes_ne0 hord_v0 (fun v hv=>(hord_ne_v0 v hv).1) n (qL*y) hqy_mem
 exact⟨p,q,hqL_ne0,eq_div_of_mul_eq hqL_ne0 (by rw[mul_comm,hp])⟩
theorem ltC(D:lsh S E S' H'):
  let Kt:IntermediateField C K:=IntermediateField.adjoin C ({D.t}:Set K)
  (IsLocalRing.residue E.1 ⟨D.t,D.ltG⟩∉Set.range (algebraMap C (IsLocalRing.ResidueField E.1))) ∧
  (∀z:E.1, ∃(c:Kt)(hc:c.1∈E.1),z-⟨c.1,hc⟩∈Ideal.span ({⟨D.u,D.ltK⟩}:Set E.1)):=by
 intro Kt
 let L:=IsLocalRing.ResidueField E.1
 let tRes:L:=IsLocalRing.residue E.1 ⟨D.t,D.ltG⟩
 obtain⟨ψ,hfinL,hsepL⟩:=lcD.lcK S E
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap C (RatFunc C) c);exact(ψ.commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap C[X] (RatFunc C) (Polynomial.C c))
  exact(ψ.commutes c).symm
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
  exact(ψ.commutes c).symm
 have:FiniteDimensional (RatFunc C) L:=hfinL
 have:Algebra.IsSeparable (RatFunc C) L:=hsepL
 have:ge2.k1z C L:=ge2.k1z.of_isAlgClosed C L
 obtain⟨e,_,he_len⟩:=lcD.lc4 S E D.lsL
 let v0:ge2.Place C L:=e ⟨D.P_u,D.lsU⟩
 have htRes_ne0:tRes≠0:=fun h0=>by
  have hpos:0<S.k7P E D.t:=
   (k67 E.1 (div_ne_zero D.ltU D.ltN)).mpr
    ⟨D.ltG,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
  rw[D.lty] at hpos;omega
 have hord_v0:ge2.Place.ord C L v0 tRes= -1:=by
  obtain⟨htInv_mem,hlen1⟩:=D.ltE
  have htInv_ne0:(⟨D.t⁻¹,htInv_mem⟩:D.P_u.1)≠0:=
   fun h0=>inv_ne_zero (div_ne_zero D.ltU D.ltN) (congr_arg Subtype.val h0)
  have htInv_ordE:S.k7P E D.t⁻¹=0:=by rw[lcj S E D.t,D.lty,neg_zero]
  have hord_inv:=he_len ⟨D.P_u,D.lsU⟩ ⟨D.t⁻¹,htInv_mem⟩ htInv_ne0 htInv_ordE
  rw[hlen1] at hord_inv
  have hres_inv:IsLocalRing.residue E.1 ⟨D.t⁻¹,D.lsU htInv_mem⟩=tRes⁻¹:=by
   apply mul_left_cancel₀ htRes_ne0
   rw[mul_inv_cancel₀ htRes_ne0, ←map_mul]
   have h1:(⟨D.t,D.ltG⟩:E.1)*⟨D.t⁻¹,D.lsU htInv_mem⟩=1:=
    Subtype.ext (mul_inv_cancel₀ (div_ne_zero D.ltU D.ltN))
   rw[h1,map_one]
  rw[hres_inv,ge2.Place.ord_inv C L v0 htRes_ne0] at hord_inv
  omega
 have ht_nc:tRes∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hc0:c≠0:=fun h0=>htRes_ne0 (by rw[←hc,h0,map_zero])
  have hval1:ge2.Place.val C L v0 tRes=1:=by
   rw[←hc];exact ge2.Place.k4h C L v0 hc0
  have hval_exp:=ge2.Place.ggk C L v0 htRes_ne0
  rw[hval1,hord_v0] at hval_exp
  have:(0:ℤ)= -(-1:ℤ):=WithZero.exp_injective (by simpa using hval_exp)
  omega
 have hord_ne_v0:∀v:ge2.Place C L,v≠v0 →
   0≤ge2.Place.ord C L v tRes ∧
   ∃c:C,1≤ge2.Place.ord C L v (tRes-algebraMap C L c):=by
  intro v hne
  let P:=e.symm v
  have hPv:e P=v:=e.apply_symm_apply v
  have hPne:P.1≠D.P_u:=fun hEq=>hne (by rw[←hPv];exact congr_arg e (Subtype.ext hEq))
  have htP:D.t∈P.1.1:=D.ltH P.2 hPne
  have hord_nn:0≤ge2.Place.ord C L v tRes:=by
   rw[←hPv, ←he_len P ⟨D.t,htP⟩ (fun h0=>(div_ne_zero D.ltU D.ltN) (congr_arg Subtype.val h0)) D.lty]
   exact Nat.cast_nonneg _
  let c:C:=P.1.ev ⟨D.t,htP⟩
  refine⟨hord_nn,c, ?_⟩
  have hsub_mP:(⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c∈maximalIdeal P.1.1:=
   P.1.k72 ⟨D.t,htP⟩
  have hsub_ne0:D.t-algebraMap C K c≠0:=fun h0=>ht_nc ⟨c,by
   have h1:(⟨D.t,D.ltG⟩:E.1)=algebraMap C E.1 c:=Subtype.ext (sub_eq_zero.mp h0)
   change algebraMap C L c=IsLocalRing.residue E.1 ⟨D.t,D.ltG⟩
   rw[h1];rfl⟩
  have hsub_ordE:S.k7P E (D.t-algebraMap C K c)=0:=by
   have hnn:0≤S.k7P E (D.t-algebraMap C K c):=
    (lpy S E hsub_ne0).mpr (E.1.sub_mem D.ltG (E.1.algebraMap_mem c))
   by_contra hne0
   have hpos:0<S.k7P E (D.t-algebraMap C K c):=by omega
   have hres0:IsLocalRing.residue E.1 ⟨D.t-algebraMap C K c,E.1.sub_mem D.ltG (E.1.algebraMap_mem c)⟩=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((k67 E.1 hsub_ne0).mp hpos).2
   have heq:IsLocalRing.residue E.1 ⟨D.t-algebraMap C K c,E.1.sub_mem D.ltG (E.1.algebraMap_mem c)⟩ =
     tRes-algebraMap C L c:=by
    have h2:(⟨D.t-algebraMap C K c,E.1.sub_mem D.ltG (E.1.algebraMap_mem c)⟩:E.1) =
      ⟨D.t,D.ltG⟩-algebraMap C E.1 c:=rfl
    rw[h2,map_sub];rfl
   rw[heq] at hres0
   exact ht_nc ⟨c,(sub_eq_zero.mp hres0).symm⟩
  have hlen_pos:1≤k4t.k4H P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (kZy S P.1 E):=by
   by_contra hlt
   have hlen0:k4t.k4H P.1.1
     (⟨D.t,htP⟩-algebraMap C P.1.1 c) (kZy S P.1 E)=0:=by omega
   let I:Ideal P.1.1:=Ideal.span ({(⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c,kZy S P.1 E}:Set P.1.1)
   have hI_le:I≤ maximalIdeal P.1.1:=by
    rw[Ideal.span_le];rintro x (rfl | rfl)
    · exact hsub_mP
    · exact(IsLocalRing.mem_maximalIdeal _).mpr fun hu=>by
       have hord:=k8G S P.1 E P.2
       have hinv_E:((kZy S P.1 E).1)⁻¹∈E.1:=by
        obtain⟨w,hw⟩:=hu
        have h1:=congr_arg Subtype.val w.mul_inv
        have h2:w.1.1=(kZy S P.1 E).1:=congr_arg Subtype.val hw
        have heq:((kZy S P.1 E).1)⁻¹=(w⁻¹:P.1.1ˣ).1.1:=by
         apply mul_left_cancel₀ (k8A S P.1 E)
         rw[mul_inv_cancel₀ (k8A S P.1 E), ←h2];exact h1.symm
        rw[heq];exact P.2 (w⁻¹:P.1.1ˣ).1.2
       have hord_neg:0≤S.k7P E ((kZy S P.1 E).1)⁻¹:=
        (lpy S E (inv_ne_zero (k8A S P.1 E))).mpr hinv_E
       rw[lcj S E (kZy S P.1 E).1,hord] at hord_neg;omega
   have hnt:Nontrivial (P.1.1 ⧸ I):=
    Ideal.Quotient.nontrivial_iff.mpr fun htop=>
     (maximalIdeal.isMaximal P.1.1).ne_top (top_le_iff.mp (htop ▸ hI_le))
   have hpos_len:0<Module.length P.1.1 (P.1.1 ⧸ I):=Module.length_pos_iff.mpr hnt
   have hfin:Module.length P.1.1 (P.1.1 ⧸ I)≠ ⊤ :=
    k4t.k4G
     (fun h0=>hsub_ne0 (congr_arg Subtype.val h0))
     (lsp S E P.2 (fun h0=>hsub_ne0 (congr_arg Subtype.val h0)) hsub_ordE)
   have:(Module.length P.1.1 (P.1.1 ⧸ I)).toNat≠0:=fun h0=>
    (ne_of_gt hpos_len) ((ENat.toNat_eq_zero.mp h0).resolve_right hfin)
   exact this hlen0
  have hord_eq:=he_len P (⟨D.t,htP⟩-algebraMap C P.1.1 c)
   (fun h0=>hsub_ne0 (congr_arg Subtype.val h0)) hsub_ordE
  have hres_sub:IsLocalRing.residue E.1
    ⟨((⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c).1,
     P.2 ((⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c).2⟩ =
    tRes-algebraMap C L c:=by
   have h1:(⟨((⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c).1,
     P.2 ((⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c).2⟩:E.1) =
     ⟨D.t,D.ltG⟩-algebraMap C E.1 c:=rfl
   rw[h1,map_sub];rfl
  rw[hPv,hres_sub] at hord_eq
  have hle_int:(1:ℤ)≤(k4t.k4H P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (kZy S P.1 E):ℤ):=by exact_mod_cast hlen_pos
  change (k4t.k4H P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (kZy S P.1 E):ℤ) =
    ge2.Place.ord C L v (tRes-algebraMap C L c) at hord_eq
  omega
 refine⟨ht_nc,fun z=> ?_⟩
 let y:L:=IsLocalRing.residue E.1 z
 obtain⟨p,q,hqL_ne0,hy_eq⟩:=
  lss v0 tRes htRes_ne0 ht_nc hord_v0 hord_ne_v0 y
 have hpoly_Kt:∀g:C[X],Polynomial.aeval D.t g∈Kt:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact Kt.add_mem ha hb
  | monomial k c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   exact Kt.mul_mem (Kt.algebraMap_mem c) (pow_mem (IntermediateField.subset_adjoin C ({D.t}:Set K) rfl) k)
 have hpoly_E:∀g:C[X],Polynomial.aeval D.t g∈E.1:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact E.1.add_mem ha hb
  | monomial k c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   exact E.1.mul_mem (E.1.algebraMap_mem c) (E.1.pow_mem D.ltG k)
 have hpoly_res:∀g:C[X],
   IsLocalRing.residue E.1 ⟨Polynomial.aeval D.t g,hpoly_E g⟩=Polynomial.aeval tRes g:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>
   have h1:(⟨Polynomial.aeval D.t (a+b),hpoly_E (a+b)⟩:E.1) =
     ⟨Polynomial.aeval D.t a,hpoly_E a⟩+⟨Polynomial.aeval D.t b,hpoly_E b⟩:=Subtype.ext (map_add _ a b)
   rw[h1,map_add,map_add,ha,hb]
  | monomial k c=>
   have h1:(⟨Polynomial.aeval D.t (Polynomial.monomial k c),hpoly_E (Polynomial.monomial k c)⟩:E.1) =
     algebraMap C E.1 c*⟨D.t,D.ltG⟩^k:=Subtype.ext (by
    change Polynomial.aeval D.t (Polynomial.monomial k c)=algebraMap C K c*D.t^k
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X])
   rw[h1,map_mul,map_pow, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X];rfl
 have hqK_unitE:IsUnit (⟨Polynomial.aeval D.t q,hpoly_E q⟩:E.1):=
  IsLocalRing.notMem_maximalIdeal.mp fun hm=>hqL_ne0 (hpoly_res q ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
 have hqK_ne0:Polynomial.aeval D.t q≠0:=fun h0=>
  not_isUnit_zero (Subtype.ext (show(⟨Polynomial.aeval D.t q,hpoly_E q⟩:E.1).1=(0:E.1).1 from h0) ▸ hqK_unitE)
 obtain⟨w,hw⟩:=hqK_unitE
 have hwinv:(w⁻¹:E.1ˣ).1.1=(Polynomial.aeval D.t q)⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=Polynomial.aeval D.t q:=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hqK_ne0;rw[mul_inv_cancel₀ hqK_ne0, ←h2];exact h1
 have hdiv_memE:Polynomial.aeval D.t p/Polynomial.aeval D.t q∈E.1:=by
  rw[div_eq_mul_inv, ←hwinv];exact E.1.mul_mem (hpoly_E p) (w⁻¹:E.1ˣ).1.2
 have hres_c:IsLocalRing.residue E.1 ⟨Polynomial.aeval D.t p/Polynomial.aeval D.t q,hdiv_memE⟩=y:=by
  apply mul_left_cancel₀ hqL_ne0
  rw[←hpoly_res q, ←map_mul]
  have hmul:(⟨Polynomial.aeval D.t q,hpoly_E q⟩:E.1) *
    ⟨Polynomial.aeval D.t p/Polynomial.aeval D.t q,hdiv_memE⟩ =
    ⟨Polynomial.aeval D.t p,hpoly_E p⟩:=Subtype.ext (mul_div_cancel₀ _ hqK_ne0)
  rw[hmul,hpoly_res p,hpoly_res q,hy_eq,mul_div_cancel₀ _ hqL_ne0]
 refine⟨⟨Polynomial.aeval D.t p/Polynomial.aeval D.t q,Kt.div_mem (hpoly_Kt p) (hpoly_Kt q)⟩,hdiv_memE, ?_⟩
 have hsub_mE:z-⟨Polynomial.aeval D.t p/Polynomial.aeval D.t q,hdiv_memE⟩∈maximalIdeal E.1:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem]
  change IsLocalRing.residue E.1 (z-⟨Polynomial.aeval D.t p/Polynomial.aeval D.t q,hdiv_memE⟩)=0
  rw[map_sub,hres_c,sub_self]
 have hmax_E:maximalIdeal E.1=Ideal.span ({⟨D.u,D.ltK⟩}:Set E.1):=by
  have hu_ne:(⟨D.u,D.ltK⟩:E.1)≠0:=fun h0=>D.ltN (congr_arg Subtype.val h0)
  have hu_nat:k6R (⟨D.u,D.ltK⟩:E.1)=1:=by
   have h1:k6Q E.1 D.u=(k6R (⟨D.u,D.ltK⟩:E.1):ℤ):=k65 E.1 hu_ne
   have h2:k6Q E.1 D.u=1:=D.ltz
   omega
  obtain⟨wu,hwu⟩:=k6X hu_ne
  rw[hu_nat,pow_one] at hwu
  apply le_antisymm
  · intro x hx
    rw[Ideal.mem_span_singleton]
    by_cases hx0:x=0
    · subst hx0;exact dvd_zero _
    · let m:=k6R x
      have hx_pos:0< m:=(k6W hx0).mpr hx
      obtain⟨wx,hwx⟩:=k6X hx0
      change x=(wx:E.1)*(IsDiscreteValuationRing.exists_irreducible E.1).choose^m at hwx
      refine⟨(wx:E.1)*(wu⁻¹:E.1ˣ).1 *
       (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1), ?_⟩
      rw[hwx,hwu]
      have hpow:(IsDiscreteValuationRing.exists_irreducible E.1).choose^m =
        (IsDiscreteValuationRing.exists_irreducible E.1).choose *
         (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1):=by
       conv_lhs=>rw[show m=(m-1)+1 from by omega,pow_succ]
       ring
      rw[hpow]
      calc (wx:E.1)*((IsDiscreteValuationRing.exists_irreducible E.1).choose *
         (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1))
        = (wx:E.1)*(1*(IsDiscreteValuationRing.exists_irreducible E.1).choose) *
         (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1):=by ring
       _=(wx:E.1)*(((wu:E.1)*(wu⁻¹:E.1ˣ).1) *
         (IsDiscreteValuationRing.exists_irreducible E.1).choose) *
         (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1):=by
         rw[Units.mul_inv]
       _=(wu:E.1)*(IsDiscreteValuationRing.exists_irreducible E.1).choose *
         ((wx:E.1)*(wu⁻¹:E.1ˣ).1 *
          (IsDiscreteValuationRing.exists_irreducible E.1).choose^(m-1)):=by ring
  · rw[Ideal.span_singleton_le_iff_mem]
    exact(k6W hu_ne).mp (by omega)
 exact hmax_E ▸ hsub_mE
end lsh
end ContractedData
section BlowupNorm
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
lemma lsq{V₁ V₂:Subalgebra C K}
  [IsDiscreteValuationRing V₁][IsFractionRing V₁ K]
  [IsDiscreteValuationRing V₂][IsFractionRing V₂ K]
  (hdom:ProjModel.k6G V₁ V₂):V₁=V₂:=by
 apply le_antisymm hdom.1
 intro x hx2
 by_contra hx1
 have hx0:x≠0:=fun h0=>hx1 (h0 ▸ V₁.zero_mem)
 have hord_neg:k6Q V₁ x<0:=by
  by_contra hge
  exact hx1 ((k64 V₁ hx0).mp (not_lt.mp hge))
 have hinv_pos:0<k6Q V₁ x⁻¹:=by rw[k62 V₁ x];omega
 have hinv_m1:=(k67 V₁ (inv_ne_zero hx0)).mp hinv_pos
 have hinv_m2:(⟨x⁻¹,hdom.1 hinv_m1.1⟩:V₂)∈maximalIdeal V₂:=
  hdom.2 ⟨x⁻¹,hinv_m1.1⟩ hinv_m1.2
 have h1_m2:(1:V₂)∈maximalIdeal V₂:=by
  have hprod:(1:V₂)=⟨x,hx2⟩*⟨x⁻¹,hdom.1 hinv_m1.1⟩:=
   Subtype.ext (mul_inv_cancel₀ hx0).symm
  rw[hprod]
  exact(maximalIdeal V₂).mul_mem_left _ hinv_m2
 exact(maximalIdeal.isMaximal V₂).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m2 isUnit_one)
structure lse(S:k6J C K) (E:S.toProjModel.gfg)
  (S':ProjModel C K)(H':S.Div)(D:lsh S E S' H') where
 R0:Subalgebra C K
 hR0:R0=S'.k6K 0
 A0:Subalgebra C K
 hA0:A0=Algebra.adjoin C ({D.u,D.v}:Set K)
 lsw:A0≤R0
 k5r:AlgebraicIndependent C ![D.u,D.v]
 m0:Ideal A0
 ltm:m0=Ideal.span ({⟨D.u,hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
  ⟨D.v,hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set A0)
 ltn:m0.IsMaximal
 lrM:Subalgebra C K
 lsx:lrM= @k7A C K _ _ _ A0 m0 ltn.isPrime
 lsA:k4s lrM
 bd:lrN S E D.u D.v lrM
 lsM:FiniteDimensional bd.K0 K
 ls7:Algebra.IsSeparable bd.K0 K
 lsY:R0≤E.1
 qE:Ideal R0
 lto:qE=(maximalIdeal E.1).comap (Subalgebra.inclusion lsY).toRingHom
 ltp:qE.IsMaximal
 lsj:Subalgebra C K
 lsR:lsj= @k7A C K _ _ _ R0 qE ltp.isPrime
 lsy:lrM≤lsj
 lsS:lsj≤E.1
 lsl:Subalgebra C K
 ls3:∀x:K,x∈lsl↔IsIntegral lrM x
 lsz:lrM≤lsl
 lsZ:R0≤lsl
 ls5:lsl≤E.1
 ls6:IsNoetherianRing lsl
 ls2:IsIntegrallyClosed lsl
 r:ℕ
 b:Fin r→lsl
 lar:∀x:lsl, ∃c:Fin r→lrM,x.1= ∑i,(c i).1*(b i).1
 ltk:∀c:Fin r→ bd.K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0
 ltl:∀x:K, ∃c:Fin r→ bd.K0,x= ∑i,(c i).1*(b i).1
 M1:Ideal lsl
 lsN:M1=(maximalIdeal E.1).comap (Subalgebra.inclusion ls5).toRingHom
 lsO:M1.IsMaximal
 R1:Subalgebra C K
 hR1:R1= @k7A C K _ _ _ lsl M1 lsO.isPrime
 lsT:lsj≤R1
 ls1:R1≤E.1
 C0:Subalgebra C K
 lsI:∀x:K,x∈C0↔ ∃c:Fin r→ bd.V0,x= ∑i,(c i).1*(b i).1
 ls9:bd.V0≤C0
 ls4:lsl≤C0
 lsK:C0≤E.1
 B0:Subalgebra C K
 lsD:∀x:K,x∈B0↔IsIntegral bd.V0 x
 ls8:bd.V0≤B0
 lsJ:C0≤B0
 lsF:B0≤E.1
 lsB:IsDedekindDomain B0
 lsC:∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→ bd.V0,x.1= ∑g:S_gen,(c g).1*g.1.1
 wE:Ideal B0
 ltq:wE=(maximalIdeal E.1).comap (Subalgebra.inclusion lsF).toRingHom
 lts:wE≠ ⊥
 ltr:wE.IsMaximal
 N1:Ideal C0
 lsP:N1=(maximalIdeal E.1).comap (Subalgebra.inclusion lsK).toRingHom
 lsQ:N1.IsMaximal
 C01:Subalgebra C K
 lsG:C01= @k7A C K _ _ _ C0 N1 lsQ.isPrime
 lsH:C01≤E.1
private lemma ltx
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  {S':ProjModel C K}{H':S.Div}(D:lsh S E S' H'):
  let K0:IntermediateField C K:=IntermediateField.adjoin C ({D.u,D.v}:Set K)
  FiniteDimensional K0 K∧Algebra.IsSeparable K0 K:=by
 intro K0
 let R0:Subalgebra C K:=S'.k6K 0
 let A0:Subalgebra C K:=Algebra.adjoin C ({D.u,D.v}:Set K)
 have hR0_int:∀x∈R0,IsIntegral A0 x:=
  lr8 S S' H' D.lr4 D.lr3
 have lsM:FiniteDimensional K0 K:=by
  let gen:Fin (S'.k7N+1)→K:=fun i=>S'.coords i/S'.coords 0
  have hK_eq:IntermediateField.adjoin K0 (Set.range gen)= ⊤ := by
   rw[eq_top_iff];intro x _
   have hfrac_R0:IsFractionRing R0 K:=S'.k6M 0
   obtain⟨⟨a,b⟩,hab⟩:=IsLocalization.surj (nonZeroDivisors R0) x
   have hb0:b.1.1≠0:=Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero b.2)
   have hx_eq:x=a.1/b.1.1:=eq_div_of_mul_eq hb0 hab
   have hR0_le:R0.toSubring≤(IntermediateField.adjoin K0 (Set.range gen)).toSubring:=by
    intro y hy
    refine Algebra.adjoin_induction ?_ (fun c=>IntermediateField.algebraMap_mem _ (algebraMap C K0 c))
     (fun _ _ _ _ h1 h2=>add_mem h1 h2) (fun _ _ _ _ h1 h2=>mul_mem h1 h2) hy
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin K0 (Set.range gen) ⟨i,rfl⟩
   rw[hx_eq]
   exact IntermediateField.div_mem _ (hR0_le a.2) (hR0_le b.1.2)
  have hA0_le_K0:A0.toSubring≤K0.toSubring:=fun y hy=>by
   refine Algebra.adjoin_induction ?_ (fun c=>K0.algebraMap_mem c)
    (fun _ _ _ _ h1 h2=>add_mem h1 h2) (fun _ _ _ _ h1 h2=>mul_mem h1 h2) hy
   rintro z (rfl | hz)
   · exact IntermediateField.subset_adjoin C _ (Set.mem_insert D.u {D.v})
   · rw[Set.mem_singleton_iff.mp hz]
     exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
  have halg:∀y∈Set.range gen,IsIntegral K0 y:=by
   rintro _ ⟨i,rfl⟩
   obtain⟨p,hp_mon,hp_ev⟩:=hR0_int (gen i) (S'.k7X i 0)
   refine⟨p.map (Subring.inclusion hA0_le_K0),hp_mon.map _, ?_⟩
   rw[Polynomial.eval₂_map];exact hp_ev
  have:Finite (Set.range gen):=(Set.finite_range gen).to_subtype
  have hfd_adj:FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range gen)):=
   IntermediateField.finiteDimensional_adjoin (K:=K0) (L:=K) halg
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hK_eq).trans IntermediateField.topEquiv).toLinearEquiv
 have ls7:Algebra.IsSeparable K0 K:=by
  have hu1_Pv:=D.lte D.P_v D.lsW D.lsV.symm
  have hu0_Pv:=D.ltd D.P_v D.lsW
  obtain⟨w1,hw1⟩:=hu1_Pv
  obtain⟨w0,hw0⟩:=hu0_Pv
  have hs0_ne0:S'.coords 0/lqr S D.P_v H'≠0:=
   div_ne_zero (S'.k6P 0) (lqs S D.P_v H')
  have hw0_inv:(w0⁻¹:D.P_v.1ˣ).1.1=(S'.coords 0/lqr S D.P_v H')⁻¹:=by
   have h1:=congr_arg Subtype.val w0.mul_inv
   have h2:w0.1.1=S'.coords 0/lqr S D.P_v H':=congr_arg Subtype.val hw0
   apply mul_left_cancel₀ hs0_ne0;rw[mul_inv_cancel₀ hs0_ne0, ←h2];exact h1
  have hu_eq_Pv:D.u=(w1:D.P_v.1).1*(w0⁻¹:D.P_v.1ˣ).1.1*(kZy S D.P_v E).1:=by
   have hw1v:(w1:D.P_v.1).1=S'.coords 1/(lqr S D.P_v H'*(kZy S D.P_v E).1):=
    congr_arg Subtype.val hw1
   rw[hw1v,hw0_inv];unfold lsh.u
   field_simp [lqs S D.P_v H',k8A S D.P_v E,S'.k6P 0]
  have hu_mem_Pv:D.u∈D.P_v.1:=
   hu_eq_Pv ▸ D.P_v.1.mul_mem (D.P_v.1.mul_mem (w1:D.P_v.1).2 (w0⁻¹:D.P_v.1ˣ).1.2) (kZy S D.P_v E).2
  have hu_span_Pv:Ideal.span ({⟨D.u,hu_mem_Pv⟩}:Set D.P_v.1)=Ideal.span ({kZy S D.P_v E}:Set D.P_v.1):=by
   have hprod:(⟨D.u,hu_mem_Pv⟩:D.P_v.1)=((w1*w0⁻¹:D.P_v.1ˣ):D.P_v.1)*kZy S D.P_v E:=
    Subtype.ext hu_eq_Pv
   rw[hprod]
   exact Ideal.span_singleton_mul_left_unit (w1*w0⁻¹).isUnit _
  have ht_mem_Pv:D.v/D.u∈D.P_v.1:=D.ltH D.lsW D.lsV.symm
  have hlen1_Pv:k4t.k4H D.P_v.1 ⟨D.v/D.u,ht_mem_Pv⟩ (kZy S D.P_v E)=1:=by
   have hs1_ne0:S'.coords 1/(lqr S D.P_v H'*(kZy S D.P_v E).1)≠0:=
    div_ne_zero (S'.k6P 1) (mul_ne_zero (lqs S D.P_v H') (k8A S D.P_v E))
   have hw1_inv:(w1⁻¹:D.P_v.1ˣ).1.1=(S'.coords 1/(lqr S D.P_v H'*(kZy S D.P_v E).1))⁻¹:=by
    have h1:=congr_arg Subtype.val w1.mul_inv
    have h2:w1.1.1=S'.coords 1/(lqr S D.P_v H'*(kZy S D.P_v E).1):=congr_arg Subtype.val hw1
    apply mul_left_cancel₀ hs1_ne0;rw[mul_inv_cancel₀ hs1_ne0, ←h2];exact h1
   let f2:D.P_v.1:=⟨S'.coords 2/(lqr S D.P_v H'*(kZy S D.P_v E).1),D.ltj D.P_v D.lsW⟩
   have ht_eq:(⟨D.v/D.u,ht_mem_Pv⟩:D.P_v.1)=f2*(w1⁻¹:D.P_v.1ˣ).1:=Subtype.ext (by
    change D.v/D.u=(S'.coords 2/(lqr S D.P_v H'*(kZy S D.P_v E).1))*(w1⁻¹:D.P_v.1ˣ).1.1
    rw[hw1_inv];unfold lsh.v lsh.u
    field_simp [lqs S D.P_v H',k8A S D.P_v E,S'.k6P 0,S'.k6P 1])
   rw[ht_eq]
   have hf2_ne0:f2≠0:=fun h0=>
    div_ne_zero (S'.k6P 2)
     (mul_ne_zero (lqs S D.P_v H') (k8A S D.P_v E))
     (congr_arg Subtype.val h0)
   have hf2_ord:S.k7P E f2.1=0:=by
    change S.k7P E (S'.coords 2/(lqr S D.P_v H'*(kZy S D.P_v E).1))=0
    rw[gfo.lci S E (S'.k6P 2)
     (mul_ne_zero (lqs S D.P_v H') (k8A S D.P_v E)),
     lco S E (lqs S D.P_v H') (k8A S D.P_v E),
     lqz S D.P_v H' E D.lsW,k8G S D.P_v E D.lsW,D.lsv];omega
   have hcop_f2:=lsh.lsp S E D.lsW hf2_ne0 hf2_ord
   have hcop_w1:∀(p:Ideal D.P_v.1) [p.IsPrime],p.height=1 →
     ¬ ((w1⁻¹:D.P_v.1ˣ).1∈p∧kZy S D.P_v E∈p):=
    fun p hp _ ⟨hm,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hm (w1⁻¹:D.P_v.1ˣ).isUnit)
   rw[k4t.k4J hf2_ne0 (w1⁻¹:D.P_v.1ˣ).ne_zero (k8x S D.P_v E)
    hcop_f2 hcop_w1,k4t.k4L D.P_v.1 (w1⁻¹:D.P_v.1ˣ).isUnit,add_zero]
   exact D.lti
  have hjac:gfo.jac (C:=C) D.u D.v≠0:=
   lsb S E D.ltN hu_mem_Pv ht_mem_Pv hu_span_Pv hlen1_Pv
  have huK0:D.u∈K0:=IntermediateField.subset_adjoin C _ (Set.mem_insert D.u {D.v})
  have hvK0:D.v∈K0:=IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
  exact lr9 hjac K0 huK0 hvK0
 exact⟨lsM,ls7⟩
omit [IsAlgClosed C] in
private lemma ltw
  {u v:K}{A0 lrM:Subalgebra C K}{m0:Ideal A0} [m0.IsPrime]
  (hA0:A0=Algebra.adjoin C ({u,v}:Set K))
  (lsx:lrM=k7A A0 m0)
  (lsA:k4s lrM)
  (K0:IntermediateField C K)(hK0:K0=IntermediateField.adjoin C ({u,v}:Set K))
  (hAloc_le_K0:lrM.toSubring≤K0.toSubring)
  [FiniteDimensional K0 K][Algebra.IsSeparable K0 K]:
  let lsl:Subalgebra C K:=(integralClosure lrM K).restrictScalars C
  IsNoetherianRing lsl∧IsIntegrallyClosed lsl ∧
   ∃(r:ℕ) (b:Fin r→lsl),
    (∀x:lsl, ∃c:Fin r→lrM,x.1= ∑i,(c i).1*(b i).1) ∧
    (∀c:Fin r→K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0) ∧
    (∀x:K, ∃c:Fin r→K0,x= ∑i,(c i).1*(b i).1):=by
 intro lsl
 let:Algebra lrM K0:=(Subring.inclusion hAloc_le_K0).toAlgebra
 have:IsScalarTower lrM K0 K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsFractionRing lrM K0:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero hs
    (Subtype.ext (show s.1=0 from Subtype.ext_iff.mp h0))),
   fun x=> ?_,fun {a b} hab=>⟨1,by
    simp only[OneMemClass.coe_one,one_mul]
    exact Subtype.ext (congr_arg (fun z:K0=>z.1) hab)⟩⟩
  let F_frac:IntermediateField C K:=
   { carrier:={y:K | ∃p q:lrM,q≠0∧y=p.1/q.1}
     zero_mem':=⟨0,1,one_ne_zero,by simp⟩
     one_mem':=⟨1,1,one_ne_zero,by simp⟩
     add_mem':=by
      rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
      refine⟨p1*q2+p2*q1,q1*q2,mul_ne_zero hq1 hq2, ?_⟩
      simp only[Subalgebra.coe_add,Subalgebra.coe_mul]
      rw[div_add_div _ _ (Subtype.coe_ne_coe.mpr hq1) (Subtype.coe_ne_coe.mpr hq2)];ring
     mul_mem':=by
      rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
      exact⟨p1*p2,q1*q2,mul_ne_zero hq1 hq2,by simp only[Subalgebra.coe_mul];ring⟩
     inv_mem':=by
      rintro _ ⟨p,q,hq,rfl⟩
      by_cases hp:p=0
      · rw[hp];exact⟨0,1,one_ne_zero,by simp⟩
      · exact⟨q,p,hp,by rw[inv_div]⟩
     algebraMap_mem':=fun c=>⟨algebraMap C lrM c,1,one_ne_zero,by simp⟩ }
  have hK0_le:K0≤F_frac:=by
   rw[hK0];refine IntermediateField.adjoin_le_iff.mpr ?_
   rintro y (hy | hy)
   · rw[hy];exact⟨⟨u,lsx ▸ k7z A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert u {v}))⟩,1,one_ne_zero,by simp⟩
   · rw[Set.mem_singleton_iff.mp hy]
     exact⟨⟨v,lsx ▸ k7z A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v)))⟩,
      1,one_ne_zero,by simp⟩
  obtain⟨p,q,hq0,hxpq⟩:=hK0_le x.2
  refine⟨⟨p,⟨q,mem_nonZeroDivisors_of_ne_zero hq0⟩⟩,Subtype.ext ?_⟩
  change x.1*q.1=p.1
  rw[hxpq,div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hq0)]
 have:UniqueFactorizationMonoid lrM:=k4s.k4T
 have:IsIntegrallyClosed lrM:=inferInstance
 let R_norm_A:Subalgebra lrM K:=integralClosure lrM K
 have hRnorm_fin:Module.Finite lrM R_norm_A:=IsIntegralClosure.finite lrM K0 K R_norm_A
 have hRnorm_ic_A:IsIntegrallyClosed R_norm_A:=integralClosure.isIntegrallyClosedOfFiniteExtension K0
 have hRnorm_tf_A:Module.IsTorsionFree lrM R_norm_A:=IsIntegralClosure.isTorsionFree lrM K
 have hRnorm_free_A:Module.Free lrM R_norm_A:=
  k4s.k4y
 have hRnorm_noeth_A:IsNoetherianRing R_norm_A:=
  isNoetherian_of_tower lrM (inferInstance:IsNoetherian lrM R_norm_A)
 let ι:=Module.Free.ChooseBasisIndex lrM R_norm_A
 let:Fintype ι:=Fintype.ofFinite ι
 let r:ℕ:=Fintype.card ι
 let bas:Module.Basis (Fin r) lrM R_norm_A:=
  (Module.Free.chooseBasis lrM R_norm_A).reindex (Fintype.equivFin ι)
 let b:Fin r→lsl:=fun i=>⟨(bas i).1,(bas i).2⟩
 refine⟨hRnorm_noeth_A,hRnorm_ic_A,r,b, ?_, ?_, ?_⟩
 · intro x
   let xA:R_norm_A:=⟨x.1,x.2⟩
   refine⟨fun i=>bas.repr xA i, ?_⟩
   have hval:(Subalgebra.val R_norm_A) xA=(Subalgebra.val R_norm_A) (∑i:Fin r,bas.repr xA i•bas i):=
    congr_arg (Subalgebra.val R_norm_A) (bas.sum_repr xA).symm
   rw[map_sum] at hval
   exact hval
 · intro c hsum
   choose pair hpair_spec using fun i=>IsLocalization.surj (nonZeroDivisors lrM) (c i)
   let num:Fin r→lrM:=fun i=>(pair i).1
   let den:Fin r→nonZeroDivisors lrM:=fun i=>(pair i).2
   let d:lrM:= ∏i:Fin r,(den i).1
   have hd_ne0:d≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>nonZeroDivisors.ne_zero (den i).2
   let a:Fin r→lrM:=fun i=>num i * ∏j∈Finset.univ.erase i,(den j).1
   have ha_eq:∀i,d.1*(c i).1=(a i).1:=fun i=>by
    have hi:(c i).1*(den i).1.1=(num i).1:=congr_arg Subtype.val (hpair_spec i)
    have hd_split:d=(den i).1 * ∏j∈Finset.univ.erase i,(den j).1:=
     (Finset.mul_prod_erase Finset.univ (fun j=>(den j).1) (Finset.mem_univ i)).symm
    rw[hd_split];simp only[Subalgebra.coe_mul,a]
    calc ((den i).1.1*(∏j∈Finset.univ.erase i,(den j).1).1)*(c i).1
      = ((c i).1*(den i).1.1)*(∏j∈Finset.univ.erase i,(den j).1).1:=by ring
     _=(num i).1*(∏j∈Finset.univ.erase i,(den j).1).1:=by rw[hi]
   have hsumA: ∑i:Fin r,a i•bas i=0:=by
    apply Subtype.ext
    change (Subalgebra.val R_norm_A) (∑i:Fin r,a i•bas i)=0
    rw[map_sum]
    calc ∑i:Fin r,(a i).1*(b i).1
      = ∑i:Fin r,d.1*((c i).1*(b i).1):=
       Finset.sum_congr rfl fun i _=>by rw[←ha_eq i,mul_assoc]
     _=d.1 * ∑i:Fin r,(c i).1*(b i).1:=(Finset.mul_sum ..).symm
     _=0:=by rw[hsum,mul_zero]
   have ha0:∀i,a i=0:=Fintype.linearIndependent_iff.mp bas.linearIndependent a hsumA
   intro i;apply Subtype.ext
   have h1:=ha_eq i
   rw[ha0 i] at h1
   exact(mul_eq_zero.mp h1).resolve_left (Subtype.coe_ne_coe.mpr hd_ne0)
 · intro x
   have hint_K0:IsIntegral K0 x:=Algebra.IsIntegral.isIntegral x
   obtain⟨d,hd_int⟩:=IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors lrM) x hint_K0
   have hd0:d.1.1≠0:=Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero d.2)
   let xA:R_norm_A:=⟨d.1.1*x,hd_int⟩
   have ha:d.1.1*x= ∑i:Fin r,(bas.repr xA i).1*(b i).1:=by
    have hval:(Subalgebra.val R_norm_A) xA=(Subalgebra.val R_norm_A) (∑i:Fin r,bas.repr xA i•bas i):=
     congr_arg (Subalgebra.val R_norm_A) (bas.sum_repr xA).symm
    rw[map_sum] at hval
    exact hval
   refine⟨fun i=>⟨(bas.repr xA i).1/d.1.1,K0.div_mem (hAloc_le_K0 (bas.repr xA i).2) (hAloc_le_K0 d.1.2)⟩, ?_⟩
   apply mul_left_cancel₀ hd0
   rw[Finset.mul_sum];convert ha using 2 with i _
   field_simp [hd0]
omit [IsAlgClosed C] in
private lemma ltu
  {V0:Subalgebra C K} [IsDiscreteValuationRing V0]
  (K0:IntermediateField C K)(lr2:V0.toSubring≤K0.toSubring)
  (dIw:∀x:K0, ∃p q:V0,q≠0∧x.1=p.1/q.1)
  [FiniteDimensional K0 K][Algebra.IsSeparable K0 K]:
  let B0:Subalgebra C K:=(integralClosure V0 K).restrictScalars C
  IsDedekindDomain B0 ∧
   ∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→V0,x.1= ∑g:S_gen,(c g).1*g.1.1:=by
 let:Algebra V0 K0:=(Subring.inclusion lr2).toAlgebra
 have:IsScalarTower V0 K0 K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsFractionRing V0 K0:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero hs
    (Subtype.ext (show s.1=0 from Subtype.ext_iff.mp h0))),
   fun x=> ?_,fun {a b} hab=>⟨1,by
    simp only[OneMemClass.coe_one,one_mul]
    exact Subtype.ext (congr_arg (fun z:K0=>z.1) hab)⟩⟩
  obtain⟨p,q,hq0,hx⟩:=dIw x
  refine⟨⟨p,⟨q,mem_nonZeroDivisors_of_ne_zero hq0⟩⟩,Subtype.ext ?_⟩
  change x.1*q.1=p.1
  rw[hx,div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hq0)]
 let B0_V:Subalgebra V0 K:=integralClosure V0 K
 have hB0_ded_V:IsDedekindDomain B0_V:=IsIntegralClosure.isDedekindDomain V0 K0 K B0_V
 have hB0_fin_V:Module.Finite V0 B0_V:=IsIntegralClosure.finite V0 K0 K B0_V
 let B0:Subalgebra C K:=B0_V.restrictScalars C
 obtain⟨S_gen,hS_gen⟩:=Module.Finite.fg_top (R:=V0) (M:=B0_V)
 let emb:B0_V ↪ B0:=⟨fun g=>⟨g.1,g.2⟩,fun _ _ h=>Subtype.ext (congr_arg Subtype.val h)⟩
 refine⟨hB0_ded_V,S_gen.map emb,fun x=> ?_⟩
 have hx_mem:(⟨x.1,x.2⟩:B0_V)∈Submodule.span V0 (S_gen:Set B0_V):=by rw[hS_gen];trivial
 rw[Submodule.mem_span_finset] at hx_mem
 obtain⟨f,_,hsum⟩:=hx_mem
 refine⟨fun g=>f ⟨g.1.1,g.1.2⟩, ?_⟩
 have hval:=congr_arg (Subalgebra.val B0_V) hsum.symm
 rw[map_sum] at hval
 change (Subalgebra.val B0_V) ⟨x.1,x.2⟩=_
 rw[hval,Finset.sum_coe_sort (S_gen.map emb) (fun g:B0=>(f ⟨g.1,g.2⟩).1*g.1),
  Finset.sum_map]
 rfl
omit [IsAlgClosed C] in
private def ltv
    {lrM V0 lsl : Subalgebra C K} (lrZ : lrM ≤ V0)
    {r : ℕ} (b : Fin r → lsl)
    (lar : ∀ x : lsl, ∃ c : Fin r → lrM, x.1 = ∑ i, (c i).1 * (b i).1) :
    Subalgebra C K where
  carrier := {x : K | ∃ c : Fin r → V0, x = ∑ i, (c i).1 * (b i).1}
  zero_mem' := ⟨0, by simp⟩
  one_mem' :=
    let hc1_ex := lar (1 : lsl)
    ⟨fun i => ⟨(hc1_ex.choose i).1, lrZ (hc1_ex.choose i).2⟩, hc1_ex.choose_spec⟩
  add_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    exact ⟨ca + cb, by simp [add_mul, Finset.sum_add_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    choose m hm using fun i j : Fin r => lar (b i * b j)
    refine ⟨fun k => ∑ i : Fin r, ∑ j : Fin r, ca i * cb j * ⟨(m i j k).1, lrZ (m i j k).2⟩, ?_⟩
    calc (∑ i, (ca i).1 * (b i).1) * (∑ j, (cb j).1 * (b j).1)
        = ∑ i, ∑ j, (ca i).1 * (cb j).1 * ((b i).1 * (b j).1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, ∑ k, (ca i).1 * (cb j).1 * (m i j k).1 * (b k).1 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [show (b i).1 * (b j).1 = (b i * b j).1 from rfl, hm i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, (∑ i, ∑ j, (ca i).1 * (cb j).1 * (m i j k).1) * (b k).1 := by
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; dsimp only; symm
          change (Subalgebra.val V0) (∑ i, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => rfl
  algebraMap_mem' := fun a =>
    let hc1_ex := lar (1 : lsl)
    ⟨fun i => algebraMap C V0 a * ⟨(hc1_ex.choose i).1, lrZ (hc1_ex.choose i).2⟩, by
      simp only [Subalgebra.coe_mul, mul_assoc]
      rw [← Finset.mul_sum]
      change algebraMap C K a = algebraMap C K a * ∑ i, (hc1_ex.choose i).1 * (b i).1
      rw [← hc1_ex.choose_spec, OneMemClass.coe_one, mul_one]⟩
def ltt
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  {S':ProjModel C K}{H':S.Div}(D:lsh S E S' H'):
  lse S E S' H' D:=by
 let R0:Subalgebra C K:=S'.k6K 0
 let A0:Subalgebra C K:=Algebra.adjoin C ({D.u,D.v}:Set K)
 have lsw:A0≤R0:=Algebra.adjoin_le (by
  rintro x (rfl | hx)
  · exact S'.k7X 1 0
  · rw[Set.mem_singleton_iff.mp hx];exact S'.k7X 2 0)
 have hresE:=D.ltC
 have k5r:AlgebraicIndependent C ![D.u,D.v]:=
  lrQ S E D.ltN D.ltU D.ltz D.ltA hresE.1
 let uA:A0:=⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩
 let vA:A0:=⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩
 let m0:Ideal A0:=Ideal.span ({uA,vA}:Set A0)
 have hsm:=lsa k5r
 have ltn:m0.IsMaximal:=hsm.choose
 have:m0.IsPrime:=ltn.isPrime
 have lsA:k4s (k7A A0 m0):=hsm.choose_spec.1
 let lrM:Subalgebra C K:=k7A A0 m0
 let bd:lrN S E D.u D.v lrM:=
  lsc S E D.ltN D.ltU D.ltz D.ltA hresE.1 k5r ltn
 have hR0_int:∀x∈R0,IsIntegral A0 x:=
  lr8 S S' H' D.lr4 D.lr3
 have hFS:=ltx D
 have lsM:FiniteDimensional bd.K0 K:=by rw[bd.hK0];exact hFS.1
 have ls7:Algebra.IsSeparable bd.K0 K:=by rw[bd.hK0];exact hFS.2
 have lsY:R0≤E.1:=Algebra.adjoin_le (by
  rintro _ ⟨i,rfl⟩
  have hord:0≤S.k7P E (S'.coords i/S'.coords 0):=by
   rw[gfo.lci S E (S'.k6P i) (S'.k6P 0),D.lst]
   by_cases hi0:i=0
   · subst hi0;rw[D.lst];omega
   · have:=D.ltc i hi0;omega
  exact(lpy S E (div_ne_zero (S'.k6P i) (S'.k6P 0))).mp hord)
 let qE:Ideal R0:=(maximalIdeal E.1).comap (Subalgebra.inclusion lsY).toRingHom
 have ltp:qE.IsMaximal:=by
  have hratio_qE:∀i:Fin (S'.k7N+1),i≠0 →
    (⟨S'.coords i/S'.coords 0,S'.k7X i 0⟩:R0)∈qE:=fun i hi0=>by
   have hpos:0<S.k7P E (S'.coords i/S'.coords 0):=by
    rw[gfo.lci S E (S'.k6P i) (S'.k6P 0),D.lst]
    have:=D.ltc i hi0;omega
   exact((k67 E.1 (div_ne_zero (S'.k6P i) (S'.k6P 0))).mp hpos).2
  have hsplit:∀y:K,(hy:y∈R0)→ ∃c:C,(⟨y,hy⟩:R0)-algebraMap C R0 c∈qE:=by
   intro y hy
   refine Algebra.adjoin_induction ?_ (fun c=>⟨c,by
     have:(⟨algebraMap C K c,R0.algebraMap_mem c⟩:R0)-algebraMap C R0 c=0:=Subtype.ext (by simp)
     rw[this];exact qE.zero_mem⟩)
    (fun a b haR hbR ⟨ca,ha⟩ ⟨cb,hb⟩=>⟨ca+cb,by
     have hEq:(⟨a+b,R0.add_mem haR hbR⟩:R0)-algebraMap C R0 (ca+cb) =
       (⟨a,haR⟩-algebraMap C R0 ca)+(⟨b,hbR⟩-algebraMap C R0 cb):=
      Subtype.ext (by simp[map_add];ring)
     rw[hEq];exact qE.add_mem ha hb⟩)
    (fun a b haR hbR ⟨ca,ha⟩ ⟨cb,hb⟩=>⟨ca*cb,by
     have hEq:(⟨a*b,R0.mul_mem haR hbR⟩:R0)-algebraMap C R0 (ca*cb) =
       ⟨a,haR⟩*(⟨b,hbR⟩-algebraMap C R0 cb) +
        (⟨a,haR⟩-algebraMap C R0 ca)*algebraMap C R0 cb:=
      Subtype.ext (by simp[map_mul];ring)
     rw[hEq];exact qE.add_mem (qE.mul_mem_left _ hb) (qE.mul_mem_right _ ha)⟩) hy
   rintro _ ⟨i,rfl⟩
   by_cases hi0:i=0
   · subst hi0;refine⟨1, ?_⟩
     have h1:(⟨S'.coords 0/S'.coords 0,S'.k7X 0 0⟩:R0)-algebraMap C R0 1=0:=
      Subtype.ext (by simp[div_self (S'.k6P 0)])
     rw[h1];exact qE.zero_mem
   · refine⟨0, ?_⟩;simpa using hratio_qE i hi0
  have hqE_ne_top:qE≠ ⊤ := (Ideal.IsPrime.comap _).ne_top
  have:Nontrivial (R0 ⧸ qE):=Ideal.Quotient.nontrivial_iff.mpr hqE_ne_top
  rw[Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  refine⟨exists_pair_ne _,mul_comm,fun {a} ha0=> ?_⟩
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain⟨c,hc⟩:=hsplit x.1 x.2
  have hc0:c≠0:=fun h0=>ha0 (Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa[h0] using hc))
  refine⟨Ideal.Quotient.mk qE (algebraMap C R0 c⁻¹), ?_⟩
  rw[←map_mul,show(1:R0 ⧸ qE)=Ideal.Quotient.mk qE 1 from rfl,Ideal.Quotient.eq]
  have hdiff:x*algebraMap C R0 c⁻¹-1=(x-algebraMap C R0 c)*algebraMap C R0 c⁻¹:=by
   rw[sub_mul, ←map_mul,mul_inv_cancel₀ hc0,map_one]
  rw[hdiff];exact qE.mul_mem_right _ hc
 have:qE.IsPrime:=ltp.isPrime
 let lsj:Subalgebra C K:=k7A R0 qE
 have hm0_le_qE:m0≤qE.comap (Subalgebra.inclusion lsw).toRingHom:=by
  rw[Ideal.span_le];rintro y (rfl | rfl)
  · exact((k67 E.1 D.ltN).mp (by rw[show k6Q E.1 D.u=1 from D.ltz];omega)).2
  · exact((k67 E.1 D.ltU).mp (by rw[show k6Q E.1 D.v=1 from D.ltA];omega)).2
 have hm0_eq_qE:m0=qE.comap (Subalgebra.inclusion lsw).toRingHom:=
  ltn.eq_of_le (Ideal.IsPrime.comap _).ne_top hm0_le_qE
 have lsy:lrM≤lsj:=by
  rintro x ⟨a,s,hs,rfl⟩
  exact⟨⟨a.1,lsw a.2⟩,⟨s.1,lsw s.2⟩,fun hs_qE=>hs (hm0_eq_qE.symm ▸ hs_qE),rfl⟩
 have lsS:lsj≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,lsY s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,lsY s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (lsY a.2) (w⁻¹:E.1ˣ).1.2
 let lsl:Subalgebra C K:=(integralClosure lrM K).restrictScalars C
 have hAloc_le_K0:lrM.toSubring≤bd.K0.toSubring:=fun x hx=>bd.lr2 (bd.lrZ hx)
 have hbas:=ltw (u:=D.u) (v:=D.v) rfl rfl lsA bd.K0 bd.hK0 hAloc_le_K0
 have ls6:IsNoetherianRing lsl:=hbas.1
 have ls2:IsIntegrallyClosed lsl:=hbas.2.1
 let r:ℕ:=hbas.2.2.choose
 let b:Fin r→lsl:=hbas.2.2.choose_spec.choose
 have lar:∀x:lsl, ∃c:Fin r→lrM,x.1= ∑i,(c i).1*(b i).1:=
  hbas.2.2.choose_spec.choose_spec.1
 have ltk:∀c:Fin r→ bd.K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0:=
  hbas.2.2.choose_spec.choose_spec.2.1
 have ltl:∀x:K, ∃c:Fin r→ bd.K0,x= ∑i,(c i).1*(b i).1:=
  hbas.2.2.choose_spec.choose_spec.2.2
 have ls3:∀x:K,x∈lsl↔IsIntegral lrM x:=fun _=>Iff.rfl
 have lsz:lrM≤lsl:=fun x hx=>isIntegral_algebraMap (x:=(⟨x,hx⟩:lrM))
 have lsZ:R0≤lsl:=fun x hx=>by
  obtain⟨p,hp_mon,hp_ev⟩:=hR0_int x hx
  refine⟨p.map (Subalgebra.inclusion (k7z A0 m0)).toRingHom,hp_mon.map _, ?_⟩
  rw[Polynomial.eval₂_map];exact hp_ev
 have ls5:lsl≤E.1:=fun x hx=>by
  have hE_ic:IsIntegrallyClosed E.1:=inferInstance
  obtain⟨p,hp_mon,hp_ev⟩:=hx
  have hintE:IsIntegral E.1 x:=
   ⟨p.map (Subalgebra.inclusion (le_trans bd.lrZ bd.lr1)).toRingHom,hp_mon.map _,by
    rw[Polynomial.eval₂_map];exact hp_ev⟩
  exact(IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy=>hy ▸ y.2
 let M1:Ideal lsl:=(maximalIdeal E.1).comap (Subalgebra.inclusion ls5).toRingHom
 have hM1_prime:M1.IsPrime:=Ideal.IsPrime.comap _
 have lsO:M1.IsMaximal:=by
  have hf_int:(Subalgebra.inclusion lsz).toRingHom.IsIntegral:=fun x=>by
   obtain⟨p,hp_mon,hp_ev⟩:=x.2
   refine⟨p,hp_mon,Subtype.ext ?_⟩
   change (Subalgebra.val lsl).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion lsz).toRingHom x p)=0
   rw[Polynomial.hom_eval₂];exact hp_ev
  have hM1_over_mAloc:M1.comap (Subalgebra.inclusion lsz).toRingHom=maximalIdeal lrM:=by
   apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
   intro x hx
   obtain⟨a,s,hs,hxs⟩:=x.2
   have ha_m0:a∈m0:=by
    by_contra ha_not
    exact(IsLocalRing.mem_maximalIdeal x).mp hx
     (isUnit_iff_exists_inv.mpr ⟨⟨s.1/a.1,⟨s,a,ha_not,rfl⟩⟩,Subtype.ext (by
      have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact m0.zero_mem)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact m0.zero_mem)
      change x.1*(s.1/a.1)=1;rw[hxs];field_simp [ha0,hs0])⟩)
   have ha_mE:(⟨a.1,lsY (lsw a.2)⟩:E.1)∈maximalIdeal E.1:=hm0_le_qE ha_m0
   have hs_unitE:IsUnit (⟨s.1,lsY (lsw s.2)⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs (hm0_eq_qE.symm ▸ hm)
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,lsY (lsw s.2)⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unitE)
   obtain⟨w,hw⟩:=hs_unitE
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   change (⟨x.1,ls5 (lsz x.2)⟩:E.1)∈maximalIdeal E.1
   have hprod:(⟨x.1,ls5 (lsz x.2)⟩:E.1) =
     ⟨a.1,lsY (lsw a.2)⟩*(w⁻¹:E.1ˣ).1:=Subtype.ext (by
    change x.1=a.1*(w⁻¹:E.1ˣ).1.1;rw[hxs,hwinv,div_eq_mul_inv])
   rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ ha_mE
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hf_int M1
   (hM1_over_mAloc ▸ maximalIdeal.isMaximal lrM)
 let R1:Subalgebra C K:=k7A lsl M1
 have lsT:lsj≤R1:=by
  rintro x ⟨a,s,hs,rfl⟩
  exact⟨⟨a.1,lsZ a.2⟩,⟨s.1,lsZ s.2⟩,fun hm=>hs hm,rfl⟩
 have ls1:R1≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,ls5 s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,ls5 s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (ls5 a.2) (w⁻¹:E.1ˣ).1.2
 have hc1_ex:=lar (1:lsl)
 let c1:Fin r→lrM:=hc1_ex.choose
 have hc1:(1:K)= ∑i,(c1 i).1*(b i).1:=hc1_ex.choose_spec
 let C0:Subalgebra C K:=ltv bd.lrZ b lar
 have ls9:bd.V0≤C0:=fun x hx=>
  ⟨fun i=>⟨x,hx⟩*⟨(c1 i).1,bd.lrZ (c1 i).2⟩,by
   simp only[Subalgebra.coe_mul,mul_assoc, ←Finset.mul_sum]
   rw[←hc1];simp⟩
 have ls4:lsl≤C0:=fun x hx=>by
  obtain⟨c,hc⟩:=lar ⟨x,hx⟩
  exact⟨fun i=>⟨(c i).1,bd.lrZ (c i).2⟩,hc⟩
 have lsK:C0≤E.1:=by
  rintro x ⟨c,rfl⟩
  exact E.1.sum_mem fun i _=>E.1.mul_mem (bd.lr1 (c i).2) (ls5 (b i).2)
 have:IsDiscreteValuationRing bd.V0:=bd.lcL
 let B0:Subalgebra C K:=(integralClosure bd.V0 K).restrictScalars C
 have hB0_pair:=ltu bd.K0 bd.lr2 bd.dIw
 have hB0_ded_V:IsDedekindDomain B0:=hB0_pair.1
 have lsC:∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→ bd.V0,x.1= ∑g:S_gen,(c g).1*g.1.1:=
  hB0_pair.2
 have ls8:bd.V0≤B0:=fun x hx=>isIntegral_algebraMap (x:=(⟨x,hx⟩:bd.V0))
 have lsJ:C0≤B0:=by
  rintro x ⟨c,rfl⟩
  refine B0.sum_mem fun i _=>B0.mul_mem (ls8 (c i).2) ?_
  obtain⟨p,hp_mon,hp_ev⟩:=(b i).2
  exact⟨p.map (Subalgebra.inclusion bd.lrZ).toRingHom,hp_mon.map _,by
   rw[Polynomial.eval₂_map];exact hp_ev⟩
 have lsF:B0≤E.1:=fun x hx=>by
  have hE_ic:IsIntegrallyClosed E.1:=inferInstance
  obtain⟨p,hp_mon,hp_ev⟩:=hx
  have hintE:IsIntegral E.1 x:=
   ⟨p.map (Subalgebra.inclusion bd.lr1).toRingHom,hp_mon.map _,by
    rw[Polynomial.eval₂_map];exact hp_ev⟩
  exact(IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy=>hy ▸ y.2
 let wE:Ideal B0:=(maximalIdeal E.1).comap (Subalgebra.inclusion lsF).toRingHom
 have hwE_prime:wE.IsPrime:=Ideal.IsPrime.comap _
 have lts:wE≠ ⊥ := fun hbot=>by
  have hu_wE:(⟨D.u,ls8 bd.k8s⟩:B0)∈wE:=
   ((k67 E.1 D.ltN).mp (by rw[show k6Q E.1 D.u=1 from D.ltz];omega)).2
  rw[hbot,Ideal.mem_bot] at hu_wE
  exact D.ltN (congr_arg Subtype.val hu_wE)
 have:IsDedekindDomain B0:=hB0_ded_V
 have ltr:wE.IsMaximal:=hwE_prime.isMaximal lts
 let N1:Ideal C0:=(maximalIdeal E.1).comap (Subalgebra.inclusion lsK).toRingHom
 have lsQ:N1.IsMaximal:=by
  have hf_int:(Subalgebra.inclusion lsJ).toRingHom.IsIntegral:=fun x=>by
   obtain⟨p,hp_mon,hp_ev⟩:=x.2
   refine⟨p.map (Subalgebra.inclusion ls9).toRingHom,hp_mon.map _,Subtype.ext ?_⟩
   change (Subalgebra.val B0).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion lsJ).toRingHom x
    (p.map (Subalgebra.inclusion ls9).toRingHom))=0
   rw[Polynomial.hom_eval₂,Polynomial.eval₂_map];exact hp_ev
  have hN1_eq_comap:N1=wE.comap (Subalgebra.inclusion lsJ).toRingHom:=by ext x;rfl
  rw[hN1_eq_comap]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int wE
 have:N1.IsPrime:=lsQ.isPrime
 let C01:Subalgebra C K:=k7A C0 N1
 have lsH:C01≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,lsK s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,lsK s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (lsK a.2) (w⁻¹:E.1ˣ).1.2
 exact
  { R0:=R0,hR0:=rfl,A0:=A0,hA0:=rfl,lsw:=lsw,k5r:=k5r,
    m0:=m0,ltm:=rfl,ltn:=ltn,lrM:=lrM,lsx:=rfl,
    lsA:=lsA,bd:=bd,lsM:=lsM,ls7:=ls7,
    lsY:=lsY,qE:=qE,lto:=rfl,ltp:=ltp,
    lsj:=lsj,lsR:=rfl,lsy:=lsy,lsS:=lsS,
    lsl:=lsl,ls3:=ls3,lsz:=lsz,
    lsZ:=lsZ,ls5:=ls5,
    ls6:=ls6,ls2:=ls2,
    r:=r,b:=b,lar:=lar,ltk:=ltk,ltl:=ltl,
    M1:=M1,lsN:=rfl,lsO:=lsO,R1:=R1,hR1:=rfl,
    lsT:=lsT,ls1:=ls1,
    C0:=C0,lsI:=fun _=>Iff.rfl,ls9:=ls9,
    ls4:=ls4,lsK:=lsK,
    B0:=B0,lsD:=fun _=>Iff.rfl,ls8:=ls8,
    lsJ:=lsJ,lsF:=lsF,
    lsB:=hB0_ded_V,lsC:=lsC,
    wE:=wE,ltq:=rfl,lts:=lts,ltr:=ltr,
    N1:=N1,lsP:=rfl,lsQ:=lsQ,
    C01:=C01,lsG:=rfl,lsH:=lsH }
namespace lse
variable{S:k6J C K}{E:S.toProjModel.gfg}
variable{S':ProjModel C K}{H':S.Div}{D:lsh S E S' H'}
lemma lsX(ctx:lse S E S' H' D):ctx.R0≤ctx.B0:=
 le_trans ctx.lsZ (le_trans ctx.ls4 ctx.lsJ)
lemma ltI(ctx:lse S E S' H' D):D.u∈ctx.A0:=
 ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})
lemma ltP(ctx:lse S E S' H' D):D.v∈ctx.A0:=
 ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
lemma ltJ(ctx:lse S E S' H' D):D.u∈ctx.lrM:=by
 have:ctx.m0.IsPrime:=ctx.ltn.isPrime
 rw[ctx.lsx];exact k7z ctx.A0 ctx.m0 ctx.ltI
lemma ltQ(ctx:lse S E S' H' D):D.v∈ctx.lrM:=by
 have:ctx.m0.IsPrime:=ctx.ltn.isPrime
 rw[ctx.lsx];exact k7z ctx.A0 ctx.m0 ctx.ltP
lemma ltM(ctx:lse S E S' H' D):D.u∈ctx.lsl:=
 ctx.lsz ctx.ltJ
lemma ltT(ctx:lse S E S' H' D):D.v∈ctx.lsl:=
 ctx.lsz ctx.ltQ
lemma ltL(ctx:lse S E S' H' D):D.u∈ctx.R1:=
 ctx.lsT (ctx.lsy ctx.ltJ)
lemma ltS(ctx:lse S E S' H' D):D.v∈ctx.R1:=
 ctx.lsT (ctx.lsy ctx.ltQ)
lemma ls0(ctx:lse S E S' H' D):IsLocalRing ctx.R1:=by
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 rw[ctx.hR1];exact k7G ctx.lsl ctx.M1
lemma lsE(ctx:lse S E S' H' D):IsFractionRing ctx.B0 K:=by
 refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
  fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
 have hfrac_R0:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.k6M 0
 obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.R0) x
 refine⟨⟨⟨a.1,ctx.lsX a.2⟩,
  ⟨⟨s.1.1,ctx.lsX s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
   (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
theorem ltO(ctx:lse S E S' H' D)
  (w:Ideal ctx.B0) [hw_prime:w.IsPrime](hw_ne_bot:w≠ ⊥)
  (hqE_le:ctx.qE≤w.comap (Subalgebra.inclusion ctx.lsX).toRingHom):
  w=ctx.wE:=by
 have:IsDedekindDomain ctx.B0:=ctx.lsB
 let W:Subalgebra C K:=k7A ctx.B0 w
 have hB0_le_W:ctx.B0≤W:=k7z ctx.B0 w
 let:Algebra ctx.B0 W:=(Subalgebra.inclusion hB0_le_W).toRingHom.toAlgebra
 have:IsLocalization.AtPrime W w:=k7H ctx.B0 w
 have:IsLocalRing W:=k7G ctx.B0 w
 have:IsDiscreteValuationRing W:=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 hw_ne_bot W
 have:IsFractionRing ctx.B0 K:=ctx.lsE
 have:IsFractionRing W K:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
   fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
  obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.B0) x
  refine⟨⟨⟨a.1,hB0_le_W a.2⟩,
   ⟨⟨s.1.1,hB0_le_W s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
    (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
 have hV0_le_W:ctx.bd.V0≤W:=le_trans ctx.ls8 hB0_le_W
 have hKt_le_W:ctx.bd.Kt.toSubalgebra≤W:=le_trans ctx.bd.lr0 hV0_le_W
 have hR0_le_W:ctx.R0≤W:=le_trans ctx.lsX hB0_le_W
 have hratio_mW:∀α:Fin (S'.k7N+1),α≠0 →
   (⟨S'.coords α/S'.coords 0,hR0_le_W (ctx.hR0 ▸ S'.k7X α 0)⟩:W)∈maximalIdeal W:=by
  intro α hα0
  have hpos:0<S.k7P E (S'.coords α/S'.coords 0):=by
   rw[gfo.lci S E (S'.k6P α) (S'.k6P 0),D.lst]
   have:=D.ltc α hα0;omega
  have hmem_qE:(⟨S'.coords α/S'.coords 0,ctx.hR0 ▸ S'.k7X α 0⟩:ctx.R0)∈ctx.qE:=
   ctx.lto ▸ ((k67 E.1 (div_ne_zero (S'.k6P α) (S'.k6P 0))).mp hpos).2
  have hmem_w:(⟨S'.coords α/S'.coords 0,ctx.lsX (ctx.hR0 ▸ S'.k7X α 0)⟩:ctx.B0)∈w:=
   hqE_le hmem_qE
  have hmap:=IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ:=W) w
  rw[←hmap]
  exact Ideal.mem_map_of_mem (algebraMap ctx.B0 W) hmem_w
 have hno_off_E:∀P:S.toProjModel.k6E, ¬ P.k7O E→ ¬ (P.1≤W):=by
  intro P hnotE hPW
  obtain⟨α,hα0,huα⟩:=D.lta P hnotE
  obtain⟨uα,huα_eq⟩:=huα
  have hsα_ne0:S'.coords α/lqr S P H'≠0:=
   div_ne_zero (S'.k6P α) (lqs S P H')
  have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/lqr S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val uα.mul_inv
   have h2:uα.1.1=S'.coords α/lqr S P H':=congr_arg Subtype.val huα_eq
   apply mul_left_cancel₀ hsα_ne0;rw[mul_inv_cancel₀ hsα_ne0, ←h2];exact h1
  have hinv_memP:S'.coords 0/S'.coords α∈P.1:=by
   have heq:S'.coords 0/S'.coords α=(S'.coords 0/lqr S P H')*(uα⁻¹:P.1ˣ).1.1:=by
    rw[huα_inv];field_simp [lqs S P H',S'.k6P α]
   rw[heq]
   exact P.1.mul_mem (lrT S P H' (D.lr4 0)) (uα⁻¹:P.1ˣ).1.2
  have h1_mW:(1:W)∈maximalIdeal W:=by
   have hprod:(1:W) =
     ⟨S'.coords α/S'.coords 0,hR0_le_W (ctx.hR0 ▸ S'.k7X α 0)⟩ *
     ⟨S'.coords 0/S'.coords α,hPW hinv_memP⟩:=Subtype.ext (by
    change (1:K)=(S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)
    field_simp [S'.k6P α,S'.k6P 0])
   rw[hprod]
   exact(maximalIdeal W).mul_mem_right _ (hratio_mW α hα0)
  exact(maximalIdeal.isMaximal W).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one)
 have hW_eq_E:W=E.1:=by
  rcases S.toProjModel.k7j W with ⟨P,hdomP⟩ | ⟨D',hdomD⟩
  · by_cases hPE:P.k7O E
    · by_cases hPu:P=D.P_u
      · subst hPu
        obtain⟨htInv_mem,hlen1⟩:=D.ltE
        have htInv_mPu:(⟨D.t⁻¹,htInv_mem⟩:D.P_u.1)∈maximalIdeal D.P_u.1:=by
         rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
         intro hu
         rw[k4t.k4L D.P_u.1 hu] at hlen1
         omega
        have htInv_mW:(⟨D.t⁻¹,hdomP.1 htInv_mem⟩:W)∈maximalIdeal W:=
         hdomP.2 ⟨D.t⁻¹,htInv_mem⟩ htInv_mPu
        have ht_W:D.t∈W:=hKt_le_W (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl)
        have h1_mW:(1:W)∈maximalIdeal W:=by
         have hprod:(1:W)=⟨D.t⁻¹,hdomP.1 htInv_mem⟩*⟨D.t,ht_W⟩:=
          Subtype.ext (inv_mul_cancel₀ (div_ne_zero D.ltU D.ltN)).symm
         rw[hprod];exact(maximalIdeal W).mul_mem_right _ htInv_mW
        exact absurd (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one) (maximalIdeal.isMaximal W).ne_top
      · have htP:D.t∈P.1:=D.ltH hPE hPu
        let c:C:=P.ev ⟨D.t,htP⟩
        have hsub_mP:(⟨D.t,htP⟩:P.1)-algebraMap C P.1 c∈maximalIdeal P.1:=
         P.k72 ⟨D.t,htP⟩
        have hsub_mW:(⟨D.t-algebraMap C K c,hdomP.1 ((⟨D.t,htP⟩:P.1)-algebraMap C P.1 c).2⟩:W) ∈
          maximalIdeal W:=
         hdomP.2 _ hsub_mP
        have hsub_ne0:D.t-algebraMap C K c≠0:=fun h0=>D.ltC.1 ⟨c,by
         have h1:(⟨D.t,D.ltG⟩:E.1)=algebraMap C E.1 c:=Subtype.ext (sub_eq_zero.mp h0)
         change algebraMap C _ c=IsLocalRing.residue E.1 ⟨D.t,D.ltG⟩
         rw[h1];rfl⟩
        have hinv_W:(D.t-algebraMap C K c)⁻¹∈W:=
         hKt_le_W (ctx.bd.Kt.inv_mem (ctx.bd.Kt.sub_mem
          (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl) (ctx.bd.Kt.algebraMap_mem c)))
        have h1_mW:(1:W)∈maximalIdeal W:=by
         have hprod:(1:W) =
           ⟨D.t-algebraMap C K c,hdomP.1 ((⟨D.t,htP⟩:P.1)-algebraMap C P.1 c).2⟩ *
           ⟨(D.t-algebraMap C K c)⁻¹,hinv_W⟩:=Subtype.ext (mul_inv_cancel₀ hsub_ne0).symm
         rw[hprod];exact(maximalIdeal W).mul_mem_right _ hsub_mW
        exact absurd (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one) (maximalIdeal.isMaximal W).ne_top
    · exact absurd hdomP.1 (hno_off_E P hPE)
  · have hW_eq_D':W=D'.1:=(lsq hdomD).symm
    by_cases hDE:D'=E
    · exact hW_eq_D'.trans (congr_arg Subtype.val hDE)
    · obtain⟨P,hPD',hnotE⟩:=lrV S hDE
      exact absurd (hW_eq_D' ▸ hPD') (hno_off_E P hnotE)
 ext x
 have h1:x∈w↔(⟨x.1,hB0_le_W x.2⟩:W)∈maximalIdeal W:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  constructor
  · intro hxw hu
    obtain⟨uW,huW⟩:=hu
    obtain⟨a,s,hs_not,hinv_eq⟩:=(uW⁻¹:Wˣ).1.2
    have hmul:uW.1.1*(uW⁻¹:Wˣ).1.1=1:=congr_arg Subtype.val uW.mul_inv
    have hv:uW.1.1=x.1:=congr_arg Subtype.val huW
    have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact w.zero_mem)
    have hs_eq:s=x*a:=Subtype.ext (by
     change s.1=x.1*a.1
     rw[hv,hinv_eq] at hmul
     have:=congr_arg (· * s.1) hmul
     field_simp [hs0] at this;linear_combination -this)
    exact hs_not (hs_eq ▸ w.mul_mem_right a hxw)
  · intro hnu
    by_contra hx_not
    apply hnu
    have hx0:x.1≠0:=fun h0=>hx_not (by rw[show x=0 from Subtype.ext h0];exact w.zero_mem)
    exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹,⟨1,x,hx_not,by simp[one_div]⟩⟩,
     Subtype.ext (mul_inv_cancel₀ hx0)⟩
 rw[h1,ctx.ltq]
 change (⟨x.1,hB0_le_W x.2⟩:W)∈maximalIdeal W↔(⟨x.1,ctx.lsF x.2⟩:E.1)∈maximalIdeal E.1
 constructor<;>intro hm
 · rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hm ⊢
   intro hu;apply hm
   obtain⟨uE,huE⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(uE⁻¹:E.1ˣ).1.1,hW_eq_E.symm ▸ (uE⁻¹:E.1ˣ).1.2⟩,Subtype.ext ?_⟩
   have hmul:uE.1.1*(uE⁻¹:E.1ˣ).1.1=1:=congr_arg Subtype.val uE.mul_inv
   have hv:uE.1.1=x.1:=congr_arg Subtype.val huE
   change x.1*(uE⁻¹:E.1ˣ).1.1=1
   rw[←hv];exact hmul
 · rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hm ⊢
   intro hu;apply hm
   obtain⟨uW,huW⟩:=hu
   refine isUnit_iff_exists_inv.mpr ⟨⟨(uW⁻¹:Wˣ).1.1,hW_eq_E ▸ (uW⁻¹:Wˣ).1.2⟩,Subtype.ext ?_⟩
   have hmul:uW.1.1*(uW⁻¹:Wˣ).1.1=1:=congr_arg Subtype.val uW.mul_inv
   have hv:uW.1.1=x.1:=congr_arg Subtype.val huW
   change x.1*(uW⁻¹:Wˣ).1.1=1
   rw[←hv];exact hmul
theorem lsf(ctx:lse S E S' H' D):ctx.C01=E.1:=by
 have:IsDedekindDomain ctx.B0:=ctx.lsB
 have:ctx.wE.IsPrime:=ctx.ltr.isPrime
 have:ctx.N1.IsPrime:=ctx.lsQ.isPrime
 have:IsFractionRing ctx.B0 K:=ctx.lsE
 have hE_eq_locB0:E.1=k7A ctx.B0 ctx.wE:=by
  let W0:Subalgebra C K:=k7A ctx.B0 ctx.wE
  have hB0_le_W0:ctx.B0≤W0:=k7z ctx.B0 ctx.wE
  let:Algebra ctx.B0 W0:=(Subalgebra.inclusion hB0_le_W0).toRingHom.toAlgebra
  have:IsLocalization.AtPrime W0 ctx.wE:=k7H ctx.B0 ctx.wE
  have:IsLocalRing W0:=k7G ctx.B0 ctx.wE
  have:IsDiscreteValuationRing W0:=
   IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 ctx.lts W0
  have:IsFractionRing W0 K:=by
   refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
    fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
   obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.B0) x
   refine⟨⟨⟨a.1,hB0_le_W0 a.2⟩,
    ⟨⟨s.1.1,hB0_le_W0 s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
     (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
  have hW0_le_E:W0≤E.1:=by
   rintro x ⟨a,s,hs,rfl⟩
   have hs_notmE:(⟨s.1,ctx.lsF s.2⟩:E.1)∉maximalIdeal E.1:=by
    intro hm;exact hs (by rw[ctx.ltq];exact hm)
   have hs_unit:IsUnit (⟨s.1,ctx.lsF s.2⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp hs_notmE
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,ctx.lsF s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
   obtain⟨w,hw⟩:=hs_unit
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   rw[div_eq_mul_inv, ←hwinv]
   exact E.1.mul_mem (ctx.lsF a.2) (w⁻¹:E.1ˣ).1.2
  have hdom:ProjModel.k6G W0 E.1:=⟨hW0_le_E,fun x hm0=>by
   obtain⟨a,s,hs,hxs⟩:=x.2
   have ha_wE:a∈ctx.wE:=by
    by_contra ha_not
    exact(IsLocalRing.mem_maximalIdeal x).mp hm0 (isUnit_iff_exists_inv.mpr
     ⟨⟨s.1/a.1,⟨s,a,ha_not,rfl⟩⟩,Subtype.ext (by
      have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.wE.zero_mem)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact ctx.wE.zero_mem)
      change x.1*(s.1/a.1)=1;rw[hxs];field_simp [ha0,hs0])⟩)
   have ha_mE:(⟨a.1,ctx.lsF a.2⟩:E.1)∈maximalIdeal E.1:=by
    rw[ctx.ltq] at ha_wE;exact ha_wE
   have hs_uE:IsUnit (⟨s.1,ctx.lsF s.2⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs (by rw[ctx.ltq];exact hm)
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,ctx.lsF s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_uE)
   obtain⟨w,hw⟩:=hs_uE
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   have hprod:(⟨x.1,hW0_le_E x.2⟩:E.1)=⟨a.1,ctx.lsF a.2⟩*(w⁻¹:E.1ˣ).1:=
    Subtype.ext (by change x.1=a.1*(w⁻¹:E.1ˣ).1.1;rw[hxs,hwinv,div_eq_mul_inv])
   rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ ha_mE⟩
  exact(lsq hdom).symm
 let B01:Subalgebra C K:=
  { carrier:={x:K | ∃(a:ctx.B0)(s:ctx.C0),s∉ctx.N1∧x=a.1/s.1}
    zero_mem':=⟨0,1,fun h1=>ctx.lsQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    one_mem':=⟨1,1,fun h1=>ctx.lsQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    add_mem':=by
     rintro _ _ ⟨a1,s1,hs1,rfl⟩ ⟨a2,s2,hs2,rfl⟩
     have hs10:s1.1≠0:=fun h0=>hs1 (by rw[show s1=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
     have hs20:s2.1≠0:=fun h0=>hs2 (by rw[show s2=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
     refine⟨a1*⟨s2.1,ctx.lsJ s2.2⟩+a2*⟨s1.1,ctx.lsJ s1.2⟩,
      s1*s2,ctx.lsQ.isPrime.mul_notMem hs1 hs2, ?_⟩
     simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [hs10,hs20]
    mul_mem':=by
     rintro _ _ ⟨a1,s1,hs1,rfl⟩ ⟨a2,s2,hs2,rfl⟩
     exact⟨a1*a2,s1*s2,ctx.lsQ.isPrime.mul_notMem hs1 hs2,by simp only[Subalgebra.coe_mul];ring⟩
    algebraMap_mem':=fun c=>⟨algebraMap C ctx.B0 c,1,
     fun h1=>ctx.lsQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩ }
 have hB0_le_B01:ctx.B0≤B01:=fun a ha=>
  ⟨⟨a,ha⟩,1,fun h1=>ctx.lsQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
 have hB01_eq_E:∀z:E.1,z.1∈B01:=by
  intro z
  have hz:z.1∈k7A ctx.B0 ctx.wE:=hE_eq_locB0 ▸ z.2
  obtain⟨a,b,hb_not,hzab⟩:=hz
  have hb_unit:IsUnit (⟨b.1,hB0_le_B01 b.2⟩:B01):=by
   by_contra hnu
   have hspan_ne_top:Ideal.span ({(⟨b.1,hB0_le_B01 b.2⟩:B01)}:Set B01)≠ ⊤ := fun htop=>
    hnu (Ideal.span_singleton_eq_top.mp htop)
   obtain⟨W_max,hW_max,hle_W⟩:=Ideal.exists_le_maximal _ hspan_ne_top
   have hb_W:(⟨b.1,hB0_le_B01 b.2⟩:B01)∈W_max:=hle_W (Ideal.subset_span rfl)
   let w:Ideal ctx.B0:=W_max.comap (Subalgebra.inclusion hB0_le_B01).toRingHom
   have hw_prime:w.IsPrime:=Ideal.IsPrime.comap _
   have hw_ne_bot:w≠ ⊥ := fun hbot=>by
    have hb_w:b∈w:=hb_W
    rw[hbot,Ideal.mem_bot] at hb_w
    exact hb_not (hb_w ▸ ctx.wE.zero_mem)
   have:w.IsMaximal:=hw_prime.isMaximal hw_ne_bot
   have hf_int:(Subalgebra.inclusion ctx.lsJ).toRingHom.IsIntegral:=fun x=>by
    obtain⟨p,hp_mon,hp_ev⟩:=(ctx.lsD x.1).mp x.2
    refine⟨p.map (Subalgebra.inclusion ctx.ls9).toRingHom,hp_mon.map _,Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
     (Polynomial.eval₂ (Subalgebra.inclusion ctx.lsJ).toRingHom x
      (p.map (Subalgebra.inclusion ctx.ls9).toRingHom))=0
    rw[Polynomial.hom_eval₂,Polynomial.eval₂_map];exact hp_ev
   let pC0:Ideal ctx.C0:=w.comap (Subalgebra.inclusion ctx.lsJ).toRingHom
   have hpC0_max:pC0.IsMaximal:=Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int w
   have hpC0_le_N1:pC0≤ctx.N1:=by
    intro s hs_pC0
    by_contra hs_notN1
    have hs_unit_B01:IsUnit (⟨s.1,hB0_le_B01 (ctx.lsJ s.2)⟩:B01):=
     isUnit_iff_exists_inv.mpr ⟨⟨s.1⁻¹,⟨1,s,hs_notN1,by simp[one_div]⟩⟩,Subtype.ext (by
      have hs0:s.1≠0:=fun h0=>hs_notN1 (by rw[show s=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
      exact mul_inv_cancel₀ hs0)⟩
    exact hW_max.ne_top (Ideal.eq_top_of_isUnit_mem W_max hs_pC0 hs_unit_B01)
   have hpC0_eq_N1:pC0=ctx.N1:=hpC0_max.eq_of_le ctx.lsQ.ne_top hpC0_le_N1
   have hqE_le_w:ctx.qE≤w.comap (Subalgebra.inclusion ctx.lsX).toRingHom:=by
    intro y hy
    have hy_mE:(⟨y.1,ctx.lsY y.2⟩:E.1)∈maximalIdeal E.1:=by
     rw[ctx.lto] at hy;exact hy
    have hy_N1:(⟨y.1,ctx.ls4 (ctx.lsZ y.2)⟩:ctx.C0)∈ctx.N1:=by
     rw[ctx.lsP];exact hy_mE
    have hy_pC0:(⟨y.1,ctx.ls4 (ctx.lsZ y.2)⟩:ctx.C0)∈pC0:=
     hpC0_eq_N1.symm ▸ hy_N1
    exact hy_pC0
   have hw_eq:=ctx.ltO w hw_ne_bot hqE_le_w
   exact hb_not (hw_eq ▸ hb_W)
  have hb0:b.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨b.1,hB0_le_B01 b.2⟩:B01).1=(0:B01).1 from h0) ▸ hb_unit)
  obtain⟨uB,huB⟩:=hb_unit
  have huB_inv:(uB⁻¹:B01ˣ).1.1=b.1⁻¹:=by
   have h1:=congr_arg Subtype.val uB.mul_inv
   have h2:uB.1.1=b.1:=congr_arg Subtype.val huB
   apply mul_left_cancel₀ hb0;rw[mul_inv_cancel₀ hb0, ←h2];exact h1
  rw[hzab,div_eq_mul_inv, ←huB_inv]
  exact B01.mul_mem (hB0_le_B01 a.2) (uB⁻¹:B01ˣ).1.2
 have hex_k:∃k:ℕ, ∀x:E.1,D.u^k*x.1∈ctx.C01:=by
  obtain⟨S_gen,hS_gen⟩:=ctx.lsC
  have hclear_K0:∀y:ctx.bd.K0, ∃m:ℕ,D.u^m*y.1∈ctx.bd.V0:=by
   intro y
   by_cases hy0:y.1=0
   · exact⟨0,by rw[hy0,mul_zero];exact ctx.bd.V0.zero_mem⟩
   · have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.lcL
     obtain⟨p,q,hq0,hy⟩:=ctx.bd.dIw y
     have hu_V0_ne0:(⟨D.u,ctx.bd.k8s⟩:ctx.bd.V0)≠0:=
      fun h0=>D.ltN (congr_arg Subtype.val h0)
     have hu_irr:Irreducible (⟨D.u,ctx.bd.k8s⟩:ctx.bd.V0):=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ctx.bd.lr6
     obtain⟨m,uq,hq_eq⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hu_irr
     refine⟨m, ?_⟩
     have hq_val:q.1=(uq:ctx.bd.V0).1*D.u^m:=by
      have:=congr_arg Subtype.val hq_eq
      simpa[Subalgebra.coe_mul,Subalgebra.coe_pow] using this
     have hmul:D.u^m*y.1=p.1*(uq⁻¹:ctx.bd.V0ˣ).1.1:=by
      have huq0:(uq:ctx.bd.V0).1≠0:=Subtype.coe_ne_coe.mpr uq.ne_zero
      have hinv:(uq⁻¹:ctx.bd.V0ˣ).1.1=((uq:ctx.bd.V0).1)⁻¹:=by
       have h1:=congr_arg Subtype.val uq.mul_inv
       apply mul_left_cancel₀ huq0;rw[mul_inv_cancel₀ huq0];exact h1
      rw[hy,hq_val,hinv];field_simp [pow_ne_zero m D.ltN,huq0]
     rw[hmul]
     exact ctx.bd.V0.mul_mem p.2 (uq⁻¹:ctx.bd.V0ˣ).1.2
  have hclear_gen:∀g:S_gen, ∃m:ℕ,D.u^m*g.1.1∈ctx.C0:=by
   intro g
   obtain⟨c,hc⟩:=ctx.ltl g.1.1
   choose mi hmi using fun i=>hclear_K0 (c i)
   let m:=Finset.univ.sup mi
   refine⟨m,(ctx.lsI _).mpr ⟨fun i=>
    ⟨D.u^(m-mi i),ctx.bd.V0.pow_mem ctx.bd.k8s _⟩*⟨D.u^mi i*(c i).1,hmi i⟩, ?_⟩⟩
   rw[hc,Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _=> ?_
   have hle:mi i≤ m:=Finset.le_sup (f:=mi) (Finset.mem_univ i)
   simp only[Subalgebra.coe_mul]
   rw[←mul_assoc, ←mul_assoc, ←pow_add,Nat.sub_add_cancel hle]
  choose mg hmg using hclear_gen
  let k:=Finset.univ.sup mg
  have hB0_clear:∀a:ctx.B0,D.u^k*a.1∈ctx.C0:=by
   intro a
   obtain⟨c,hc⟩:=hS_gen a
   rw[hc,Finset.mul_sum]
   refine ctx.C0.sum_mem fun g _=> ?_
   have hle:mg g≤k:=Finset.le_sup (f:=mg) (Finset.mem_univ g)
   have h1:D.u^k*((c g).1*g.1.1)=(c g).1*(D.u^(k-mg g)*(D.u^mg g*g.1.1)):=by
    rw[←mul_assoc (D.u^(k-mg g)), ←pow_add,Nat.sub_add_cancel hle];ring
   rw[h1]
   exact ctx.C0.mul_mem (ctx.ls9 (c g).2)
    (ctx.C0.mul_mem (ctx.C0.pow_mem (ctx.ls9 ctx.bd.k8s) _) (hmg g))
  refine⟨k,fun x=> ?_⟩
  obtain⟨a,s,hs,hxs⟩:=hB01_eq_E x
  rw[ctx.lsG]
  refine⟨⟨D.u^k*a.1,hB0_clear a⟩,s,hs, ?_⟩
  rw[hxs,mul_div_assoc]
 obtain⟨k,hk⟩:=hex_k
 have hdesc:∀j:ℕ,(∀x:E.1,D.u^j*x.1∈ctx.C01) →
   ∀x:E.1,x.1∈ctx.C01:=by
  intro j
  induction j with
  | zero=>intro h0 x;simpa using h0 x
  | succ j ih=>
   intro hsucc
   apply ih
   intro x
   obtain⟨c,hcE,hsub⟩:=D.ltC.2 x
   obtain⟨y,hy⟩:=Ideal.mem_span_singleton.mp hsub
   have hx_eq:x.1=c.1+D.u*y.1:=by
    have hval:=congr_arg Subtype.val hy
    change x.1-c.1=D.u*y.1 at hval
    linear_combination hval
   have hmul:D.u^j*x.1=D.u^j*c.1+D.u^(j+1)*y.1:=by
    rw[hx_eq,mul_add,pow_succ];ring
   rw[hmul]
   have hu_C01:D.u∈ctx.C01:=ctx.lsG ▸ k7z ctx.C0 ctx.N1 (ctx.ls9 ctx.bd.k8s)
   have hc_C01:c.1∈ctx.C01:=
    ctx.lsG ▸ k7z ctx.C0 ctx.N1 (ctx.ls9 (ctx.bd.lr0 (ctx.bd.hKt.symm ▸ c.2)))
   exact ctx.C01.add_mem (ctx.C01.mul_mem (ctx.C01.pow_mem hu_C01 j) hc_C01) (hsucc y)
 exact le_antisymm ctx.lsH (fun x hx=>hdesc k hk ⟨x,hx⟩)
theorem ltB(ctx:lse S E S' H' D)
  (M:Ideal ctx.lsl) [hM_max:M.IsMaximal]
  (huM:(⟨D.u,ctx.ltM⟩:ctx.lsl)∈M)
  (hvM:(⟨D.v,ctx.ltT⟩:ctx.lsl)∈M):
  ∀z:ctx.lsl, ∃c:C,z-algebraMap C ctx.lsl c∈M:=by
 have:ctx.m0.IsPrime:=ctx.ltn.isPrime
 have hlocA:IsLocalRing ctx.lrM:=by rw[ctx.lsx];exact k7G ctx.A0 ctx.m0
 have:Field (ctx.lsl ⧸ M):=Ideal.Quotient.field M
 have hAloc_ev:∀r:ctx.lrM, ∃c:C,r-algebraMap C ctx.lrM c∈maximalIdeal ctx.lrM:=by
  obtain⟨hm0',_,_,hev',_⟩:=lsa ctx.k5r
  have:(Ideal.span ({(⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩:Algebra.adjoin C ({D.u,D.v}:Set K)),
   ⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set (Algebra.adjoin C ({D.u,D.v}:Set K)))).IsPrime:=hm0'.isPrime
  let Aloc':=k7A (Algebra.adjoin C ({D.u,D.v}:Set K))
   (Ideal.span ({⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
    ⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set (Algebra.adjoin C ({D.u,D.v}:Set K))))
  have hEq_Aloc:ctx.lrM=Aloc':=by
   rw[ctx.lsx]
   ext x
   constructor
   · rintro ⟨a,s,hs,rfl⟩
     refine⟨⟨a.1,ctx.hA0 ▸ a.2⟩,⟨s.1,ctx.hA0 ▸ s.2⟩,fun hm=>hs ?_,rfl⟩
     rw[Ideal.mem_span_pair] at hm
     rw[ctx.ltm,Ideal.mem_span_pair]
     obtain⟨p,q,hpq⟩:=hm
     have hval:p.1*D.u+q.1*D.v=s.1:=congr_arg Subtype.val hpq
     exact⟨⟨p.1,ctx.hA0.symm ▸ p.2⟩,⟨q.1,ctx.hA0.symm ▸ q.2⟩,Subtype.ext hval⟩
   · rintro ⟨a,s,hs,rfl⟩
     refine⟨⟨a.1,ctx.hA0.symm ▸ a.2⟩,⟨s.1,ctx.hA0.symm ▸ s.2⟩,fun hm=>hs ?_,rfl⟩
     rw[ctx.ltm,Ideal.mem_span_pair] at hm
     rw[Ideal.mem_span_pair]
     obtain⟨p,q,hpq⟩:=hm
     have hval:=congr_arg Subtype.val hpq
     exact⟨⟨p.1,ctx.hA0 ▸ p.2⟩,⟨q.1,ctx.hA0 ▸ q.2⟩,Subtype.ext hval⟩
  intro r
  let eA:ctx.lrM ≃ₐ[C] Aloc':=Subalgebra.equivOfEq _ _ hEq_Aloc
  obtain⟨c,hc⟩:=hev' (eA r)
  refine⟨c, ?_⟩
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hc ⊢
  intro hu
  apply hc
  have hmap:eA (r-algebraMap C ctx.lrM c)=eA r-algebraMap C Aloc' c:=by
   rw[map_sub,AlgEquiv.commutes]
  rw[←hmap];exact hu.map eA.toRingHom
 have hm0_le_M:∀a:ctx.A0,a∈ctx.m0 →
   (⟨a.1,ctx.lsz (ctx.lsx ▸ k7z ctx.A0 ctx.m0 a.2)⟩:ctx.lsl)∈M:=by
  intro a ha
  rw[ctx.ltm,Ideal.mem_span_pair] at ha
  obtain⟨p0,q0,hpq0⟩:=ha
  have heq:(⟨a.1,ctx.lsz (ctx.lsx ▸ k7z ctx.A0 ctx.m0 a.2)⟩:ctx.lsl) =
    ⟨p0.1,ctx.lsz (ctx.lsx ▸ k7z ctx.A0 ctx.m0 p0.2)⟩*⟨D.u,ctx.ltM⟩ +
    ⟨q0.1,ctx.lsz (ctx.lsx ▸ k7z ctx.A0 ctx.m0 q0.2)⟩*⟨D.v,ctx.ltT⟩:=
   Subtype.ext (congr_arg Subtype.val hpq0).symm
  rw[heq];exact M.add_mem (M.mul_mem_left _ huM) (M.mul_mem_left _ hvM)
 have hmAloc_le_M:∀r:ctx.lrM,r∈maximalIdeal ctx.lrM →
   (⟨r.1,ctx.lsz r.2⟩:ctx.lsl)∈M:=by
  intro r hr
  obtain⟨ra,rs,hrs_not,hr_eq⟩:=show r.1∈k7A ctx.A0 ctx.m0 from ctx.lsx ▸ r.2
  have hra_m0:ra∈ctx.m0:=by
   by_contra hra_not
   exact(IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
    ⟨⟨rs.1/ra.1,ctx.lsx ▸ ⟨rs,ra,hra_not,rfl⟩⟩,Subtype.ext (by
     have hra0:ra.1≠0:=fun h0=>hra_not (by rw[show ra=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     have hrs0:rs.1≠0:=fun h0=>hrs_not (by rw[show rs=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     change r.1*(rs.1/ra.1)=1;rw[hr_eq];field_simp [hra0,hrs0])⟩)
  have hprod:(⟨r.1,ctx.lsz r.2⟩:ctx.lsl) =
    ⟨ra.1,ctx.lsz (ctx.lsx ▸ k7z ctx.A0 ctx.m0 ra.2)⟩ *
    ⟨rs.1⁻¹,ctx.lsz (ctx.lsx ▸ ⟨1,rs,hrs_not,by simp[one_div]⟩)⟩:=Subtype.ext (by
   change r.1=ra.1*rs.1⁻¹;rw[hr_eq,div_eq_mul_inv])
  rw[hprod];exact M.mul_mem_right _ (hm0_le_M ra hra_m0)
 choose evC hevC using hAloc_ev
 intro z
 obtain⟨p,hp_mon,hp_ev⟩:=(ctx.ls3 z.1).mp z.2
 let pC:C[X]:= ∑j∈p.support,Polynomial.monomial j (evC (p.coeff j))
 have hpC_ne0:pC≠0:=by
  intro h0
  have hlead:pC.coeff p.natDegree=0:=by rw[h0,Polynomial.coeff_zero]
  have hlead_eq:pC.coeff p.natDegree=evC p.leadingCoeff:=by
   dsimp only[pC]
   change (Polynomial.lcoeff C p.natDegree) (∑j∈p.support,Polynomial.monomial j (evC (p.coeff j)))=_
   rw[map_sum]
   have h1:∀j∈p.support,(Polynomial.lcoeff C p.natDegree) (Polynomial.monomial j (evC (p.coeff j))) =
     if j=p.natDegree then evC (p.coeff j) else 0:=fun j _=>by
    rw[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_apply]
   rw[Finset.sum_congr rfl h1,Finset.sum_ite_eq' p.support p.natDegree,
    ite_eq_left (Polynomial.mem_support_iff.mpr (by rw[←Polynomial.leadingCoeff,hp_mon.leadingCoeff];exact one_ne_zero))]
   rfl
  rw[hlead_eq,hp_mon.leadingCoeff] at hlead
  have hm:=hevC (1:ctx.lrM)
  rw[hlead,map_zero,sub_zero] at hm
  exact(maximalIdeal.isMaximal ctx.lrM).ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
 have hpC_ev:Polynomial.aeval (Ideal.Quotient.mk M z) pC=0:=by
  have hsum_zero: ∑j∈p.support,(⟨(p.coeff j).1,ctx.lsz (p.coeff j).2⟩:ctx.lsl)*z^j=0:=by
   apply Subtype.ext
   change (Subalgebra.val ctx.lsl) (∑j∈p.support,_)=0
   rw[map_sum]
   have h1:Polynomial.eval₂ (Subalgebra.val ctx.lrM) z.1 p=0:=hp_ev
   rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def] at h1
   exact h1
  rw[←map_zero (Ideal.Quotient.mk M), ←hsum_zero,map_sum,map_sum (Ideal.Quotient.mk M)]
  refine Finset.sum_congr rfl fun j _=> ?_
  rw[Polynomial.aeval_monomial,map_mul,map_pow]
  congr 1;symm
  change Ideal.Quotient.mk M _=Ideal.Quotient.mk M (algebraMap C ctx.lsl (evC (p.coeff j)))
  rw[Ideal.Quotient.eq]
  exact hmAloc_le_M _ (hevC (p.coeff j))
 have hint_z:IsIntegral C (Ideal.Quotient.mk M z):=
  isAlgebraic_iff_isIntegral.mp ⟨pC,hpC_ne0,hpC_ev⟩
 have hdeg:(minpoly C (Ideal.Quotient.mk M z)).degree=1:=
  IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint_z)
 have hndeg:(minpoly C (Ideal.Quotient.mk M z)).natDegree=1:=
  Polynomial.natDegree_eq_of_degree_eq_some hdeg
 have hmon:=minpoly.monic hint_z
 have hlin:minpoly C (Ideal.Quotient.mk M z) =
   Polynomial.X+Polynomial.C ((minpoly C (Ideal.Quotient.mk M z)).coeff 0):=by
  have h1:=Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hndeg)
  have hlc:(minpoly C (Ideal.Quotient.mk M z)).coeff 1=1:=by
   rw[←hndeg];exact hmon.leadingCoeff
  rw[hlc,map_one,one_mul] at h1
  exact h1
 refine⟨-(minpoly C (Ideal.Quotient.mk M z)).coeff 0,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
 have haev:=minpoly.aeval C (Ideal.Quotient.mk M z)
 rw[hlin,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at haev
 rw[map_sub,map_neg,map_neg,sub_neg_eq_add]
 exact haev
theorem lso (ctx : lse S E S' H' D)
    (H : Polynomial ctx.lsl) (hH0 : ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j = 0) :
    let uR : ctx.lsl := ⟨D.u, ctx.ltM⟩
    let vR : ctx.lsl := ⟨D.v, ctx.ltT⟩
    ∀ k : ℕ, H.coeff k ∈ Ideal.span ({uR, vR} : Set ctx.lsl) := by
  intro uR vR k
  by_cases hk_supp : k ∈ H.support
  swap
  · rw [Polynomial.notMem_support_iff.mp hk_supp]; exact Ideal.zero_mem _
  choose c hc using fun j : ℕ => ctx.lar (H.coeff j)
  let N := H.natDegree
  have ht_K0 : D.t ∈ ctx.bd.K0 :=
    ctx.bd.lr2 (ctx.bd.lr0 (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl))
  have hsum_i : ∀ i : Fin ctx.r, ∑ j ∈ H.support, (c j i).1 * D.t ^ j = 0 := by
    have hcomb : ∑ i : Fin ctx.r,
        (⟨∑ j ∈ H.support, (c j i).1 * D.t ^ j,
          ctx.bd.K0.sum_mem fun j _ => ctx.bd.K0.mul_mem
            (ctx.bd.lr2 (ctx.bd.lrZ (c j i).2))
            (pow_mem ht_K0 j)⟩ : ctx.bd.K0).1 * (ctx.b i).1 = 0 := by
      calc ∑ i : Fin ctx.r, (∑ j ∈ H.support, (c j i).1 * D.t ^ j) * (ctx.b i).1
          = ∑ i : Fin ctx.r, ∑ j ∈ H.support, ((c j i).1 * (ctx.b i).1) * D.t ^ j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ H.support, (∑ i : Fin ctx.r, (c j i).1 * (ctx.b i).1) * D.t ^ j := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
        _ = ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j :=
            Finset.sum_congr rfl fun j _ => by rw [← hc j]
        _ = 0 := hH0
    intro i
    exact congr_arg Subtype.val (ctx.ltk _ hcomb i)
  have hcki_mem : ∀ i : Fin ctx.r,
      ∃ (a b : ctx.lrM), (c k i).1 = a.1 * D.u + b.1 * D.v := by
    intro i
    have : ctx.m0.IsPrime := ctx.ltn.isPrime
    choose num den hden_not hcj_eq using fun j : ℕ => show (c j i).1 ∈ k7A ctx.A0 ctx.m0 from ctx.lsx ▸ (c j i).2
    let q0 : ctx.A0 := ∏ j ∈ H.support, den j
    have hq0_not : q0 ∉ ctx.m0 := by
      have hprod : ∀ (T : Finset ℕ), (∀ j ∈ T, den j ∉ ctx.m0) → (∏ j ∈ T, den j) ∉ ctx.m0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp; exact fun h1 => ctx.ltn.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        | insert j T hjT ih =>
          rw [Finset.prod_insert hjT]
          exact ctx.ltn.isPrime.mul_notMem (hT j (Finset.mem_insert_self _ _))
            (ih fun j' hj' => hT j' (Finset.mem_insert_of_mem hj'))
      exact hprod H.support fun j _ => hden_not j
    let fA : ℕ → ctx.A0 := fun j => num j * ∏ j' ∈ H.support.erase j, den j'
    have hfA_eq : ∀ j ∈ H.support, q0.1 * (c j i).1 = (fA j).1 := fun j hj => by
      have hq_split : q0 = den j * ∏ j' ∈ H.support.erase j, den j' :=
        (Finset.mul_prod_erase H.support den hj).symm
      have hden0 : (den j).1 ≠ 0 := fun h0 => hden_not j (by rw [show den j = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
      rw [hq_split, hcj_eq j]; simp only [Subalgebra.coe_mul, fA]; field_simp [hden0]
    have hrange : (MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K)).range = ctx.A0 := by
      rw [ctx.hA0, MvPolynomial.aeval_range]; congr 1; ext y; simp [or_comm]
    let ePoly : MvPolynomial (Fin 2) C ≃ₐ[C] ctx.A0 :=
      (AlgEquiv.ofInjective (MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K))
        (algebraicIndependent_iff_injective_aeval.mp ctx.k5r)).trans (Subalgebra.equivOfEq _ _ hrange)
    let F : ℕ → MvPolynomial (Fin 2) C := fun j => ePoly.symm (fA j)
    have hF_ev : ∀ j, MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K) (F j) = (fA j).1 := fun j =>
      congr_arg Subtype.val (ePoly.apply_symm_apply (fA j))
    let G : MvPolynomial (Fin 2) C :=
      ∑ j ∈ H.support, F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j)
    have hG_ev : MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K) G = 0 := by
      dsimp only [G]; rw [map_sum]
      calc ∑ j ∈ H.support, MvPolynomial.aeval (![D.u, D.v] : Fin 2 → K)
              (F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j))
          = ∑ j ∈ H.support, (fA j).1 * (D.u ^ (N - j) * D.v ^ j) := by
            refine Finset.sum_congr rfl fun j _ => by simp [hF_ev j]
        _ = ∑ j ∈ H.support, q0.1 * D.u ^ N * ((c j i).1 * D.t ^ j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
            rw [← hfA_eq j hj]; unfold lsh.t
            rw [div_pow]
            have hpow : D.u ^ N = D.u ^ (N - j) * D.u ^ j := by rw [← pow_add, Nat.sub_add_cancel hjle]
            rw [hpow]; field_simp [pow_ne_zero j D.ltN]
        _ = q0.1 * D.u ^ N * ∑ j ∈ H.support, (c j i).1 * D.t ^ j := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hsum_i i, mul_zero]
    have hG0 : G = 0 := (algebraicIndependent_iff.mp ctx.k5r) G hG_ev
    let degk : Fin 2 →₀ ℕ := Finsupp.single 0 (N - k) + Finsupp.single 1 k
    have hcoeff_degk : G.coeff degk = (F k).coeff 0 := by
      dsimp only [G]; rw [MvPolynomial.coeff_sum]
      have hterm : ∀ j ∈ H.support,
          (F j * (MvPolynomial.X (0 : Fin 2) ^ (N - j) * MvPolynomial.X (1 : Fin 2) ^ j)).coeff degk =
            if j = k then (F k).coeff 0 else 0 := by
        intro j hj
        have hmon : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) C) ^ (N - j) *
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) C) ^ j =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (N - j) + Finsupp.single (1 : Fin 2) j) (1 : C) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_mul_monomial']
        split_ifs with hle hjk hjk'
        · subst hjk
          have hsub0 : degk - (Finsupp.single (0 : Fin 2) (N - j) + Finsupp.single (1 : Fin 2) j) = 0 := tsub_self _
          rw [hsub0, mul_one]
        · have h0 := hle 0; simp [degk] at h0
          have h1 := hle 1; simp [degk] at h1
          have hjle : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
          have hkle : k ≤ N := Polynomial.le_natDegree_of_mem_supp k hk_supp
          exact absurd (by omega : j = k) hjk
        · subst hjk'; exact absurd le_rfl hle
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' H.support k, ite_eq_left hk_supp]
    have hFk_c0 : (F k).coeff 0 = 0 := by rw [← hcoeff_degk, hG0]; simp
    have hfAk_m0 : fA k ∈ ctx.m0 := by
      have hsumF : F k = ∑ d ∈ (F k).support, MvPolynomial.monomial d ((F k).coeff d) := MvPolynomial.as_sum (F k)
      have hfA_eq_sum : fA k = ePoly (F k) := (ePoly.apply_symm_apply (fA k)).symm
      rw [hfA_eq_sum, hsumF, map_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hd0 : d ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hd (h0 ▸ hFk_c0)
      have hex : ∃ idx : Fin 2, 1 ≤ d idx := by
        by_contra hall; push Not at hall
        exact hd0 (Finsupp.ext fun idx => by have := hall idx; simp at this ⊢; omega)
      obtain ⟨idx, hidx⟩ := hex
      have hd_split : MvPolynomial.monomial d ((F k).coeff d) =
          MvPolynomial.X idx * MvPolynomial.monomial (d - Finsupp.single idx 1) ((F k).coeff d) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congr_arg (fun e => MvPolynomial.monomial e ((F k).coeff d)) (Finsupp.ext fun j => ?_)
        by_cases hj : j = idx
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      rw [hd_split, map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      rw [ctx.ltm]
      fin_cases idx
      · change ePoly (MvPolynomial.X (0 : Fin 2)) ∈ _
        have hX0 : ePoly (MvPolynomial.X (0 : Fin 2)) = ⟨D.u, ctx.ltI⟩ := Subtype.ext (by simp [ePoly])
        rw [hX0]; exact Ideal.subset_span (Set.mem_insert _ _)
      · change ePoly (MvPolynomial.X (1 : Fin 2)) ∈ _
        have hX1 : ePoly (MvPolynomial.X (1 : Fin 2)) = ⟨D.v, ctx.ltP⟩ := Subtype.ext (by simp [ePoly])
        rw [hX1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [ctx.ltm, Ideal.mem_span_pair] at hfAk_m0
    obtain ⟨pA, qA, hpq⟩ := hfAk_m0
    have hq0_ne0 : q0.1 ≠ 0 := fun h0 => hq0_not (by rw [show q0 = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
    refine ⟨⟨pA.1 / q0.1, ctx.lsx ▸ ⟨pA, q0, hq0_not, rfl⟩⟩,
      ⟨qA.1 / q0.1, ctx.lsx ▸ ⟨qA, q0, hq0_not, rfl⟩⟩, ?_⟩
    have hval := congr_arg Subtype.val hpq
    change pA.1 * D.u + qA.1 * D.v = (fA k).1 at hval
    have h1 := hfA_eq k hk_supp
    apply mul_left_cancel₀ hq0_ne0
    rw [h1, ← hval]; field_simp [hq0_ne0]
  choose aA bA habA using hcki_mem
  rw [Ideal.mem_span_pair]
  refine ⟨∑ i : Fin ctx.r, ⟨(aA i).1, ctx.lsz (aA i).2⟩ * ctx.b i,
    ∑ i : Fin ctx.r, ⟨(bA i).1, ctx.lsz (bA i).2⟩ * ctx.b i, Subtype.ext ?_⟩
  change ((Subalgebra.val ctx.lsl) (∑ i : Fin ctx.r, _)) * D.u +
    ((Subalgebra.val ctx.lsl) (∑ i : Fin ctx.r, _)) * D.v = (H.coeff k).1
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, hc k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [habA i]
  change ((aA i).1 * (ctx.b i).1) * D.u + ((bA i).1 * (ctx.b i).1) * D.v =
    ((aA i).1 * D.u + (bA i).1 * D.v) * (ctx.b i).1
  ring
private lemma lsm(ctx:lse S E S' H' D)
  (g:Polynomial ctx.bd.Kt)(hg0:g.coeff 0≠0):
  ∃hgV:Polynomial.aeval D.u g∈ctx.bd.V0,
   IsUnit (⟨Polynomial.aeval D.u g,hgV⟩:ctx.bd.V0):=by
 have hpoly_V0:∀p:Polynomial ctx.bd.Kt,Polynomial.aeval D.u p∈ctx.bd.V0:=fun p=>by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact ctx.bd.V0.add_mem ha hb
  | monomial k c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   exact ctx.bd.V0.mul_mem (ctx.bd.lr0 c.2) (ctx.bd.V0.pow_mem ctx.bd.k8s k)
 refine⟨hpoly_V0 g, ?_⟩
 have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.lcL
 rw[←IsLocalRing.notMem_maximalIdeal];intro hm
 obtain⟨q,hq⟩:=Polynomial.X_dvd_iff.mpr (show(g-Polynomial.C (g.coeff 0)).coeff 0=0 by simp)
 have hsplit:g=Polynomial.C (g.coeff 0)+Polynomial.X*q:=by linear_combination hq
 have hu_mV0:(⟨D.u,ctx.bd.k8s⟩:ctx.bd.V0)∈maximalIdeal ctx.bd.V0:=
  ctx.bd.lr6 ▸ Ideal.subset_span rfl
 have hc_m:(⟨(g.coeff 0).1,ctx.bd.lr0 (g.coeff 0).2⟩:ctx.bd.V0)∈maximalIdeal ctx.bd.V0:=by
  have heq:(⟨(g.coeff 0).1,ctx.bd.lr0 (g.coeff 0).2⟩:ctx.bd.V0) =
    ⟨Polynomial.aeval D.u g,hpoly_V0 g⟩-⟨D.u,ctx.bd.k8s⟩*⟨Polynomial.aeval D.u q,hpoly_V0 q⟩:=by
   apply Subtype.ext
   have h1:=congr_arg (Polynomial.aeval D.u) hsplit
   rw[map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X] at h1
   change (g.coeff 0).1=Polynomial.aeval D.u g-D.u*Polynomial.aeval D.u q
   change Polynomial.aeval D.u g=(g.coeff 0).1+D.u*Polynomial.aeval D.u q at h1
   linear_combination -h1
  rw[heq];exact(maximalIdeal ctx.bd.V0).sub_mem hm ((maximalIdeal ctx.bd.V0).mul_mem_right _ hu_mV0)
 have hc_u:IsUnit (⟨(g.coeff 0).1,ctx.bd.lr0 (g.coeff 0).2⟩:ctx.bd.V0):=
  isUnit_iff_exists_inv.mpr ⟨⟨((g.coeff 0)⁻¹).1,ctx.bd.lr0 ((g.coeff 0)⁻¹).2⟩,
   Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hg0))⟩
 exact(IsLocalRing.notMem_maximalIdeal.mpr hc_u) hc_m
private lemma lsr(ctx:lse S E S' H' D)(z:ctx.bd.Kt):
  ∃p q:C[X],Polynomial.aeval D.t q≠0 ∧
   z.1=Polynomial.aeval D.t p/Polynomial.aeval D.t q:=by
 let F_t:IntermediateField C K:=
  { carrier:={y:K | ∃p q:C[X],Polynomial.aeval D.t q≠0 ∧
     y=Polynomial.aeval D.t p/Polynomial.aeval D.t q}
    zero_mem':=⟨0,1,by simp,by simp⟩
    one_mem':=⟨1,1,by simp,by simp⟩
    add_mem':=by
     rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
     refine⟨p1*q2+p2*q1,q1*q2,by rw[map_mul];exact mul_ne_zero hq1 hq2, ?_⟩
     simp only[map_add,map_mul];field_simp [hq1,hq2]
    mul_mem':=by
     rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
     exact⟨p1*p2,q1*q2,by rw[map_mul];exact mul_ne_zero hq1 hq2,by simp only[map_mul];ring⟩
    inv_mem':=by
     rintro _ ⟨p,q,hq,rfl⟩
     by_cases hp:Polynomial.aeval D.t p=0
     · rw[hp,zero_div,inv_zero];exact⟨0,1,by simp,by simp⟩
     · exact⟨q,p,hp,by rw[inv_div]⟩
    algebraMap_mem':=fun c=>⟨Polynomial.C c,1,by simp,by simp⟩ }
 have hKt_le:ctx.bd.Kt≤F_t:=by
  rw[ctx.bd.hKt];refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro y hy;rw[Set.mem_singleton_iff.mp hy]
  exact⟨Polynomial.X,1,by simp,by simp[lsh.t]⟩
 exact hKt_le z.2
private lemma lsn (ctx : lse S E S' H' D) (sC aC : ctx.C0) :
    ∃ (d : ctx.bd.V0) (_ : IsUnit d) (S_poly A_poly : Polynomial ctx.lsl),
      Polynomial.aeval D.t (S_poly.map (Subalgebra.val ctx.lsl).toRingHom) = d.1 * sC.1 ∧
      Polynomial.aeval D.t (A_poly.map (Subalgebra.val ctx.lsl).toRingHom) = d.1 * aC.1 := by
  let uR : ctx.lsl := ⟨D.u, ctx.ltM⟩
  obtain ⟨cs, hcs⟩ := (ctx.lsI sC.1).mp sC.2
  obtain ⟨ca, hca⟩ := (ctx.lsI aC.1).mp aC.2
  choose fs gs hgs0 hcs_eq using fun i => ctx.bd.lr5 (cs i)
  choose fa ga hga0 hca_eq using fun i => ctx.bd.lr5 (ca i)
  have hcoeff0_prod : ∀ (T : Finset (Fin ctx.r)) (g : Fin ctx.r → Polynomial ctx.bd.Kt),
      (∏ i ∈ T, g i).coeff 0 = ∏ i ∈ T, (g i).coeff 0 := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hiT ih => rw [Finset.prod_insert hiT, Finset.prod_insert hiT, Polynomial.mul_coeff_zero, ih]
  let Du_poly : Polynomial ctx.bd.Kt := (∏ i : Fin ctx.r, gs i) * (∏ i : Fin ctx.r, ga i)
  have hDu0 : Du_poly.coeff 0 ≠ 0 := by
    dsimp only [Du_poly]
    rw [Polynomial.mul_coeff_zero, hcoeff0_prod Finset.univ gs, hcoeff0_prod Finset.univ ga]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hgs0 i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hga0 i)
  obtain ⟨hDu_memV0, hDu_unitV0⟩ := ctx.lsm Du_poly hDu0
  let ps : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fs i * (∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)
  let pa : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fa i * (∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)
  have hps_eq : ∀ i, Polynomial.aeval D.u Du_poly * (cs i).1 = Polynomial.aeval D.u (ps i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.lsm (gs i) (hgs0 i)
    have hgs_ne0 : Polynomial.aeval D.u (gs i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (gs i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = gs i * ((∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)) := by
      dsimp only [Du_poly]; rw [← mul_assoc, Finset.mul_prod_erase Finset.univ gs (Finset.mem_univ i)]
    rw [hDu_split, hcs_eq i]; simp only [ps, map_mul]; field_simp [hgs_ne0]
  have hpa_eq : ∀ i, Polynomial.aeval D.u Du_poly * (ca i).1 = Polynomial.aeval D.u (pa i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.lsm (ga i) (hga0 i)
    have hga_ne0 : Polynomial.aeval D.u (ga i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (ga i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = ga i * ((∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)) := by
      dsimp only [Du_poly]; rw [mul_comm, ← mul_assoc, Finset.mul_prod_erase Finset.univ ga (Finset.mem_univ i)]
    rw [hDu_split, hca_eq i]; simp only [pa, map_mul]; field_simp [hga_ne0]
  let Mdeg : ℕ := max (Finset.univ.sup fun i => (ps i).natDegree) (Finset.univ.sup fun i => (pa i).natDegree) + 1
  choose ns ds hds_ne0 hps_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.lsr ((ps p.1).coeff p.2.1)
  choose na da hda_ne0 hpa_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.lsr ((pa p.1).coeff p.2.1)
  let Qpoly : C[X] := (∏ p : Fin ctx.r × Fin Mdeg, ds p) * (∏ p : Fin ctx.r × Fin Mdeg, da p)
  have hQt_ne0 : Polynomial.aeval D.t Qpoly ≠ 0 := by
    dsimp only [Qpoly]; rw [map_mul, map_prod, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => hds_ne0 p)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hda_ne0 p)
  have ht_Kt : D.t ∈ ctx.bd.Kt := ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hQt_Kt : Polynomial.aeval D.t Qpoly ∈ ctx.bd.Kt := by
    induction Qpoly using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => rw [map_add]; exact ctx.bd.Kt.add_mem h1 h2
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact ctx.bd.Kt.mul_mem (ctx.bd.Kt.algebraMap_mem c) (pow_mem ht_Kt k)
  let Qs : Fin ctx.r × Fin Mdeg → C[X] := fun p =>
    ns p * (∏ q ∈ Finset.univ.erase p, ds q) * (∏ q : Fin ctx.r × Fin Mdeg, da q)
  let Qa : Fin ctx.r × Fin Mdeg → C[X] := fun p =>
    na p * (∏ q ∈ Finset.univ.erase p, da q) * (∏ q : Fin ctx.r × Fin Mdeg, ds q)
  have hQs_ev : ∀ p : Fin ctx.r × Fin Mdeg,
      Polynomial.aeval D.t (Qs p) = Polynomial.aeval D.t Qpoly * ((ps p.1).coeff p.2.1).1 := fun p => by
    have hQ_split : Qpoly = ds p * ((∏ q ∈ Finset.univ.erase p, ds q) * (∏ q : Fin ctx.r × Fin Mdeg, da q)) := by
      dsimp only [Qpoly]; rw [← mul_assoc, Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ p)]
    rw [hQ_split, hps_frac p]; simp only [Qs, map_mul]; field_simp [hds_ne0 p]
  have hQa_ev : ∀ p : Fin ctx.r × Fin Mdeg,
      Polynomial.aeval D.t (Qa p) = Polynomial.aeval D.t Qpoly * ((pa p.1).coeff p.2.1).1 := fun p => by
    have hQ_split : Qpoly = da p * ((∏ q ∈ Finset.univ.erase p, da q) * (∏ q : Fin ctx.r × Fin Mdeg, ds q)) := by
      dsimp only [Qpoly]; rw [mul_comm, ← mul_assoc, Finset.mul_prod_erase Finset.univ da (Finset.mem_univ p)]
    rw [hQ_split, hpa_frac p]; simp only [Qa, map_mul]; field_simp [hda_ne0 p]
  let a7X : C[X] → Polynomial ctx.lsl := Polynomial.map (algebraMap C ctx.lsl)
  let S_poly : Polynomial ctx.lsl :=
    ∑ p : Fin ctx.r × Fin Mdeg, a7X (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  let A_poly : Polynomial ctx.lsl :=
    ∑ p : Fin ctx.r × Fin Mdeg, a7X (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  have hQt_unitV0 : IsUnit (⟨Polynomial.aeval D.t Qpoly, ctx.bd.lr0 hQt_Kt⟩ : ctx.bd.V0) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(Polynomial.aeval D.t Qpoly)⁻¹, ctx.bd.lr0 (ctx.bd.Kt.inv_mem hQt_Kt)⟩,
      Subtype.ext (mul_inv_cancel₀ hQt_ne0)⟩
  let d : ctx.bd.V0 := ⟨Polynomial.aeval D.t Qpoly, ctx.bd.lr0 hQt_Kt⟩ * ⟨Polynomial.aeval D.u Du_poly, hDu_memV0⟩
  refine ⟨d, hQt_unitV0.mul hDu_unitV0, S_poly, A_poly, ?_, ?_⟩
  · dsimp only [S_poly, d]; rw [Polynomial.map_sum, map_sum, hcs, Subalgebra.coe_mul, Finset.mul_sum]
    calc ∑ p : Fin ctx.r × Fin Mdeg,
          Polynomial.aeval D.t ((a7X (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.lsl).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((ps i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQs_ev (i, m)]
          congr 1
          dsimp only [a7X]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * (Polynomial.aeval D.u (ps i)) * (ctx.b i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdeg_lt : (ps i).natDegree < Mdeg := by
            dsimp only [Mdeg]
            exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun j => (ps j).natDegree) (Finset.mem_univ i)) (le_max_left _ _))
          rw [Polynomial.aeval_eq_sum_range' hdeg_lt, ← Fin.sum_univ_eq_sum_range,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [Algebra.smul_def]
            change (Polynomial.aeval D.t Qpoly * ((ps i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) =
              Polynomial.aeval D.t Qpoly * (((ps i).coeff m.1).1 * D.u ^ m.1) * (ctx.b i).1
            ring
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * Polynomial.aeval D.u Du_poly * ((cs i).1 * (ctx.b i).1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hps_eq i]; ring
  · dsimp only [A_poly, d]; rw [Polynomial.map_sum, map_sum, hca, Subalgebra.coe_mul, Finset.mul_sum]
    calc ∑ p : Fin ctx.r × Fin Mdeg,
          Polynomial.aeval D.t ((a7X (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.lsl).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((pa i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQa_ev (i, m)]
          congr 1
          dsimp only [a7X]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * (Polynomial.aeval D.u (pa i)) * (ctx.b i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hdeg_lt : (pa i).natDegree < Mdeg := by
            dsimp only [Mdeg]
            exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun j => (pa j).natDegree) (Finset.mem_univ i)) (le_max_right _ _))
          rw [Polynomial.aeval_eq_sum_range' hdeg_lt, ← Fin.sum_univ_eq_sum_range,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [Algebra.smul_def]
            change (Polynomial.aeval D.t Qpoly * ((pa i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) =
              Polynomial.aeval D.t Qpoly * (((pa i).coeff m.1).1 * D.u ^ m.1) * (ctx.b i).1
            ring
      _ = ∑ i : Fin ctx.r, Polynomial.aeval D.t Qpoly * Polynomial.aeval D.u Du_poly * ((ca i).1 * (ctx.b i).1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← hpa_eq i]; ring
private lemma lsi(ctx:lse S E S' H' D)(x:ctx.lsl)(hx_M1:x∈ctx.M1):
  let u1:ctx.R1:=⟨D.u,ctx.ltL⟩
  let v1:ctx.R1:=⟨D.v,ctx.ltS⟩
  have:ctx.M1.IsPrime:=ctx.lsO.isPrime
  (⟨x.1,ctx.hR1 ▸ k7z ctx.lsl ctx.M1 x.2⟩:ctx.R1)∈Ideal.span ({u1,v1}:Set ctx.R1):=by
 intro u1 v1 hM1p
 have:ctx.N1.IsPrime:=ctx.lsQ.isPrime
 have hC01_E:ctx.C01=E.1:=ctx.lsf
 let uR:ctx.lsl:=⟨D.u,ctx.ltM⟩
 let vR:ctx.lsl:=⟨D.v,ctx.ltT⟩
 have hx_mE:(⟨x.1,ctx.ls5 x.2⟩:E.1)∈maximalIdeal E.1:=by
  rw[ctx.lsN] at hx_M1;exact hx_M1
 have hdiv_memE:x.1/D.u∈E.1:=by
  by_cases hx0:x.1=0
  · rw[hx0,zero_div];exact E.1.zero_mem
  · have hpos:0<k6Q E.1 x.1:=(k67 E.1 hx0).mpr ⟨ctx.ls5 x.2,hx_mE⟩
    have hnn:0≤k6Q E.1 (x.1/D.u):=by
     rw[k6Z E.1 hx0 D.ltN,show k6Q E.1 D.u=1 from D.ltz];omega
    exact(k64 E.1 (div_ne_zero hx0 D.ltN)).mp hnn
 have hdiv_C01:x.1/D.u∈k7A ctx.C0 ctx.N1:=ctx.lsG ▸ (hC01_E ▸ hdiv_memE)
 obtain⟨aC,sC,hsC_not,hx_eq_as⟩:=hdiv_C01
 have hsC0:sC.1≠0:=fun h0=>hsC_not (by rw[show sC=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
 have hrel0:sC.1*x.1=D.u*aC.1:=by
  have h1:=congr_arg (· * (D.u*sC.1)) hx_eq_as
  field_simp [D.ltN,hsC0] at h1
  linear_combination h1
 obtain⟨d,hd_unit,S_poly,A_poly,hS_eval,hA_eval⟩:=ctx.lsn sC aC
 have heval_sum:∀P:Polynomial ctx.lsl,
   ∑j∈P.support,(P.coeff j).1*D.t^j=Polynomial.aeval D.t (P.map (Subalgebra.val ctx.lsl).toRingHom):=fun P=>by
  rw[Polynomial.aeval_def,Polynomial.eval₂_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  rfl
 let H:Polynomial ctx.lsl:=S_poly*Polynomial.C x-Polynomial.C uR*A_poly
 have hH0: ∑j∈H.support,(H.coeff j).1*D.t^j=0:=by
  rw[heval_sum H]
  dsimp only[H]
  rw[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,
   map_sub,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,hS_eval,hA_eval]
  change (d.1*sC.1)*x.1-D.u*(d.1*aC.1)=0
  linear_combination d.1*hrel0
 have hH_coeff:=ctx.lso H hH0
 have ht_Kt:D.t∈ctx.bd.Kt:=ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
 have hex_j0:∃j0:ℕ,S_poly.coeff j0∉ctx.M1:=by
  by_contra hall;push Not at hall
  have hS_in_N1:(⟨d.1*sC.1,ctx.C0.mul_mem (ctx.ls9 d.2) sC.2⟩:ctx.C0)∈ctx.N1:=by
   have hval_eq:(⟨d.1*sC.1,ctx.C0.mul_mem (ctx.ls9 d.2) sC.2⟩:ctx.C0) =
     ∑j∈S_poly.support,⟨(S_poly.coeff j).1,ctx.ls4 (S_poly.coeff j).2⟩ *
      ⟨D.t,ctx.ls9 (ctx.bd.lr0 ht_Kt)⟩^j:=by
    apply Subtype.ext
    change d.1*sC.1=(Subalgebra.val ctx.C0) (∑j∈S_poly.support,_)
    rw[←hS_eval, ←heval_sum S_poly,map_sum]
    refine Finset.sum_congr rfl fun j _=>by simp
   rw[hval_eq]
   refine Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ ?_
   have hj:=hall j
   rw[ctx.lsN] at hj
   rw[ctx.lsP];exact hj
  have hd_notN1:(⟨d.1,ctx.ls9 d.2⟩:ctx.C0)∉ctx.N1:=by
   intro hmem
   obtain⟨uV,huV⟩:=hd_unit
   have hunit:IsUnit (⟨d.1,ctx.ls9 d.2⟩:ctx.C0):=
    isUnit_iff_exists_inv.mpr ⟨⟨(uV⁻¹:ctx.bd.V0ˣ).1.1,ctx.ls9 (uV⁻¹:ctx.bd.V0ˣ).1.2⟩,
     Subtype.ext (by
      have h1:=congr_arg Subtype.val uV.mul_inv
      have h2:uV.1.1=d.1:=congr_arg Subtype.val huV
      change d.1*(uV⁻¹:ctx.bd.V0ˣ).1.1=1
      rw[←h2];exact h1)⟩
   exact ctx.lsQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  exact ctx.lsQ.isPrime.mul_notMem hd_notN1 hsC_not hS_in_N1
 obtain⟨j0,hj0_not⟩:=hex_j0
 have hcoeff_j0:S_poly.coeff j0*x-uR*A_poly.coeff j0∈Ideal.span ({uR,vR}:Set ctx.lsl):=by
  have h1:=hH_coeff j0
  dsimp only[H] at h1
  simpa[Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul] using h1
 have hsx_mem:S_poly.coeff j0*x∈Ideal.span ({uR,vR}:Set ctx.lsl):=by
  have hadd:=Ideal.add_mem _ hcoeff_j0
   (Ideal.mul_mem_right (A_poly.coeff j0) _ (Ideal.subset_span (Set.mem_insert uR {vR})))
  simpa using hadd
 rw[Ideal.mem_span_pair] at hsx_mem
 obtain⟨p1,q1,hpq1⟩:=hsx_mem
 rw[Ideal.mem_span_pair]
 have hs0:(S_poly.coeff j0).1≠0:=fun h0=>
  hj0_not (by rw[show S_poly.coeff j0=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
 refine⟨⟨p1.1/(S_poly.coeff j0).1,ctx.hR1 ▸ ⟨p1,S_poly.coeff j0,hj0_not,rfl⟩⟩,
  ⟨q1.1/(S_poly.coeff j0).1,ctx.hR1 ▸ ⟨q1,S_poly.coeff j0,hj0_not,rfl⟩⟩,Subtype.ext ?_⟩
 have hval:=congr_arg Subtype.val hpq1
 change p1.1*D.u+q1.1*D.v=(S_poly.coeff j0).1*x.1 at hval
 change (p1.1/(S_poly.coeff j0).1)*D.u+(q1.1/(S_poly.coeff j0).1)*D.v=x.1
 apply mul_left_cancel₀ hs0
 rw[←hval];field_simp [hs0]
theorem lsk(ctx:lse S E S' H' D):
  let u1:ctx.R1:=⟨D.u,ctx.ltL⟩
  let v1:ctx.R1:=⟨D.v,ctx.ltS⟩
  have:IsLocalRing ctx.R1:=ctx.ls0
  maximalIdeal ctx.R1=Ideal.span ({u1,v1}:Set ctx.R1) ∧
   ∀x:ctx.R1, ∃c:C,x-algebraMap C ctx.R1 c∈Ideal.span ({u1,v1}:Set ctx.R1):=by
 intro u1 v1 hlocR1
 have:ctx.M1.IsPrime:=ctx.lsO.isPrime
 have:ctx.M1.IsMaximal:=ctx.lsO
 let uR:ctx.lsl:=⟨D.u,ctx.ltM⟩
 let vR:ctx.lsl:=⟨D.v,ctx.ltT⟩
 have huv_le_max:Ideal.span ({u1,v1}:Set ctx.R1)≤ maximalIdeal ctx.R1:=by
  rw[Ideal.span_le];rintro y (rfl | rfl)
  · rw[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    have hinvE:D.u⁻¹∈E.1:=by
     obtain⟨w,hw⟩:=hu
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=D.u:=congr_arg Subtype.val hw
     have hwinv:(w⁻¹:ctx.R1ˣ).1.1=D.u⁻¹:=by
      apply mul_left_cancel₀ D.ltN;rw[mul_inv_cancel₀ D.ltN, ←h2];exact h1
     rw[←hwinv];exact ctx.ls1 (w⁻¹:ctx.R1ˣ).1.2
    have h1:0≤k6Q E.1 D.u⁻¹:=(k64 E.1 (inv_ne_zero D.ltN)).mpr hinvE
    rw[k62 E.1 D.u,show k6Q E.1 D.u=1 from D.ltz] at h1;omega
  · rw[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    have hinvE:D.v⁻¹∈E.1:=by
     obtain⟨w,hw⟩:=hu
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=D.v:=congr_arg Subtype.val hw
     have hwinv:(w⁻¹:ctx.R1ˣ).1.1=D.v⁻¹:=by
      apply mul_left_cancel₀ D.ltU;rw[mul_inv_cancel₀ D.ltU, ←h2];exact h1
     rw[←hwinv];exact ctx.ls1 (w⁻¹:ctx.R1ˣ).1.2
    have h1:0≤k6Q E.1 D.v⁻¹:=(k64 E.1 (inv_ne_zero D.ltU)).mpr hinvE
    rw[k62 E.1 D.v,show k6Q E.1 D.v=1 from D.ltA] at h1;omega
 have lr6:maximalIdeal ctx.R1=Ideal.span ({u1,v1}:Set ctx.R1):=by
  apply le_antisymm _ huv_le_max
  intro y hy
  have hy':y.1∈k7A ctx.lsl ctx.M1:=ctx.hR1 ▸ y.2
  obtain⟨a,s,hs_not,hy_eq⟩:=hy'
  have ha_M1:a∈ctx.M1:=by
   by_contra ha_not
   have hy_unit:IsUnit y:=isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/a.1,ctx.hR1 ▸ ⟨s,a,ha_not,rfl⟩⟩,Subtype.ext (by
     have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
     change y.1*(s.1/a.1)=1;rw[hy_eq];field_simp [ha0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
  have ha_uv:=ctx.lsi a ha_M1
  have hs_inv:(⟨s.1⁻¹,ctx.hR1 ▸ ⟨1,s,hs_not,by simp[one_div]⟩⟩:ctx.R1) *
    ⟨a.1,ctx.hR1 ▸ k7z ctx.lsl ctx.M1 a.2⟩=y:=Subtype.ext (by
   change s.1⁻¹*a.1=y.1;rw[hy_eq,div_eq_inv_mul])
  rw[←hs_inv]
  exact Ideal.mul_mem_left _ _ ha_uv
 refine⟨lr6,fun y=> ?_⟩
 have huM1:uR∈ctx.M1:=by
  rw[ctx.lsN]
  exact((k67 E.1 D.ltN).mp (by rw[show k6Q E.1 D.u=1 from D.ltz];omega)).2
 have hvM1:vR∈ctx.M1:=by
  rw[ctx.lsN]
  exact((k67 E.1 D.ltU).mp (by rw[show k6Q E.1 D.v=1 from D.ltA];omega)).2
 have hy_mem:y.1∈k7A ctx.lsl ctx.M1:=ctx.hR1 ▸ y.2
 obtain⟨a,s,hs_not,hy_eq⟩:=hy_mem
 obtain⟨ca,hca⟩:=ctx.ltB ctx.M1 huM1 hvM1 a
 obtain⟨cs,hcs⟩:=ctx.ltB ctx.M1 huM1 hvM1 s
 have hcs0:cs≠0:=fun h0=>hs_not (by simpa[h0] using hcs)
 refine⟨ca/cs, ?_⟩
 have hnum_M1:a-algebraMap C ctx.lsl (ca/cs)*s∈ctx.M1:=by
  have heq:a-algebraMap C ctx.lsl (ca/cs)*s =
    (a-algebraMap C ctx.lsl ca)-algebraMap C ctx.lsl (ca/cs)*(s-algebraMap C ctx.lsl cs):=by
   rw[mul_sub, ←map_mul,div_mul_cancel₀ _ hcs0];ring
  rw[heq];exact ctx.M1.sub_mem hca (ctx.M1.mul_mem_left _ hcs)
 have hsub_eq:y-algebraMap C ctx.R1 (ca/cs) =
   ⟨s.1⁻¹,ctx.hR1 ▸ ⟨1,s,hs_not,by simp[one_div]⟩⟩ *
   ⟨(a-algebraMap C ctx.lsl (ca/cs)*s).1,
    ctx.hR1 ▸ k7z ctx.lsl ctx.M1 (a-algebraMap C ctx.lsl (ca/cs)*s).2⟩:=Subtype.ext (by
  have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
  change y.1-algebraMap C K (ca/cs)=s.1⁻¹*(a.1-algebraMap C K (ca/cs)*s.1)
  rw[hy_eq];field_simp [hs0])
 rw[hsub_eq]
 exact Ideal.mul_mem_left _ _ (ctx.lsi _ hnum_M1)
end lse
end BlowupNorm
end
end lsg

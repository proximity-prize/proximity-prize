-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart059
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lv3
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing
open k4t gfm gfn gfq
open k8T gfo lcD
open geV lvB
section PolyRoot
theorem lwy {C:Type*} [Field C] [IsAlgClosed C]
  {p:ℕ} (_:p.Prime) [CharP C p]
  {φ:C[X]} (hφ_ne0:φ≠0) (hφ_deg:φ.natDegree<p)
  {w₀:C} (hw₀_ne0:w₀≠0) (hφ0:φ.eval 0=0) (hφw₀:φ.eval w₀=0):
  ∃w₁:C,φ.eval w₁≠0∧φ.derivative.eval w₁=0:=by
 have hsplit:φ.Splits:=IsAlgClosed.splits φ
 have hfac:φ=Polynomial.C φ.leadingCoeff*(φ.roots.map (fun a=>Polynomial.X-Polynomial.C a)).prod:=
  hsplit.eq_prod_roots
 let s:Finset C:=φ.roots.toFinset
 let e:C→ℕ:=fun a=>φ.roots.count a
 have hs_mem:∀a:C,a∈s↔φ.eval a=0:=fun a=>by
  simp only[s,Multiset.mem_toFinset,Polynomial.mem_roots hφ_ne0,Polynomial.IsRoot.def]
 have he_pos:∀a∈s,1≤e a:=fun a ha=>
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
 have h0_s:(0:C)∈s:=(hs_mem 0).mpr hφ0
 have hw₀_s:w₀∈s:=(hs_mem w₀).mpr hφw₀
 have hs_card:2≤ s.card:=by
  have hsub:({0,w₀}:Finset C)⊆s:=by
   intro x hx;simp only[Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl | rfl;exact h0_s;exact hw₀_s
  calc 2=({0,w₀}:Finset C).card:=(Finset.card_pair hw₀_ne0.symm).symm
   _≤ s.card:=Finset.card_le_card hsub
 have hsum_e: ∑a∈s,e a=φ.natDegree:=by
  have hcard:φ.roots.card=φ.natDegree:=hsplit.natDegree_eq_card_roots.symm
  rw[←hcard];exact(Multiset.toFinset_sum_count_eq φ.roots)
 have hprod_eq:(φ.roots.map (fun a=>Polynomial.X-Polynomial.C a)).prod =
   ∏a∈s,(Polynomial.X-Polynomial.C a)^(e a):=
  Finset.prod_multiset_map_count φ.roots _
 have hφ_prod:φ=Polynomial.C φ.leadingCoeff * ∏a∈s,(Polynomial.X-Polynomial.C a)^(e a):=by
  conv_lhs=>rw[hfac,hprod_eq]
 let Q:C[X]:= ∑a∈s,Polynomial.C (e a:C) * ∏b∈s.erase a,(Polynomial.X-Polynomial.C b)
 have hder_eq:φ.derivative =
   Polynomial.C φ.leadingCoeff*(∏a∈s,(Polynomial.X-Polynomial.C a)^(e a-1))*Q:=by
  have hder_prod:∀(t:Finset C) (f:C→ C[X]),
    (∏a∈t,f a).derivative= ∑a∈t,(f a).derivative * ∏b∈t.erase a,f b:=by
   intro t f
   induction t using Finset.cons_induction with
   | empty=>simp
   | cons a t ha ih=>
    rw[Finset.prod_cons,Polynomial.derivative_mul,ih,Finset.sum_cons,Finset.erase_cons,
     Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb=> ?_
    have hba:b≠a:=fun h=>ha (h ▸ hb)
    rw[Finset.cons_eq_insert,Finset.erase_insert_of_ne hba.symm,
     Finset.prod_insert (fun h=>ha (Finset.mem_of_mem_erase h))]
    ring
  conv_lhs=>rw[hφ_prod]
  rw[Polynomial.derivative_C_mul,hder_prod s (fun a=>(Polynomial.X-Polynomial.C a)^(e a)),
   mul_assoc]
  congr 1
  rw[Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha=> ?_
  have hea:1≤e a:=he_pos a ha
  rw[Polynomial.derivative_pow,Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
   sub_zero,mul_one]
  have hsplit_s: ∏b∈s,(Polynomial.X-Polynomial.C b)^(e b-1) =
    (Polynomial.X-Polynomial.C a)^(e a-1) * ∏b∈s.erase a,(Polynomial.X-Polynomial.C b)^(e b-1):=
   (Finset.mul_prod_erase s _ ha).symm
  have hsplit_er: ∏b∈s.erase a,(Polynomial.X-Polynomial.C b)^(e b) =
    (∏b∈s.erase a,(Polynomial.X-Polynomial.C b)^(e b-1)) *
    (∏b∈s.erase a,(Polynomial.X-Polynomial.C b)):=by
   rw[←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun b hb=> ?_
   have heb:1≤e b:=he_pos b (Finset.mem_of_mem_erase hb)
   rw[←pow_succ,Nat.sub_add_cancel heb]
  rw[hsplit_s,hsplit_er];ring
 have hQ_coeff:Q.coeff (s.card-1)=(φ.natDegree:C):=by
  dsimp only[Q]
  rw[←Polynomial.lcoeff_apply,map_sum]
  simp_rw [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul]
  have hmon:∀a∈s,(∏b∈s.erase a,(Polynomial.X-Polynomial.C b)).coeff (s.card-1)=1:=fun a ha=>by
   have hcard_er:(s.erase a).card=s.card-1:=Finset.card_erase_of_mem ha
   have hmonic:(∏b∈s.erase a,(Polynomial.X-Polynomial.C b)).Monic:=
    Polynomial.monic_prod_of_monic _ _ fun b _=>Polynomial.monic_X_sub_C b
   have hdeg:(∏b∈s.erase a,(Polynomial.X-Polynomial.C b)).natDegree=s.card-1:=by
    rw[Polynomial.natDegree_prod_of_monic _ _ (fun b _=>Polynomial.monic_X_sub_C b)]
    simp[hcard_er]
   rw[←hdeg,hmonic.coeff_natDegree]
  calc ∑a∈s,(e a:C)*(∏b∈s.erase a,(Polynomial.X-Polynomial.C b)).coeff (s.card-1)
    = ∑a∈s,(e a:C)*1:=Finset.sum_congr rfl fun a ha=>by rw[hmon a ha]
   _=((∑a∈s,e a:ℕ):C):=by simp
   _=(φ.natDegree:C):=by rw[hsum_e]
 have hdeg_pos:0<φ.natDegree:=by
  have:2≤ ∑a∈s,e a:=by
   calc 2≤ s.card:=hs_card
    _= ∑_∈s,1:=by simp
    _≤ ∑a∈s,e a:=Finset.sum_le_sum fun a ha=>he_pos a ha
  omega
 have hdeg_ne0:(φ.natDegree:C)≠0:=by
  rw[ne_eq,CharP.cast_eq_zero_iff C p φ.natDegree]
  exact Nat.not_dvd_of_pos_of_lt hdeg_pos hφ_deg
 have hQ_ne0:Q≠0:=fun h0=>hdeg_ne0 (by rw[←hQ_coeff,h0,Polynomial.coeff_zero])
 have hQ_deg:1≤Q.natDegree:=by
  have hle:s.card-1≤Q.natDegree:=Polynomial.le_natDegree_of_ne_zero (by rwa[hQ_coeff])
  omega
 obtain⟨w₁,hw₁⟩:=IsAlgClosed.exists_root Q (by
  rw[Polynomial.degree_eq_natDegree hQ_ne0];exact Nat.cast_ne_zero.mpr (by omega))
 rw[Polynomial.IsRoot.def] at hw₁
 refine⟨w₁, ?_, ?_⟩
 · intro hφw₁
   have hw₁_s:w₁∈s:=(hs_mem w₁).mpr hφw₁
   have hQ_eval:Q.eval w₁=(e w₁:C) * ∏b∈s.erase w₁,(w₁-b):=by
    dsimp only[Q]
    change (Polynomial.evalRingHom w₁) (∑a∈s,_)=_
    rw[map_sum,Finset.sum_eq_single w₁]
    · simp[Polynomial.eval_prod]
    · intro a ha haw₁
      change (Polynomial.C (e a:C) * ∏b∈s.erase a,(Polynomial.X-Polynomial.C b)).eval w₁=0
      rw[Polynomial.eval_mul,Polynomial.eval_prod,
       Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haw₁.symm,hw₁_s⟩) (by simp),mul_zero]
    · intro hnot;exact absurd hw₁_s hnot
   have he_lt:e w₁<p:=by
    have:e w₁≤ ∑a∈s,e a:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hw₁_s
    omega
   have he_ne0:(e w₁:C)≠0:=by
    rw[ne_eq,CharP.cast_eq_zero_iff C p (e w₁)]
    exact Nat.not_dvd_of_pos_of_lt (he_pos w₁ hw₁_s) he_lt
   have lcM: ∏b∈s.erase w₁,(w₁-b)≠0:=
    Finset.prod_ne_zero_iff.mpr fun b hb=>sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
   exact mul_ne_zero he_ne0 lcM (hQ_eval.symm.trans hw₁)
 · rw[hder_eq,Polynomial.eval_mul,hw₁,mul_zero]
end PolyRoot
section DerivBlowup
variable {C K:Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
omit [IsAlgClosed C] in
lemma lwb {B:Subalgebra C K} {q:Ideal B} [q.IsPrime]
  (D:Derivation C K K) (hD:∀b:B,D b.1∈B):
  ∀f:k7A B q,D f.1∈k7A B q:=by
 intro f
 obtain⟨a,s,hs,hf⟩:=f.2
 have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact q.zero_mem)
 have hdiv:D (a.1/s.1)=(s.1*D a.1-a.1*D s.1)/(s.1*s.1):=by
  rw[div_eq_mul_inv,D.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp [hs0];ring
 rw[hf,hdiv]
 refine⟨s*⟨D a.1,hD a⟩-a*⟨D s.1,hD s⟩,s*s,
  (inferInstance:q.IsPrime).mul_notMem hs hs, ?_⟩
 push_cast;rfl
lemma lv7 (S:k6J C K)
  (P:S.toProjModel.k6E) {x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (D:Derivation C K K)
  (hDP:∀a:P.1, ∃b:P.1,D a.1=x.1*b.1)
  (hDw:D (u.1/x.1)=1):
  (∀f:k84 P x u,D f.1∈k84 P x u) ∧
  (∀(f:k84 P x u) (hfD:D f.1∈k84 P x u),
   k8Y S P hmax ⟨D f.1,hfD⟩=(k8Y S P hmax f).derivative):=by
 let B:=k84 P x u
 let xB:B:=⟨x.1,k9z P x u x.2⟩
 let wB:B:=⟨u.1/x.1,k9i P x u⟩
 have hB_mem:∀F:P.1[X],D (k8U P x u F).1∈B ∧
   ∀hD:D (k8U P x u F).1∈B,
    k8Y S P hmax ⟨D (k8U P x u F).1,hD⟩ =
     (k8Y S P hmax (k8U P x u F)).derivative:=by
  intro F
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂=>
   have hm:D (k8U P x u (F₁+F₂)).1∈B:=by
    rw[map_add,Subalgebra.coe_add,map_add];exact B.add_mem h₁.1 h₂.1
   refine⟨hm,fun hD=> ?_⟩
   have hsum:(⟨D (k8U P x u (F₁+F₂)).1,hD⟩:B) =
     ⟨D (k8U P x u F₁).1,h₁.1⟩+⟨D (k8U P x u F₂).1,h₂.1⟩:=by
    apply Subtype.ext;dsimp only;rw[map_add,Subalgebra.coe_add,map_add];rfl
   rw[hsum,map_add,h₁.2 h₁.1,h₂.2 h₂.1,map_add,map_add,Polynomial.derivative_add]
  | monomial n a=>
   have hpoly_val:(k8U P x u (Polynomial.monomial n a)).1=a.1*(u.1/x.1)^n:=by
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    simp[k8U]
   obtain⟨b,hb⟩:=hDP a
   have hder_val:D (a.1*(u.1/x.1)^n) =
     x.1*b.1*(u.1/x.1)^n+a.1*(n:K)*(u.1/x.1)^(n-1):=by
    rw[D.leibniz,D.leibniz_pow,hDw,hb,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,mul_one];ring
   have hm:D (k8U P x u (Polynomial.monomial n a)).1∈B:=by
    rw[hpoly_val,hder_val]
    exact B.add_mem (B.mul_mem (B.mul_mem xB.2 (k9z P x u b.2)) (pow_mem wB.2 n))
     (B.mul_mem (B.mul_mem (k9z P x u a.2) (B.natCast_mem n)) (pow_mem wB.2 (n-1)))
   refine⟨hm,fun hD=> ?_⟩
   have hterm1:k8Y S P hmax (xB*⟨b.1,k9z P x u b.2⟩*wB^n)=0:=by
    have hx0:k8Y S P hmax xB=0:=by
     rw[←RingHom.mem_ker,k80 S P hmax]
     exact Ideal.subset_span rfl
    rw[map_mul,map_mul,hx0,zero_mul,zero_mul]
   have hEqB:(⟨D (k8U P x u (Polynomial.monomial n a)).1,hD⟩:B) =
     xB*⟨b.1,k9z P x u b.2⟩*wB^n +
      ⟨a.1,k9z P x u a.2⟩*(n:B)*wB^(n-1):=by
    apply Subtype.ext;dsimp only;rw[hpoly_val,hder_val];push_cast;rfl
   rw[hEqB,map_add,hterm1,zero_add,map_mul,map_mul,map_pow,map_natCast,
    k81 S P hmax a,k83 S P hmax]
   rw[k8Z S P hmax,Polynomial.map_monomial,
    ←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow]
   change Polynomial.C (P.ev a)*(n:C[X])*Polynomial.X^(n-1) =
    Polynomial.C (P.ev a*(n:C))*Polynomial.X^(n-1)
   rw[Polynomial.C_mul,map_natCast]
 refine⟨fun f=> ?_,fun f hfD=> ?_⟩
 · obtain⟨F,rfl⟩:=k8W P x u f
   exact(hB_mem F).1
 · obtain⟨F,rfl⟩:=k8W P x u f
   exact(hB_mem F).2 hfD
end DerivBlowup
section BlowupChain
variable {C K:Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
variable [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K]
lemma lww {R:Type*} [CommRing R] {f₁ f₂:R} (g:R)
  (h:Associated f₁ f₂):
  k4t.k4H R f₁ g=k4t.k4H R f₂ g:=by
 unfold k4t.k4H
 obtain⟨u,rfl⟩:=h
 have hsp1:Ideal.span ({f₁}:Set R)=Ideal.span ({f₁*(u:R)}:Set R):=by
  apply le_antisymm
  · rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact⟨(u⁻¹:Rˣ).1,by rw[mul_assoc,Units.mul_inv,mul_one]⟩
  · rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact⟨u,rfl⟩
 have hsp:Ideal.span ({f₁,g}:Set R)=Ideal.span ({f₁*(u:R),g}:Set R):=by
  rw[k97,k97,hsp1]
 rw[hsp]
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma lv8 (S:k6J C K)
  (P:S.toProjModel.k6E) {x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (D_u:S.toProjModel.gfg) (hPu:P.k7O D_u)
  (hDu_eq:(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom=Ideal.span ({u}:Set P.1)):
  let S':=k89 S P
  let hdom:=k9e S P
  let Ds:=laa S' S hdom D_u
  let E:=k9n S P
  let B:=k84 P x u
  ∃(P₀:S'.toProjModel.k6E) (hB_le:B≤P₀.1)
   (_:∃(hQ:(Ideal.span ({(⟨x.1,k9z P x u x.2⟩:B),
     ⟨u.1/x.1,k9i P x u⟩}:Set B)).IsMaximal),
    P₀.1= @k7A C K _ _ _ B _ hQ.isPrime)
   (hP₀_Ds:P₀.k7O Ds) (hP₀_E:P₀.k7O E),
   let x₀:P₀.1:=⟨x.1,hB_le (k9z P x u x.2)⟩
   let w₀:P₀.1:=⟨u.1/x.1,hB_le (k9i P x u)⟩
   k8B hdom P₀=P ∧
   maximalIdeal P₀.1=Ideal.span ({x₀,w₀}:Set P₀.1) ∧
   (∀Q:S'.toProjModel.k6E,(Q.k7O Ds∧Q.k7O E)↔Q=P₀) ∧
   ((maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom=Ideal.span ({x₀}:Set P₀.1)) ∧
   ((maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom=Ideal.span ({w₀}:Set P₀.1)):=by
 dsimp only
 let S':=k89 S P
 let hdom:=k9e S P
 let Ds:=laa S' S hdom D_u
 let E:=k9n S P
 let B:=k84 P x u
 let xB:B:=⟨x.1,k9z P x u x.2⟩
 let wB:B:=⟨u.1/x.1,k9i P x u⟩
 have hQ_eq0:Ideal.span ({xB,wB-algebraMap C B 0}:Set B)=Ideal.span ({xB,wB}:Set B):=by
  rw[map_zero,sub_zero]
 obtain⟨hQ0,P₀,hP₀_eq,hP_le_P₀⟩:=k87 S P hmax 0
 have hQ:(Ideal.span ({xB,wB}:Set B)).IsMaximal:=hQ_eq0 ▸ hQ0
 have hP₀_loc:P₀.1= @k7A C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=by
  rw[hP₀_eq];congr 1
 have hB_le:B≤P₀.1:=by
  rw[hP₀_loc];exact @k7z C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime
 let x₀:P₀.1:=⟨x.1,hB_le xB.2⟩
 let w₀:P₀.1:=⟨u.1/x.1,hB_le wB.2⟩
 have hx0:x≠0:=(k4s.k4P hmax).1
 have hx1:x.1≠0:=fun h0=>hx0 (Subtype.ext h0)
 have hmax_swap:maximalIdeal P.1=Ideal.span ({u,x}:Set P.1):=by rw[hmax,Set.pair_comm]
 have hu0:u≠0:=(k4s.k4P hmax_swap).1
 have hu1:u.1≠0:=fun h0=>hu0 (Subtype.ext h0)
 have hmax₀:maximalIdeal P₀.1=Ideal.span ({x₀,w₀}:Set P₀.1):=by
  have:(Ideal.span ({xB,wB}:Set B)).IsPrime:=hQ.isPrime
  apply le_antisymm
  · intro f hf
    have hf_loc:f.1∈ @k7A C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=
     hP₀_loc ▸ f.2
    obtain⟨a,s,hs,hf_eq⟩:=hf_loc
    have ha_in:a∈Ideal.span ({xB,wB}:Set B):=by
     by_contra ha_not
     have hinv_mem:f.1⁻¹∈P₀.1:=
      (Set.ext_iff.mp (congr_arg SetLike.coe hP₀_loc) f.1⁻¹).mpr (by
       rw[hf_eq,inv_div]
       exact⟨s,a,ha_not,rfl⟩)
     have hunit:IsUnit f:=isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹,hinv_mem⟩,Subtype.ext (by
      change f.1*f.1⁻¹=1
      rw[hf_eq]
      have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact Ideal.zero_mem _)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact Ideal.zero_mem _)
      exact mul_inv_cancel₀ (div_ne_zero ha0 hs0))⟩
     exact((IsLocalRing.mem_maximalIdeal _).mp hf) hunit
    rw[Ideal.mem_span_pair] at ha_in
    obtain⟨c₁,c₂,hc⟩:=ha_in
    have hc1_mem:c₁.1/s.1∈P₀.1:=hP₀_loc.symm ▸ ⟨c₁,s,hs,rfl⟩
    have hc2_mem:c₂.1/s.1∈P₀.1:=hP₀_loc.symm ▸ ⟨c₂,s,hs,rfl⟩
    rw[Ideal.mem_span_pair]
    refine⟨⟨c₁.1/s.1,hc1_mem⟩,⟨c₂.1/s.1,hc2_mem⟩, ?_⟩
    apply Subtype.ext
    have hcoe:=congr_arg Subtype.val hc
    rw[Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul] at hcoe
    rw[Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,hf_eq, ←hcoe]
    change (c₁.1/s.1)*x.1+(c₂.1/s.1)*(u.1/x.1)=(c₁.1*x.1+c₂.1*(u.1/x.1))/s.1
    ring
  · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    have hnot_unit:∀b:B,b∈Ideal.span ({xB,wB}:Set B) →
      (⟨b.1,hB_le b.2⟩:P₀.1)∈maximalIdeal P₀.1:=fun b hb=>by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
     obtain⟨inv,hinv⟩:=hu.exists_right_inv
     have hinv_loc:inv.1∈ @k7A C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=
      hP₀_loc ▸ inv.2
     obtain⟨a,s,hs,hinv_eq⟩:=hinv_loc
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact Ideal.zero_mem _)
     have h1:b.1*(a.1/s.1)=1:=by
      have:=congr_arg Subtype.val hinv;rwa[Subalgebra.coe_mul,hinv_eq] at this
     have hs_eq:s=b*a:=Subtype.ext (by
      rw[Subalgebra.coe_mul];field_simp [hs0] at h1;exact h1.symm)
     exact hs (hs_eq ▸ Ideal.mul_mem_right a _ hb)
    exact⟨hnot_unit xB (Ideal.subset_span (Set.mem_insert _ _)),
     hnot_unit wB (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
 have hP₀_E:P₀.k7O E:=by
  change P₀.1≤E.1
  rw[k9r S P hmax,hP₀_loc]
  rintro y ⟨a,s,hs,rfl⟩
  refine⟨a,s,fun hmem=>hs ?_,rfl⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
 have hmap₀:k8B hdom P₀=P:=k9B S P P₀ hP₀_E
 have hDs_val:Ds.1=D_u.1:=lad S' S hdom D_u
 have hx_not_Du:x∉(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=by
  rw[hDu_eq]
  exact(k4s.k4P hmax_swap).2.2.1
 have hu_in_Du:u∈(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=by
  rw[hDu_eq];exact Ideal.subset_span rfl
 have hx_unit_Du:IsUnit (⟨x.1,hPu x.2⟩:D_u.1):=by
  by_contra hnu;exact hx_not_Du ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 have hw_in_Du:u.1/x.1∈D_u.1:=by
  rw[div_eq_mul_inv]
  exact D_u.1.mul_mem (hPu u.2) (lve (x:=(⟨x.1,hPu x.2⟩:D_u.1)) hx_not_Du)
 have hB_poly_Du:∀F:P.1[X],(k8U P x u F).1∈D_u.1:=fun F=>by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂=>rw[map_add,Subalgebra.coe_add];exact D_u.1.add_mem h₁ h₂
  | monomial n a=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
   have hc:(k8U P x u (Polynomial.C a)).1=a.1:=by simp[k8U]
   have hx_ev:(k8U P x u Polynomial.X).1=u.1/x.1:=by simp[k8U]
   rw[hc,hx_ev]
   exact D_u.1.mul_mem (hPu a.2) (pow_mem hw_in_Du n)
 have hB_le_Du:B≤D_u.1:=by
  intro y hy
  obtain⟨F,hF⟩:=k8W P x u ⟨y,hy⟩
  have hyEq:y=(k8U P x u F).1:=(congr_arg Subtype.val hF).symm
  rw[hyEq];exact hB_poly_Du F
 have hw_mDu:(⟨u.1/x.1,hw_in_Du⟩:D_u.1)∈maximalIdeal D_u.1:=by
  have hmul:(⟨u.1/x.1,hw_in_Du⟩:D_u.1)*⟨x.1,hPu x.2⟩=⟨u.1,hPu u.2⟩:=
   Subtype.ext (by dsimp only;exact div_mul_cancel₀ u.1 hx1)
  by_contra hnm
  have h1:(⟨u.1,hPu u.2⟩:D_u.1)∈nonunits D_u.1:=(IsLocalRing.mem_maximalIdeal _).mp hu_in_Du
  rw[←hmul] at h1
  have hw_unit:IsUnit (⟨u.1/x.1,hw_in_Du⟩:D_u.1):=by
   by_contra hnu;exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  exact h1 (hw_unit.mul hx_unit_Du)
 have hP₀_Ds:P₀.k7O Ds:=by
  change P₀.1≤Ds.1;rw[hDs_val,hP₀_loc]
  rintro y ⟨a,s,hs,rfl⟩
  have hs_not_mDu:(⟨s.1,hB_le_Du s.2⟩:D_u.1)∉maximalIdeal D_u.1:=by
   intro hsm
   apply hs
   obtain⟨F,hF⟩:=k8W P x u s
   have hs0:P.ev (F.coeff 0)=0:=by
    obtain⟨G,hG⟩:∃G:P.1[X],F=Polynomial.C (F.coeff 0)+Polynomial.X*G:=
     ⟨F.divX,(Polynomial.X_mul_divX_add F).symm.trans (add_comm _ _)⟩
    have hs_eq:(⟨s.1,hB_le_Du s.2⟩:D_u.1) =
      ⟨(F.coeff 0).1,hPu (F.coeff 0).2⟩+⟨u.1/x.1,hw_in_Du⟩*⟨(k8U P x u G).1,hB_le_Du (k8U P x u G).2⟩:=by
     apply Subtype.ext;dsimp only
     rw[←hF,hG,map_add,map_mul];simp[k8U]
    have hf0_mDu:(⟨(F.coeff 0).1,hPu (F.coeff 0).2⟩:D_u.1)∈maximalIdeal D_u.1:=by
     have:=(maximalIdeal D_u.1).sub_mem hsm
      ((maximalIdeal D_u.1).mul_mem_right
       ⟨(k8U P x u G).1,hB_le_Du (k8U P x u G).2⟩ hw_mDu)
     rwa[hs_eq,add_sub_cancel_right] at this
    have hf0_mP:F.coeff 0∈maximalIdeal P.1:=by
     have:F.coeff 0∈(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=hf0_mDu
     rw[hDu_eq] at this
     exact(Ideal.span_singleton_le_iff_mem _).mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) this
    exact(ProjModel.k6E.k7c P (F.coeff 0)).mpr hf0_mP
   have hq0:(k8Y S P hmax s).eval 0=0:=by
    rw[←hF,k8Z S P hmax, ←Polynomial.coeff_zero_eq_eval_zero,
     Polynomial.coeff_map];exact hs0
   have hdvdX:Polynomial.X∣k8Y S P hmax s:=by
    rw[←sub_zero Polynomial.X, ←Polynomial.C_0,Polynomial.dvd_iff_isRoot];exact hq0
   obtain⟨q,hq⟩:=hdvdX
   obtain⟨b,hb⟩:=k82 S P hmax q
   have hker:s-wB*b∈RingHom.ker (k8Y S P hmax):=by
    rw[RingHom.mem_ker,map_sub,map_mul,k83 S P hmax,hb,hq,sub_self]
   rw[k80 S P hmax,Ideal.mem_span_singleton] at hker
   obtain⟨c,hc⟩:=hker
   have hs_rew:s=xB*c+wB*b:=eq_add_of_sub_eq hc
   rw[hs_rew]
   exact(Ideal.span ({xB,wB}:Set B)).add_mem
    ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
    ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  rw[div_eq_mul_inv]
  exact D_u.1.mul_mem (hB_le_Du a.2) (lve (x:=(⟨s.1,hB_le_Du s.2⟩:D_u.1)) hs_not_mDu)
 have huniq:∀Q:S'.toProjModel.k6E,(Q.k7O Ds∧Q.k7O E)↔Q=P₀:=by
  obtain⟨_,P₁,hP₁_iff,_⟩:=lac S P hmax_swap D_u hPu hDu_eq
  have hEq:P₀=P₁:=(hP₁_iff P₀).mp ⟨hP₀_Ds,hP₀_E⟩
  subst hEq;exact hP₁_iff
 have hx₀_prime:Prime x₀:=(k4s.k4P hmax₀).2.1
 have hw₀_prime:Prime w₀:=
  (k4s.k4P (by rwa[Set.pair_comm]:maximalIdeal P₀.1=Ideal.span ({w₀,x₀}:Set P₀.1))).2.1
 have hE_eq:(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom=Ideal.span ({x₀}:Set P₀.1):=by
  have hht:=k8H S' P₀ E hP₀_E
  have hne0:x₀≠0:=fun h0=>hx1 (congr_arg Subtype.val h0)
  have hx_in:x₀∈(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom:=by
   have hord:0<S'.k7P E x.1:=by
    rw[k9O S P hx0]
    have:1≤k9H P.1 x:=(k9K hx0).mpr
     (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    omega
   exact((k67 E.1 hx1).mp hord).2
  have hle:Ideal.span ({x₀}:Set P₀.1)≤(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hx_in
  have hsp_prime:(Ideal.span ({x₀}:Set P₀.1)).IsPrime:=(Ideal.span_singleton_prime hne0).mpr hx₀_prime
  have hsp_ne_bot:Ideal.span ({x₀}:Set P₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hne0
  have:=hht.1
  exact(k4t.k4s.k4v hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 have hDs_eq:(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom=Ideal.span ({w₀}:Set P₀.1):=by
  have hht:=k8H S' P₀ Ds hP₀_Ds
  have hne0:w₀≠0:=fun h0=>div_ne_zero hu1 hx1 (congr_arg Subtype.val h0)
  have hw_in:w₀∈(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom:=by
   have hord_Du:0<S.k7P D_u (u.1/x.1):=
    (k67 D_u.1 (div_ne_zero hu1 hx1)).mpr ⟨hw_in_Du,hw_mDu⟩
   have hord_Ds:0<S'.k7P Ds (u.1/x.1):=by
    rwa[laW hDs_val]
   exact((k67 Ds.1 (div_ne_zero hu1 hx1)).mp hord_Ds).2
  have hle:Ideal.span ({w₀}:Set P₀.1)≤(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hw_in
  have hsp_prime:(Ideal.span ({w₀}:Set P₀.1)).IsPrime:=(Ideal.span_singleton_prime hne0).mpr hw₀_prime
  have hsp_ne_bot:Ideal.span ({w₀}:Set P₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hne0
  have:=hht.1
  exact(k4t.k4s.k4v hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 exact⟨P₀,hB_le,⟨hQ,hP₀_loc⟩,hP₀_Ds,hP₀_E,hmap₀,hmax₀,huniq,hE_eq,hDs_eq⟩
structure lv2 (S0:k6J C K)
  (D0 C0:S0.toProjModel.gfg) (P0:S0.toProjModel.k6E)
  (z_i:C) (x0 u0 g0:P0.1) where
 r:ℕ
 k5D:1≤r
 lv6:k6J C K
 lwn:k73 lv6.toProjModel S0.toProjModel
 lv5:lv6.toProjModel.k6E
 lwl:k8B lwn lv5=P0
 lwk:lv5.k7O (laa lv6 S0 lwn D0)
 lwj:lv5.k7O (laa lv6 S0 lwn C0)
 lwB:lv5.1
 lwA:lv5.1
 lwv:lwB.1=x0.1
 lwu:lwA.1=u0.1/x0.1^(r-1)
 lwr:maximalIdeal lv5.1=Ideal.span ({lwB,lwA}:Set lv5.1)
 lwd:(maximalIdeal (laa lv6 S0 lwn C0).1).comap
   (Subalgebra.inclusion lwj).toRingHom=Ideal.span ({lwA}:Set lv5.1)
 lv4:(k89 lv6 lv5).toProjModel.k6E
 lwe:lv4.k7O (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
  (laa lv6 S0 lwn C0))
 lwf:lv4.k7O (k9n lv6 lv5)
 lwh:¬ lv4.k7O (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
  (laa lv6 S0 lwn D0))
 lwi:∀Q:(k89 lv6 lv5).toProjModel.k6E,
  (Q.k7O (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
   (laa lv6 S0 lwn C0))∧Q.k7O (k9n lv6 lv5))↔Q=lv4
 lwg:∃(hQ:(Ideal.span ({(⟨lwB.1,k9z lv5 lwB lwA lwB.2⟩:k84 lv5 lwB lwA),
   ⟨lwA.1/lwB.1,k9i lv5 lwB lwA⟩}:Set (k84 lv5 lwB lwA))).IsMaximal),
  lv4.1= @k7A C K _ _ _ (k84 lv5 lwB lwA) _ hQ.isPrime
 lwo:
  2≤k9H lv5.1 (kZy lv6 lv5 (laa lv6 S0 lwn D0)) →
  (laJ S0 P0 D0 C0:ℤ) ≤
   inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
   inter (k89 lv6 lv5)
    (k1G (k89 lv6 lv5) +
     Finsupp.single (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
      (laa lv6 S0 lwn D0)) 1)
    (Finsupp.single (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
     (laa lv6 S0 lwn D0)) 1)
 lwp:
  k9H lv5.1 (kZy lv6 lv5 (laa lv6 S0 lwn D0))=1 →
  2≤k4t.k4H lv5.1 lwB
   (kZy lv6 lv5 (laa lv6 S0 lwn D0)) →
  (laJ S0 P0 D0 C0:ℤ) ≤
   inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
   inter (k89 lv6 lv5)
    (k1G (k89 lv6 lv5) +
     Finsupp.single (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
      (laa lv6 S0 lwn D0)) 1)
    (Finsupp.single (laa (k89 lv6 lv5) lv6 (k9e lv6 lv5)
     (laa lv6 S0 lwn D0)) 1)+1
 n_r:ℕ
 lwt:1≤n_r
 lws:n_r≤laJ S0 P0 D0 C0+k4t.k4H P0.1 g0 u0
 Φ_r:k84 lv5 lwB lwA
 hΦ_val:zk C K-algebraMap C K z_i=x0.1^n_r*Φ_r.1
 hordE_Φ:(k89 lv6 lv5).k7P (k9n lv6 lv5) Φ_r.1=0
 hφ_ne0:k8Y lv6 lv5 lwr Φ_r≠0
 hφ_deg:(k8Y lv6 lv5 lwr Φ_r).natDegree≤n_r
 hφ_zero:(k8Y lv6 lv5 lwr Φ_r).eval 0=0
 hDw_Φ_mem:x0.1^r*(lbB C K u0.1)⁻¹/x0.1^n_r∈k84 lv5 lwB lwA
 hDw_Φ_quot:k8Y lv6 lv5 lwr ⟨x0.1^r*(lbB C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩ =
  (k8Y lv6 lv5 lwr Φ_r).derivative
 lwm:∀W0:S0.toProjModel.gfg,W0≠D0 →
  (∃Q:(k89 lv6 lv5).toProjModel.k6E,Q.k7O (k9n lv6 lv5) ∧
   Q.k7O (laa (k89 lv6 lv5) S0
    ((k9e lv6 lv5).trans lwn) W0)) →
  laJ S0 P0 D0 C0≤laJ S0 P0 W0 D0
 lwq:∀Q:S0.toProjModel.k6E,Q≠P0 →
  ∃Q':(k89 lv6 lv5).toProjModel.k6E,
   Q'.1=Q.1∧k8B ((k9e lv6 lv5).trans lwn) Q'=Q
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma lwz (S₂ S₁ S0:k6J C K)
  (h21:k73 S₂.toProjModel S₁.toProjModel)
  (h10:k73 S₁.toProjModel S0.toProjModel)
  (D:S0.toProjModel.gfg):
  laa S₂ S₁ h21 (laa S₁ S0 h10 D) =
   laa S₂ S0 (h21.trans h10) D:=by
 apply Subtype.ext
 rw[lad S₂ S₁ h21,lad S₁ S0 h10,lad S₂ S0]
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
lemma lwx {S₂ S₁ S0:ProjModel C K}
  (h21:k73 S₂ S₁) (h10:k73 S₁ S0) (Q:S₂.k6E):
  k8B (h21.trans h10) Q=k8B h10 (k8B h21 Q):=by
 have hle:(k8B h10 (k8B h21 Q)).1≤Q.1:=
  (k8D h10 (k8B h21 Q)).trans (k8D h21 Q)
 exact k8E (k8D (h21.trans h10) Q) hle
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
private lemma lv9 (S_k:k6J C K)
  (P_k:S_k.toProjModel.k6E) (C_k:S_k.toProjModel.gfg) (hPk_C:P_k.k7O C_k)
  {x_k u_k g_k:P_k.1}
  (hmax_k:maximalIdeal P_k.1=Ideal.span ({x_k,u_k}:Set P_k.1))
  (hCk_eq:(maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom=Ideal.span ({u_k}:Set P_k.1))
  (hg_k_ne0:g_k≠0) (hg_k_ord:S_k.k7P C_k g_k.1=0)
  (P':(k89 S_k P_k).toProjModel.k6E)
  (hB_le:k84 P_k x_k u_k≤P'.1)
  (hP'_C:P'.k7O (laa (k89 S_k P_k) S_k (k9e S_k P_k) C_k))
  (hP'_E:P'.k7O (k9n S_k P_k))
  (hmax':maximalIdeal P'.1=Ideal.span ({(⟨x_k.1,hB_le (k9z P_k x_k u_k x_k.2)⟩:P'.1),
   ⟨u_k.1/x_k.1,hB_le (k9i P_k x_k u_k)⟩}:Set P'.1))
  (hP'_uniq:∀Q:(k89 S_k P_k).toProjModel.k6E,
   (Q.k7O (laa (k89 S_k P_k) S_k (k9e S_k P_k) C_k) ∧
    Q.k7O (k9n S_k P_k))↔Q=P')
  (hC'_eq:(maximalIdeal (laa (k89 S_k P_k) S_k (k9e S_k P_k) C_k).1).comap
   (Subalgebra.inclusion hP'_C).toRingHom =
    Ideal.span ({(⟨u_k.1/x_k.1,hB_le (k9i P_k x_k u_k)⟩:P'.1)}:Set P'.1)):
  let S':=k89 S_k P_k
  let hdom_step:=k9e S_k P_k
  let C':=laa S' S_k hdom_step C_k
  let E':=k9n S_k P_k
  let B:=k84 P_k x_k u_k
  let c_k:=k9H P_k.1 g_k
  ∃hg'_mem_B:g_k.1/x_k.1^c_k∈B,
   S'.k7P E' (g_k.1/x_k.1^c_k)=0 ∧
   S'.k7P C' (g_k.1/x_k.1^c_k)=0 ∧
   c_k+k4t.k4H P'.1
     ⟨g_k.1/x_k.1^c_k,hB_le hg'_mem_B⟩
     ⟨u_k.1/x_k.1,hB_le (k9i P_k x_k u_k)⟩ =
    k4t.k4H P_k.1 g_k u_k ∧
   (k8Y S_k P_k hmax_k ⟨g_k.1/x_k.1^c_k,hg'_mem_B⟩).natDegree≤c_k:=by
 dsimp only
 let S':=k89 S_k P_k
 let hdom_step:=k9e S_k P_k
 let C':=laa S' S_k hdom_step C_k
 let E':=k9n S_k P_k
 let B:=k84 P_k x_k u_k
 let c_k:=k9H P_k.1 g_k
 let x':P'.1:=⟨x_k.1,hB_le (k9z P_k x_k u_k x_k.2)⟩
 let u':P'.1:=⟨u_k.1/x_k.1,hB_le (k9i P_k x_k u_k)⟩
 have hx_k0:x_k≠0:=(k4s.k4P hmax_k).1
 have hx_k1:x_k.1≠0:=fun h=>hx_k0 (Subtype.ext h)
 have hu_k0:u_k≠0:=(k4s.k4P
  (by rw[hmax_k,Set.pair_comm])).1
 have hu_k1:u_k.1≠0:=fun h=>hu_k0 (Subtype.ext h)
 have hg_k1:g_k.1≠0:=fun h=>hg_k_ne0 (Subtype.ext h)
 have hgk_in_span:g_k∈Ideal.span ({x_k,u_k}:Set P_k.1)^c_k:=hmax_k ▸ k9C hg_k_ne0
 obtain⟨a_hom,ha_hom⟩:=(k9F x_k u_k c_k g_k).mp hgk_in_span
 have hdiv_eq:g_k.1/x_k.1^c_k= ∑j:Fin (c_k+1),(a_hom j).1*(u_k.1/x_k.1)^(j:ℕ):=by
  have hcoe:g_k.1= ∑j:Fin (c_k+1),(a_hom j).1*x_k.1^(c_k-(j:ℕ))*u_k.1^(j:ℕ):=by
   have h1:=congr_arg (Subalgebra.val P_k.1) ha_hom
   rw[map_sum] at h1
   exact h1.trans (Finset.sum_congr rfl fun j _=>rfl)
  rw[hcoe,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=> ?_
  rw[←div_eq_mul_inv]
  have hj:(j:ℕ)≤c_k:=Nat.lt_succ_iff.mp j.2
  have hpow_sp:x_k.1^c_k=x_k.1^(c_k-(j:ℕ))*x_k.1^(j:ℕ):=by
   rw[←pow_add,Nat.sub_add_cancel hj]
  rw[div_pow,hpow_sp];field_simp [pow_ne_zero _ hx_k1]
 have hg'_mem_B:g_k.1/x_k.1^c_k∈B:=by
  rw[hdiv_eq]
  exact B.sum_mem fun j _=>B.mul_mem (k9z P_k x_k u_k (a_hom j).2)
   (pow_mem (k9i P_k x_k u_k) (j:ℕ))
 let g'B:B:=⟨g_k.1/x_k.1^c_k,hg'_mem_B⟩
 let g':P'.1:=⟨g_k.1/x_k.1^c_k,hB_le hg'_mem_B⟩
 have hg'_ord_E:S'.k7P E' g'.1=0:=by
  have hord_x:S'.k7P E' x_k.1=1:=by
   rw[k9O S_k P_k hx_k0]
   exact_mod_cast (ldO hmax_k).2
  have hord_g:S'.k7P E' g_k.1=(c_k:ℤ):=k9O S_k P_k hg_k_ne0
  change S'.k7P E' (g_k.1/x_k.1^c_k)=0
  rw[lci S' E' hg_k1 (pow_ne_zero c_k hx_k1),
   lcr S' E' hx_k1,hord_g,hord_x,mul_one,sub_self]
 have hg'_ord_C:S'.k7P C' g'.1=0:=by
  have hx_ordC:S_k.k7P C_k x_k.1=0:=by
   have hx_nn:0≤S_k.k7P C_k x_k.1:=(k64 C_k.1 hx_k1).mpr (hPk_C x_k.2)
   by_contra hne0
   have hpos:0<S_k.k7P C_k x_k.1:=by omega
   have hm:x_k∈(maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom:=
    ((k67 C_k.1 hx_k1).mp hpos).2
   rw[hCk_eq] at hm
   exact(k4s.k4P
    (by rw[hmax_k,Set.pair_comm])).2.2.1 hm
  rw[laW (lad S' S_k hdom_step C_k)]
  change S_k.k7P C_k (g_k.1/x_k.1^c_k)=0
  rw[lci S_k C_k hg_k1 (pow_ne_zero c_k hx_k1),
   lcr S_k C_k hx_k1,hg_k_ord,hx_ordC,mul_zero,sub_zero]
 have hlen_eq:c_k+k4t.k4H P'.1 g' u' =
   k4t.k4H P_k.1 g_k u_k:=by
  have hblow:=lvM S_k P_k C_k hPk_C hg_k_ne0 hg_k_ord
  dsimp only at hblow
  let overC:=(lap S' (lbe S_k P_k C_k)).toFinset
  have hP'_mem:P'∈overC:=
   (lap S' (lbe S_k P_k C_k)).mem_toFinset.mpr ⟨hP'_C,hP'_E⟩
  have hsum_one: ∑Q∈overC.attach,
    (k4t.k4H Q.1.1
     ⟨g_k.1,(k9B S_k P_k Q.1
      ((lap S' (lbe S_k P_k C_k)).mem_toFinset.mp Q.2).2 ▸
       k8D hdom_step Q.1) g_k.2⟩
     (kZy S' Q.1 C'):ℤ) =
    (k4t.k4H P'.1 ⟨g_k.1,hB_le (k9z P_k x_k u_k g_k.2)⟩
     (kZy S' P' C'):ℤ):=by
   rw[Finset.sum_eq_single ⟨P',hP'_mem⟩]
   · intro Q _ hQP
     exfalso;apply hQP;apply Subtype.ext
     exact(hP'_uniq Q.1).mp ((lap S' (lbe S_k P_k C_k)).mem_toFinset.mp Q.2)
   · intro hnot;exact absurd (Finset.mem_attach overC ⟨P',hP'_mem⟩) hnot
  rw[hsum_one] at hblow
  have hass_k:Associated (kZy S_k P_k C_k) u_k:=
   Ideal.span_singleton_eq_span_singleton.mp ((k8z S_k P_k C_k hPk_C).symm.trans hCk_eq)
  have hass':Associated (kZy S' P' C') u':=
   Ideal.span_singleton_eq_span_singleton.mp ((k8z S' P' C' hP'_C).symm.trans hC'_eq)
  have hlen_k:k4t.k4H P_k.1 g_k (kZy S_k P_k C_k) =
    k4t.k4H P_k.1 g_k u_k:=by
   rw[k4t.k4I,lww g_k hass_k,
    k4t.k4I]
  have hlen':k4t.k4H P'.1 ⟨g_k.1,hB_le (k9z P_k x_k u_k g_k.2)⟩
    (kZy S' P' C') =
    k4t.k4H P'.1 ⟨g_k.1,hB_le (k9z P_k x_k u_k g_k.2)⟩ u':=by
   rw[k4t.k4I,lww _ hass',
    k4t.k4I]
  rw[hlen_k,hlen'] at hblow
  have hx'_ne0:x'≠0:=fun h=>hx_k1 (congr_arg Subtype.val h)
  have hu'_ne0:u'≠0:=fun h=>div_ne_zero hu_k1 hx_k1 (congr_arg Subtype.val h)
  have hg'_ne0:g'≠0:=fun h=>
   hg_k1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h:g_k.1/x_k.1^c_k=0)).resolve_right
    (pow_ne_zero c_k hx_k1))
  have hmul_P':(⟨g_k.1,hB_le (k9z P_k x_k u_k g_k.2)⟩:P'.1)=x'^c_k*g':=by
   apply Subtype.ext;push_cast
   change g_k.1=x_k.1^c_k*(g_k.1/x_k.1^c_k)
   rw[mul_div_cancel₀ _ (pow_ne_zero c_k hx_k1)]
  have hcop_x':∀(p:Ideal P'.1) [p.IsPrime],p.height=1→ ¬ (x'∈p∧u'∈p):=by
   intro p hp hht ⟨hx_p,hu_p⟩
   have hle:maximalIdeal P'.1≤p:=by
    rw[hmax',Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff];exact⟨hx_p,hu_p⟩
   have heq:p=maximalIdeal P'.1:=le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) hle
   exact((k4s.k4A p).mp hht).2 heq
  have hcop_g':∀(p:Ideal P'.1) [p.IsPrime],p.height=1→ ¬ (g'∈p∧u'∈p):=by
   intro p hp hht ⟨hg_p,hu_p⟩
   have hu'_p:kZy S' P' C'∈p:=by
    obtain⟨v,hv⟩:=hass'.symm
    rw[←hv];exact p.mul_mem_right _ hu_p
   exact lsp S' C' hP'_C hg'_ne0 hg'_ord_C p hht ⟨hg_p,hu'_p⟩
  have hlen_xu:k4t.k4H P'.1 x' u'=1:=
   k4t.k4K hmax'
  have hlen_xpow:∀m:ℕ,k4t.k4H P'.1 (x'^m) u'=m:=by
   intro m
   induction m with
   | zero=>rw[pow_zero];exact k4t.k4L P'.1 isUnit_one u'
   | succ m ihm=>
    rw[pow_succ,k4t.k4J
     (pow_ne_zero m hx'_ne0) hx'_ne0 hu'_ne0
     (fun p hp hht ⟨hxm,hu_p⟩=>hcop_x' p hht ⟨hp.mem_of_pow_mem m hxm,hu_p⟩) hcop_x',
     ihm,hlen_xu]
  have hmul_len:k4t.k4H P'.1 ⟨g_k.1,hB_le (k9z P_k x_k u_k g_k.2)⟩ u' =
    c_k+k4t.k4H P'.1 g' u':=by
   rw[hmul_P',k4t.k4J
    (pow_ne_zero c_k hx'_ne0) hg'_ne0 hu'_ne0
    (fun p hp hht ⟨hxm,hu_p⟩=>hcop_x' p hht ⟨hp.mem_of_pow_mem c_k hxm,hu_p⟩) hcop_g',
    hlen_xpow c_k]
  rw[hmul_len] at hblow;omega
 have hdeg_g':(k8Y S_k P_k hmax_k g'B).natDegree≤c_k:=by
  have hg'B_sum:g'B= ∑j:Fin (c_k+1),
    (⟨(a_hom j).1,k9z P_k x_k u_k (a_hom j).2⟩:B) *
    (⟨u_k.1/x_k.1,k9i P_k x_k u_k⟩:B)^(j:ℕ):=by
   apply Subtype.ext
   change g_k.1/x_k.1^c_k=(Subalgebra.val B) (∑j:Fin (c_k+1),_)
   rw[map_sum,hdiv_eq]
   exact Finset.sum_congr rfl fun j _=>rfl
  rw[hg'B_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _=> ?_
  rw[map_mul,map_pow,k81 S_k P_k hmax_k (a_hom j),
   k83 S_k P_k hmax_k]
  exact(Polynomial.natDegree_C_mul_X_pow_le (P_k.ev (a_hom j)) (j:ℕ)).trans (Nat.lt_succ_iff.mp j.2)
 exact⟨hg'_mem_B,hg'_ord_E,hg'_ord_C,hlen_eq,hdeg_g'⟩
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
private lemma lwa (S_k:k6J C K)
  (P_k:S_k.toProjModel.k6E) (D_k:S_k.toProjModel.gfg)
  (P':(k89 S_k P_k).toProjModel.k6E)
  (hP'_E:P'.k7O (k9n S_k P_k))
  (hP'_D:P'.k7O (laa (k89 S_k P_k) S_k (k9e S_k P_k) D_k))
  {x' u':P'.1} (hmax':maximalIdeal P'.1=Ideal.span ({x',u'}:Set P'.1))
  (hE'_eq:(maximalIdeal (k9n S_k P_k).1).comap (Subalgebra.inclusion hP'_E).toRingHom =
   Ideal.span ({x'}:Set P'.1)):
  let S':=k89 S_k P_k
  let D':=laa S' S_k (k9e S_k P_k) D_k
  let m_k:=k9H P_k.1 (kZy S_k P_k D_k)
  k9H P'.1 (kZy S' P' D')≤ m_k ∧
   k4t.k4H P'.1 x' (kZy S' P' D')≤ m_k:=by
 dsimp only
 let S':=k89 S_k P_k
 let D':=laa S' S_k (k9e S_k P_k) D_k
 let E':=k9n S_k P_k
 let m_k:=k9H P_k.1 (kZy S_k P_k D_k)
 have hE'D'_inter:inter S' (Finsupp.single E' 1) (Finsupp.single D' 1)=(m_k:ℤ):=by
  have hpb:=k9g S_k P_k D_k
  have hD'eq:Finsupp.single D' 1 =
    k8J S' S_k (Finsupp.single D_k 1)-(m_k:ℤ)•Finsupp.single E' 1:=by
   rw[hpb];abel
  rw[hD'eq,map_sub,map_smul,inter_comm S' (Finsupp.single E' 1),
   laC S_k P_k,lav S_k P_k]
  simp
 have hloc_le:(laJ S' P' E' D':ℤ)≤ inter S' (Finsupp.single E' 1) (Finsupp.single D' 1):=by
  rw[laE,one_mul,one_mul,la8 S' (lbe S_k P_k D_k).symm]
  unfold la1
  rw[dite_eq_right (lbe S_k P_k D_k).symm,Nat.cast_sum]
  have hle_nat:=Finset.single_le_sum (f:=fun Q=>laJ S' Q E' D')
   (fun _ _=>Nat.zero_le _)
   ((lap S' (lbe S_k P_k D_k).symm).mem_toFinset.mpr ⟨hP'_E,hP'_D⟩)
  exact_mod_cast hle_nat
 have hlen_ge:k9H P'.1 (kZy S' P' D')≤laJ S' P' E' D':=by
  have hmultE':k9H P'.1 (kZy S' P' E')=1:=
   (lac S' P' hmax' E' hP'_E hE'_eq).1
  have hdropED:=ldX S' P'
   (lbe S_k P_k D_k).symm
  dsimp only[E',D',S'] at hdropED hmultE' ⊢
  rw[hmultE',one_mul] at hdropED;omega
 have hassE:Associated (kZy S' P' E') x':=
  Ideal.span_singleton_eq_span_singleton.mp ((k8z S' P' E' hP'_E).symm.trans hE'_eq)
 have hlen_eq:k4t.k4H P'.1 x' (kZy S' P' D')=laJ S' P' E' D':=by
  unfold laJ;rw[lww _ hassE]
 exact⟨by dsimp only[S',D',m_k] at hlen_ge hloc_le hE'D'_inter ⊢;omega,
  by dsimp only[S',D',m_k] at hlen_eq hloc_le hE'D'_inter ⊢;omega⟩
theorem lwc (S0:k6J C K)
  {D0 C0:S0.toProjModel.gfg} (hDC0:D0≠C0)
  (P0:S0.toProjModel.k6E) (hPD0:P0.k7O D0) (hPC0:P0.k7O C0)
  {z_i:C} {x0 u0 g0:P0.1}
  (hmax0:maximalIdeal P0.1=Ideal.span ({x0,u0}:Set P0.1))
  (hC0_eq:(maximalIdeal C0.1).comap (Subalgebra.inclusion hPC0).toRingHom=Ideal.span ({u0}:Set P0.1))
  (hzk_eq:zk C K-algebraMap C K z_i=u0.1*g0.1)
  (hg0_ord:S0.k7P C0 g0.1=0)
  (hderZ_x0:lbB C K x0.1=0) (hderZ_u0:lbB C K u0.1≠0)
  (hDu0_mem:∀a:P0.1,lbB C K a.1/lbB C K u0.1∈P0.1):
  Nonempty (lv2 S0 D0 C0 P0 z_i x0 u0 g0):=by
 have hx0_ne0:x0≠0:=(k4s.k4P hmax0).1
 have hx01:x0.1≠0:=fun h=>hx0_ne0 (Subtype.ext h)
 have hmax0_swap:maximalIdeal P0.1=Ideal.span ({u0,x0}:Set P0.1):=by rw[hmax0,Set.pair_comm]
 have hu0_ne0:u0≠0:=(k4s.k4P hmax0_swap).1
 have hu01:u0.1≠0:=fun h=>hu0_ne0 (Subtype.ext h)
 have hg0_ne0:g0≠0:=fun h0=>
  lvA z_i (by rw[hzk_eq,show g0.1=0 from congr_arg Subtype.val h0,mul_zero])
 have hg01:g0.1≠0:=fun h=>hg0_ne0 (Subtype.ext h)
 have hlen_g0_u0:k4t.k4H P0.1 g0 (kZy S0 P0 C0) =
   k4t.k4H P0.1 g0 u0:=by
  have hass:Associated (kZy S0 P0 C0) u0:=
   Ideal.span_singleton_eq_span_singleton.mp ((k8z S0 P0 C0 hPC0).symm.trans hC0_eq)
  rw[k4t.k4I,lww g0 hass,
   k4t.k4I]
 let Du:Derivation C K K:=(lbB C K u0.1)⁻¹•lbB C K
 have hDu_apply:∀y:K,Du y=lbB C K y/lbB C K u0.1:=fun y=>by
  dsimp only[Du];rw[smul_apply,smul_eq_mul,div_eq_inv_mul]
 have hDu_x0:Du x0.1=0:=by rw[hDu_apply,hderZ_x0,zero_div]
 have hDu_u0:Du u0.1=1:=by rw[hDu_apply,div_self hderZ_u0]
 have hDu_P0:∀a:P0.1,Du a.1∈P0.1:=fun a=>by rw[hDu_apply];exact hDu0_mem a
 suffices ∀(N:ℕ) (k:ℕ) (S_k:k6J C K) (hdom_k:k73 S_k.toProjModel S0.toProjModel)
   (P_k:S_k.toProjModel.k6E) (hPk_map:k8B hdom_k P_k=P0)
   (hPk_D:P_k.k7O (laa S_k S0 hdom_k D0))
   (hPk_C:P_k.k7O (laa S_k S0 hdom_k C0))
   (x_k u_k g_k:P_k.1) (hx_k:x_k.1=x0.1) (hu_k:u_k.1=u0.1/x0.1^k)
   (hmax_k:maximalIdeal P_k.1=Ideal.span ({x_k,u_k}:Set P_k.1))
   (hCk_eq:(maximalIdeal (laa S_k S0 hdom_k C0).1).comap
    (Subalgebra.inclusion hPk_C).toRingHom=Ideal.span ({u_k}:Set P_k.1))
   (c_sum:ℕ) (hzk_k:zk C K-algebraMap C K z_i=x0.1^(k+c_sum)*(u_k.1*g_k.1))
   (hg_k_ord:S_k.k7P (laa S_k S0 hdom_k C0) g_k.1=0)
   (hcsum_le:c_sum+k4t.k4H P_k.1 g_k u_k =
    k4t.k4H P0.1 g0 u0)
   (hDu_k:∀a:P_k.1,x0.1^k*Du a.1∈P_k.1)
   (I_k:ℕ) (hI_eq:I_k+laJ S_k P_k (laa S_k S0 hdom_k D0)
    (laa S_k S0 hdom_k C0)=laJ S0 P0 D0 C0)
   (hI_le_k:k≤I_k)
   (hprev_inv:(k=0∧I_k=0 ∧
     inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) =
      inter S_k (k1G S_k+Finsupp.single (laa S_k S0 hdom_k D0) 1)
       (Finsupp.single (laa S_k S0 hdom_k D0) 1)) ∨
    ∃m_last:ℕ,1≤ m_last ∧
     k9H P_k.1 (kZy S_k P_k (laa S_k S0 hdom_k D0))≤ m_last ∧
     k4t.k4H P_k.1 x_k
      (kZy S_k P_k (laa S_k S0 hdom_k D0))≤ m_last ∧
     (2≤ m_last→(I_k:ℤ) ≤
      inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S_k (k1G S_k+Finsupp.single (laa S_k S0 hdom_k D0) 1)
       (Finsupp.single (laa S_k S0 hdom_k D0) 1)))
   (hW_ge:∀W0:S0.toProjModel.gfg,W0≠D0 →
    P_k.k7O (laa S_k S0 hdom_k W0) →
    I_k+laJ S_k P_k (laa S_k S0 hdom_k W0)
     (laa S_k S0 hdom_k D0)≤laJ S0 P0 W0 D0)
   (hiso_k:∀Q:S0.toProjModel.k6E,Q≠P0 →
    ∃Q':S_k.toProjModel.k6E,Q'.1=Q.1∧k8B hdom_k Q'=Q)
   (hN:laJ S_k P_k (laa S_k S0 hdom_k D0) (laa S_k S0 hdom_k C0)≤N),
   Nonempty (lv2 S0 D0 C0 P0 z_i x0 u0 g0) by
  have hdom0:k73 S0.toProjModel S0.toProjModel:=k73.refl _
  have hD0_st:laa S0 S0 hdom0 D0=D0:=Subtype.ext (lad S0 S0 hdom0 D0)
  have hC0_st:laa S0 S0 hdom0 C0=C0:=Subtype.ext (lad S0 S0 hdom0 C0)
  have hmap_refl:∀Q:S0.toProjModel.k6E,k8B hdom0 Q=Q:=fun Q=>
   k8E (k8D hdom0 Q) le_rfl
  have hC0_eq_st:(maximalIdeal (laa S0 S0 hdom0 C0).1).comap
    (Subalgebra.inclusion (hC0_st.symm ▸ hPC0)).toRingHom=Ideal.span ({u0}:Set P0.1):=by
   have hgen:∀(C':S0.toProjModel.gfg) (hEq:C'=C0) (hP':P0.k7O C'),
     (maximalIdeal C'.1).comap (Subalgebra.inclusion hP').toRingHom=Ideal.span ({u0}:Set P0.1):=by
    rintro _ rfl _;exact hC0_eq
   exact hgen _ hC0_st _
  exact this (laJ S0 P0 D0 C0) 0 S0 hdom0 P0 (hmap_refl P0)
   (hD0_st.symm ▸ hPD0) (hC0_st.symm ▸ hPC0) x0 u0 g0 rfl (by simp) hmax0
   hC0_eq_st 0 (by simp[hzk_eq])
   (by rw[hC0_st];exact hg0_ord) (by simp) (fun a=>by simp[hDu_P0 a])
   0 (by rw[hD0_st,hC0_st,zero_add]) le_rfl
   (Or.inl ⟨rfl,rfl,by rw[hD0_st]⟩)
   (fun W0 _ _=>by
    have hW0_st:laa S0 S0 hdom0 W0=W0:=Subtype.ext (lad S0 S0 hdom0 W0)
    rw[zero_add,hW0_st,hD0_st])
   (fun Q _=>⟨Q,rfl,hmap_refl Q⟩) (by rw[hD0_st,hC0_st])
 intro N
 induction N with
 | zero=>
  intro k S_k hdom_k P_k _ hPk_D hPk_C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN0
  exfalso
  have hDC_k:laa S_k S0 hdom_k D0≠laa S_k S0 hdom_k C0:=
   fun h=>hDC0 (lab S_k S0 hdom_k h)
  have hpos:0<laJ S_k P_k (laa S_k S0 hdom_k D0) (laa S_k S0 hdom_k C0):=
   (laR S_k P_k hDC_k).mpr ⟨hPk_D,hPk_C⟩
  omega
 | succ N ih=>
  intro k S_k hdom_k P_k hPk_map hPk_D hPk_C x_k u_k g_k hx_k hu_k hmax_k hCk_eq
   c_sum hzk_k hg_k_ord hcsum_le hDu_k I_k hI_eq hI_le_k hprev_inv hW_ge hiso_k hN
  let D_k:=laa S_k S0 hdom_k D0
  let C_k:=laa S_k S0 hdom_k C0
  have hDC_k:D_k≠C_k:=fun h=>hDC0 (lab S_k S0 hdom_k h)
  let S':=k89 S_k P_k
  let hdom_step:=k9e S_k P_k
  let hdom':=hdom_step.trans hdom_k
  let D':=laa S' S_k hdom_step D_k
  let C':=laa S' S_k hdom_step C_k
  let E':=k9n S_k P_k
  have hD'_tr:D'=laa S' S0 hdom' D0:=lwz S' S_k S0 hdom_step hdom_k D0
  have hC'_tr:C'=laa S' S0 hdom' C0:=lwz S' S_k S0 hdom_step hdom_k C0
  obtain⟨P',hB_le,hP'_loc,hP'_C,hP'_E,hP'_map_k,hmax',hP'_uniq,hE'_eq,hC'_eq⟩:=
   lv8 S_k P_k hmax_k C_k hPk_C hCk_eq
  let B:=k84 P_k x_k u_k
  let x':P'.1:=⟨x_k.1,hB_le (k9z P_k x_k u_k x_k.2)⟩
  let u':P'.1:=⟨u_k.1/x_k.1,hB_le (k9i P_k x_k u_k)⟩
  have hx'_eq:x'.1=x0.1:=hx_k
  have hu'_eq:u'.1=u0.1/x0.1^(k+1):=by
   change u_k.1/x_k.1=u0.1/x0.1^(k+1)
   rw[hu_k,hx_k,div_div,pow_succ]
  have hP'_map:k8B hdom' P'=P0:=by
   rw[lwx hdom_step hdom_k P',hP'_map_k,hPk_map]
  let m_k:ℕ:=k9H P_k.1 (kZy S_k P_k D_k)
  have hm_k_pos:1≤ m_k:=(k9K (k8x S_k P_k D_k)).mpr
   (IsLocalRing.le_maximalIdeal
    (k8z S_k P_k D_k hPk_D ▸ (k8H S_k P_k D_k hPk_D).1).ne_top
    (Ideal.subset_span rfl))
  have hmult_Ck:k9H P_k.1 (kZy S_k P_k C_k)=1:=
   (lac S_k P_k (by rw[hmax_k,Set.pair_comm]) C_k hPk_C hCk_eq).1
  have hDC_drop:laJ S_k P_k D_k C_k=m_k+laJ S' P' D' C':=by
   have hsum:=ldX S_k P_k hDC_k
   dsimp only at hsum
   rw[hmult_Ck,mul_one] at hsum
   have hterm: ∑Q∈((lap S' (fun h=>hDC_k (lab S' S_k hdom_step h))).toFinset).filter
     (fun Q=>Q.k7O E'),laJ S' Q D' C'=laJ S' P' D' C':=by
    by_cases hP'D:P'.k7O D'
    · rw[Finset.sum_eq_single P']
      · intro Q hQ hQP'
        obtain⟨hQDC,hQE⟩:=Finset.mem_filter.mp hQ
        obtain⟨_,hQC⟩:=
         (lap S' (fun h=>hDC_k (lab S' S_k hdom_step h))).mem_toFinset.mp hQDC
        exact absurd ((hP'_uniq Q).mp ⟨hQC,hQE⟩) hQP'
      · intro hnot
        exfalso;apply hnot
        exact Finset.mem_filter.mpr
         ⟨(lap S' (fun h=>hDC_k (lab S' S_k hdom_step h))).mem_toFinset.mpr
          ⟨hP'D,hP'_C⟩,hP'_E⟩
    · rw[laP S' P' hP'D,Finset.sum_eq_zero]
      intro Q hQ
      obtain⟨hQDC,hQE⟩:=Finset.mem_filter.mp hQ
      obtain⟨hQD,hQC⟩:=
       (lap S' (fun h=>hDC_k (lab S' S_k hdom_step h))).mem_toFinset.mp hQDC
      have hQP':Q=P':=(hP'_uniq Q).mp ⟨hQC,hQE⟩
      exact absurd (hQP' ▸ hQD) hP'D
   rw[hterm] at hsum;omega
  have hadj_drop:
    inter S_k (k1G S_k+Finsupp.single D_k 1) (Finsupp.single D_k 1) =
     inter S' (k1G S'+Finsupp.single D' 1) (Finsupp.single D' 1) +
      (m_k:ℤ)*((m_k:ℤ)-1):=
   lbi S_k P_k D_k
  have hg_k_ne0:g_k≠0:=fun h0=>
   lvA z_i (by rw[hzk_k,show g_k.1=0 from congr_arg Subtype.val h0,mul_zero,mul_zero])
  have hg_k1:g_k.1≠0:=fun h=>hg_k_ne0 (Subtype.ext h)
  let c_k:ℕ:=k9H P_k.1 g_k
  obtain⟨hg'_mem_B,hg'_ord_E,hg'_ord_C,hlen_step,hdeg_g'⟩:=
   lv9 S_k P_k C_k hPk_C hmax_k hCk_eq hg_k_ne0 hg_k_ord P' hB_le hP'_C hP'_E hmax' hP'_uniq hC'_eq
  let g'B:B:=⟨g_k.1/x_k.1^c_k,hg'_mem_B⟩
  let g':P'.1:=⟨g_k.1/x_k.1^c_k,hB_le hg'_mem_B⟩
  have hzk':zk C K-algebraMap C K z_i=x0.1^(k+1+(c_sum+c_k))*(u'.1*g'.1):=by
   rw[hzk_k];change _=x0.1^(k+1+(c_sum+c_k))*((u_k.1/x_k.1)*(g_k.1/x_k.1^c_k))
   rw[hx_k]
   have hexp:k+1+(c_sum+c_k)=(k+c_sum)+(1+c_k):=by omega
   have hpow:x0.1^(k+1+(c_sum+c_k))=x0.1^(k+c_sum)*(x0.1*x0.1^c_k):=by
    rw[hexp,pow_add,pow_add x0.1 1 c_k,pow_one]
   rw[hpow]
   field_simp [hx01,pow_ne_zero c_k hx01]
  have hcsum'_le:(c_sum+c_k)+k4t.k4H P'.1 g' u' =
    k4t.k4H P0.1 g0 u0:=by
   dsimp only[g',u',c_k] at hlen_step ⊢;omega
  let D_next:Derivation C K K:=(x0.1^(k+1))•Du
  have hDnext_P:∀a:P_k.1, ∃b:P_k.1,D_next a.1=x_k.1*b.1:=fun a=>by
   refine⟨⟨x0.1^k*Du a.1,hDu_k a⟩, ?_⟩
   dsimp only[D_next];rw[smul_apply,smul_eq_mul,hx_k,pow_succ'];ring
  have hDnext_w:D_next (u_k.1/x_k.1)=1:=by
   dsimp only[D_next];rw[smul_apply,smul_eq_mul,hu_k,hx_k,div_div, ←pow_succ]
   rw[div_eq_mul_inv,Du.leibniz,Derivation.leibniz_inv,Du.leibniz_pow,hDu_x0,hDu_u0]
   simp only[smul_eq_mul,nsmul_eq_mul,mul_zero]
   field_simp [pow_ne_zero (k+1) hx01];simp
  have hDnext_B_and_quot:=lv7 S_k P_k hmax_k D_next hDnext_P hDnext_w
  have hDu_next:∀a:P'.1,x0.1^(k+1)*Du a.1∈P'.1:=fun a=>by
   obtain⟨hQ,hloc⟩:=hP'_loc
   have:=hQ.isPrime
   have ha_loc:a.1∈ @k7A C K _ _ _ (k84 P_k x_k u_k) _ hQ.isPrime:=
    (Set.ext_iff.mp (congr_arg SetLike.coe hloc) a.1).mp a.2
   have hmem:=lwb D_next hDnext_B_and_quot.1 ⟨a.1,ha_loc⟩
   have heq:D_next a.1=x0.1^(k+1)*Du a.1:=by
    dsimp only[D_next];rw[smul_apply,smul_eq_mul]
   exact(Set.ext_iff.mp (congr_arg SetLike.coe hloc) (x0.1^(k+1)*Du a.1)).mpr (heq ▸ hmem)
  have hiso':∀Q:S0.toProjModel.k6E,Q≠P0 →
    ∃Q':S'.toProjModel.k6E,Q'.1=Q.1∧k8B hdom' Q'=Q:=by
   intro Q hQne
   obtain⟨Qk,hQk_eq,hQk_map⟩:=hiso_k Q hQne
   have hQk_ne:Qk≠P_k:=fun h=>hQne (hQk_map.symm.trans (h ▸ hPk_map))
   obtain⟨Q',hQ'_eq⟩:=(k9f S_k P_k Qk hQk_ne).2
   refine⟨Q',hQ'_eq.trans hQk_eq, ?_⟩
   rw[lwx hdom_step hdom_k Q',
    k8E (k8D hdom_step Q') (le_of_eq hQ'_eq.symm),hQk_map]
  by_cases hP'D:P'.k7O D'
  ·
   have hN':laJ S' P' D' C'≤N:=by dsimp only[D_k,C_k] at hDC_drop;omega
   have hprev_inv':∃m_last:ℕ,1≤ m_last ∧
     k9H P'.1 (kZy S' P' D')≤ m_last ∧
     k4t.k4H P'.1 x' (kZy S' P' D')≤ m_last ∧
     (2≤ m_last→((I_k+m_k:ℕ):ℤ) ≤
      inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S' (k1G S'+Finsupp.single D' 1) (Finsupp.single D' 1)):=by
    have hmt:=lwa S_k P_k D_k P' hP'_E hP'D hmax' hE'_eq
    refine⟨m_k,hm_k_pos,hmt.1,hmt.2, ?_⟩
    intro hm2
    have hmk_sq:(m_k:ℤ)≤(m_k:ℤ)*((m_k:ℤ)-1):=by
     have:(2:ℤ)≤(m_k:ℤ):=by exact_mod_cast hm2
     nlinarith
    rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,hm_le,_,himp⟩
    · push_cast;rw[hIk0,Nat.cast_zero,zero_add];linarith
    · have hIk_le:=himp (le_trans hm2 hm_le)
      push_cast;linarith
   have hW_ge':∀W0:S0.toProjModel.gfg,W0≠D0 →
     P'.k7O (laa S' S0 hdom' W0) →
     (I_k+m_k)+laJ S' P' (laa S' S0 hdom' W0) (laa S' S0 hdom' D0) ≤
      laJ S0 P0 W0 D0:=by
    intro W0 hWD0 hP'W
    let W_k:=laa S_k S0 hdom_k W0
    let W':=laa S' S_k hdom_step W_k
    have hW'_tr:W'=laa S' S0 hdom' W0:=lwz S' S_k S0 hdom_step hdom_k W0
    rw[←hW'_tr] at hP'W
    rw[←hW'_tr, ←hD'_tr]
    have hPk_W:P_k.k7O W_k:=by
     change P_k.1≤W_k.1
     rw[←lad S' S_k hdom_step W_k]
     exact(hP'_map_k ▸ k8D hdom_step P').trans hP'W
    have hWD_k:W_k≠D_k:=fun h=>hWD0 (lab S_k S0 hdom_k h)
    have hW_mult:1≤k9H P_k.1 (kZy S_k P_k W_k):=
     (k9K (k8x S_k P_k W_k)).mpr
      (IsLocalRing.le_maximalIdeal
       (k8z S_k P_k W_k hPk_W ▸ (k8H S_k P_k W_k hPk_W).1).ne_top
       (Ideal.subset_span rfl))
    have hdropW:=ldX S_k P_k hWD_k
    dsimp only at hdropW
    have hP'_le_sum:laJ S' P' W' D' ≤
      ∑Q∈((lap S' (fun h=>hWD_k (lab S' S_k hdom_step h))).toFinset).filter
       (fun Q=>Q.k7O E'),laJ S' Q W' D':=
     Finset.single_le_sum (f:=fun Q=>laJ S' Q W' D') (fun _ _=>Nat.zero_le _)
      (Finset.mem_filter.mpr
       ⟨(lap S' (fun h=>hWD_k (lab S' S_k hdom_step h))).mem_toFinset.mpr
        ⟨hP'W,hP'D⟩,hP'_E⟩)
    have hmul_ge:m_k≤k9H P_k.1 (kZy S_k P_k W_k)*m_k:=Nat.le_mul_of_pos_left m_k hW_mult
    have hle_WD:m_k+laJ S' P' W' D'≤laJ S_k P_k W_k D_k:=by
     dsimp only[m_k,S',hdom_step,W',D',E'] at hdropW hP'_le_sum hmul_ge ⊢
     omega
    have hihW:=hW_ge W0 hWD0 hPk_W
    dsimp only[W_k,D_k] at hle_WD
    omega
   have hC'_eq_st:(maximalIdeal (laa S' S0 hdom' C0).1).comap
     (Subalgebra.inclusion (hC'_tr ▸ hP'_C)).toRingHom=Ideal.span ({u'}:Set P'.1):=by
    have hgen:∀(C'':S'.toProjModel.gfg) (hEq:C'=C'') (hP'':P'.k7O C''),
      (maximalIdeal C''.1).comap (Subalgebra.inclusion hP'').toRingHom=Ideal.span ({u'}:Set P'.1):=by
     rintro _ rfl _;exact hC'_eq
    exact hgen _ hC'_tr _
   exact ih (k+1) S' hdom' P' hP'_map (hD'_tr ▸ hP'D) (hC'_tr ▸ hP'_C)
    x' u' g' hx'_eq hu'_eq hmax' hC'_eq_st
    (c_sum+c_k) hzk' (by rw[←hC'_tr];exact hg'_ord_C) hcsum'_le hDu_next
    (I_k+m_k) (by rw[←hD'_tr, ←hC'_tr];dsimp only[D_k,C_k] at hDC_drop;omega) (by omega)
    (Or.inr (by rwa[←hD'_tr])) hW_ge' hiso' (by rw[←hD'_tr, ←hC'_tr];exact hN')
  ·
   have hloc_end:laJ S' P' D' C'=0:=laP S' P' hP'D C'
   have hI_final:I_k+m_k=laJ S0 P0 D0 C0:=by dsimp only[D_k,C_k] at hDC_drop;omega
   let n_r:ℕ:=k+1+(c_sum+c_k)
   let Φ_r:B:=⟨u_k.1/x_k.1,k9i P_k x_k u_k⟩*g'B
   have hΦ_val:zk C K-algebraMap C K z_i=x0.1^n_r*Φ_r.1:=hzk'
   have lwt:1≤n_r:=by omega
   have lws:n_r≤laJ S0 P0 D0 C0+k4t.k4H P0.1 g0 u0:=by omega
   have hu'_ord_E:S'.k7P E' (u_k.1/x_k.1)=0:=by
    have hu_k0:u_k≠0:=(k4s.k4P
     (by rw[hmax_k,Set.pair_comm])).1
    have hx_k0:x_k≠0:=(k4s.k4P hmax_k).1
    rw[lci S' E' (fun h=>hu_k0 (Subtype.ext h)) (fun h=>hx_k0 (Subtype.ext h)),
     k9O S_k P_k hu_k0,k9O S_k P_k hx_k0,
     (ldO (by rw[hmax_k,Set.pair_comm])).2,(ldO hmax_k).2,sub_self]
   have hordE_Φ:S'.k7P E' Φ_r.1=0:=by
    have hu'_ne0:u_k.1/x_k.1≠0:=
     div_ne_zero (fun h=>(k4s.k4P
      (by rw[hmax_k,Set.pair_comm])).1 (Subtype.ext h)) (hx_k.symm ▸ hx01)
    have hg'_ne0:g'B.1≠0:=div_ne_zero hg_k1 (pow_ne_zero c_k (hx_k.symm ▸ hx01))
    change S'.k7P E' ((u_k.1/x_k.1)*g'B.1)=0
    rw[lco S' E' hu'_ne0 hg'_ne0,hu'_ord_E,hg'_ord_E,add_zero]
   have hφ_ne0:k8Y S_k P_k hmax_k Φ_r≠0:=by
    intro h0
    have hker:Φ_r∈RingHom.ker (k8Y S_k P_k hmax_k):=h0
    rw[k80 S_k P_k hmax_k,Ideal.mem_span_singleton] at hker
    obtain⟨c,hc⟩:=hker
    have hΦ_ne0:Φ_r.1≠0:=fun h=>lvA z_i (by rw[hΦ_val,h,mul_zero])
    have hΦ_eq_xc:Φ_r.1=x_k.1*c.1:=by
     have h1:=congr_arg Subtype.val hc;exact h1
    have hc_ne0:c.1≠0:=fun h=>hΦ_ne0 (by rw[hΦ_eq_xc,h,mul_zero])
    have hord_c:0≤S'.k7P E' c.1:=(k64 E'.1 hc_ne0).mpr (by
     rw[k9r S_k P_k hmax_k]
     exact @k7z C K _ _ _ B _ (k88 S_k P_k hmax_k).1 c.1 c.2)
    have hord_x:S'.k7P E' x_k.1=1:=by
     rw[k9O S_k P_k (k4s.k4P hmax_k).1]
     exact_mod_cast (ldO hmax_k).2
    have hord_mul:S'.k7P E' Φ_r.1=S'.k7P E' x_k.1+S'.k7P E' c.1:=by
     rw[hΦ_eq_xc]
     exact lco S' E' (hx_k.symm ▸ hx01) hc_ne0
    omega
   have hφ_zero:(k8Y S_k P_k hmax_k Φ_r).eval 0=0:=by
    dsimp only[Φ_r]
    rw[map_mul,k83 S_k P_k hmax_k,Polynomial.eval_mul,Polynomial.eval_X,zero_mul]
   have hφ_deg:(k8Y S_k P_k hmax_k Φ_r).natDegree≤n_r:=by
    have hdeg_Φ:(k8Y S_k P_k hmax_k Φ_r).natDegree≤1+c_k:=by
     dsimp only[Φ_r];rw[map_mul,k83 S_k P_k hmax_k]
     calc (Polynomial.X*k8Y S_k P_k hmax_k g'B).natDegree
       ≤ Polynomial.X.natDegree+(k8Y S_k P_k hmax_k g'B).natDegree:=
        Polynomial.natDegree_mul_le
      _≤1+c_k:=by rw[Polynomial.natDegree_X];dsimp only[g'B,c_k] at hdeg_g' ⊢;omega
    omega
   have hDnext_Φ:D_next Φ_r.1=x0.1^(k+1)*(lbB C K u0.1)⁻¹/x0.1^n_r:=by
    have hΦ_div:Φ_r.1=(zk C K-algebraMap C K z_i)*(x0.1^n_r)⁻¹:=by
     rw[←div_eq_mul_inv];exact eq_div_of_mul_eq (pow_ne_zero n_r hx01) (by rw[mul_comm, ←hΦ_val])
    rw[hΦ_div]
    dsimp only[D_next];rw[smul_apply,smul_eq_mul,hDu_apply]
    rw[(lbB C K).leibniz,Derivation.leibniz_inv,(lbB C K).leibniz_pow,hderZ_x0,
     map_sub,lbG,Derivation.map_algebraMap,sub_zero]
    simp only[smul_eq_mul,nsmul_eq_mul,mul_zero]
    field_simp [hderZ_u0,pow_ne_zero n_r hx01];simp
   have hDw_Φ_mem:x0.1^(k+1)*(lbB C K u0.1)⁻¹/x0.1^n_r∈B:=
    hDnext_Φ ▸ hDnext_B_and_quot.1 Φ_r
   have hDw_Φ_quot:k8Y S_k P_k hmax_k
     ⟨x0.1^(k+1)*(lbB C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩ =
     (k8Y S_k P_k hmax_k Φ_r).derivative:=by
    have hsub:(⟨x0.1^(k+1)*(lbB C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩:B) =
      ⟨D_next Φ_r.1,hDnext_B_and_quot.1 Φ_r⟩:=Subtype.ext hDnext_Φ.symm
    rw[hsub];exact hDnext_B_and_quot.2 Φ_r (hDnext_B_and_quot.1 Φ_r)
   refine⟨{
    r:=k+1
    k5D:=Nat.succ_pos k
    lv6:=S_k
    lwn:=hdom_k
    lv5:=P_k
    lwl:=hPk_map
    lwk:=hPk_D
    lwj:=hPk_C
    lwB:=x_k
    lwA:=u_k
    lwv:=hx_k
    lwu:=by simpa using hu_k
    lwr:=hmax_k
    lwd:=hCk_eq
    lv4:=P'
    lwe:=hP'_C
    lwf:=hP'_E
    lwh:=hP'D
    lwi:=hP'_uniq
    lwg:=hP'_loc
    lwo:=fun hm2=>by
     have hmk_sq:(m_k:ℤ)≤(m_k:ℤ)*((m_k:ℤ)-1):=by
      have:(2:ℤ)≤(m_k:ℤ):=by exact_mod_cast hm2
      nlinarith
     rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,hm_le,_,himp⟩
     · have hloc_eq:(laJ S0 P0 D0 C0:ℤ)=(m_k:ℤ):=by omega
       linarith
     · have hIk_le:=himp (le_trans hm2 hm_le)
       have hloc_eq:(laJ S0 P0 D0 C0:ℤ)=(I_k:ℤ)+(m_k:ℤ):=by exact_mod_cast hI_final.symm
       linarith
    lwp:=fun hm1 htang=>by
     have hmk1:m_k=1:=hm1
     have hmk0:(m_k:ℤ)*((m_k:ℤ)-1)=0:=by rw[hmk1];ring
     rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,_,hlen_le,himp⟩
     · have hloc_eq:(laJ S0 P0 D0 C0:ℤ)=1:=by omega
       linarith
     · have hIk_le:=himp (le_trans htang hlen_le)
       have hloc_eq:(laJ S0 P0 D0 C0:ℤ)=(I_k:ℤ)+1:=by
        have:laJ S0 P0 D0 C0=I_k+1:=by omega
        exact_mod_cast this
       linarith
    n_r:=n_r
    lwt:=lwt
    lws:=lws
    Φ_r:=Φ_r
    hΦ_val:=hΦ_val
    hordE_Φ:=hordE_Φ
    hφ_ne0:=hφ_ne0
    hφ_deg:=hφ_deg
    hφ_zero:=hφ_zero
    hDw_Φ_mem:=hDw_Φ_mem
    hDw_Φ_quot:=hDw_Φ_quot
    lwm:=fun W0 hWD0 ⟨Q,hQE,hQW⟩=>by
     let W_k:=laa S_k S0 hdom_k W0
     let W':=laa S' S_k hdom_step W_k
     have hW'_tr:W'=laa S' S0 hdom' W0:=lwz S' S_k S0 hdom_step hdom_k W0
     rw[←hW'_tr] at hQW
     have hQ_map:k8B hdom_step Q=P_k:=k9B S_k P_k Q hQE
     have hPk_W:P_k.k7O W_k:=by
      change P_k.1≤W_k.1
      rw[←lad S' S_k hdom_step W_k]
      exact(hQ_map ▸ k8D hdom_step Q).trans hQW
     have hWD_k:W_k≠D_k:=fun h=>hWD0 (lab S_k S0 hdom_k h)
     have hW_mult:1≤k9H P_k.1 (kZy S_k P_k W_k):=
      (k9K (k8x S_k P_k W_k)).mpr
       (IsLocalRing.le_maximalIdeal
        (k8z S_k P_k W_k hPk_W ▸ (k8H S_k P_k W_k hPk_W).1).ne_top
        (Ideal.subset_span rfl))
     have hdropW:=ldX S_k P_k hWD_k
     dsimp only at hdropW
     have hmul_ge:m_k≤k9H P_k.1 (kZy S_k P_k W_k)*m_k:=Nat.le_mul_of_pos_left m_k hW_mult
     have hle_WD:m_k≤laJ S_k P_k W_k D_k:=by
      dsimp only[m_k] at hmul_ge ⊢
      omega
     have hihW:=hW_ge W0 hWD0 hPk_W
     dsimp only[W_k,D_k] at hle_WD
     omega
    lwq:=hiso'
   }⟩
end BlowupChain
end
end lv3

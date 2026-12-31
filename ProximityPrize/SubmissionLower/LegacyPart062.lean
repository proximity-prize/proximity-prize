import ProximityPrize.SubmissionLower.LegacyPart059
import Mathlib.RingTheory.Polynomial.Basic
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
set_option autoImplicit false
namespace BranchContactChain7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open PointBlowup7000 SurfaceCanonical7000 SmoothAdjunction7000
open BranchContactCore7000 BranchContactHoriz7000
section PolyRoot
theorem poly_exists_deriv_root_not_root{C:Type*} [Field C][IsAlgClosed C]
  {p:ℕ}(_:p.Prime)[CharP C p]
  {φ:C[X]}(hφ_ne0:φ≠0)(hφ_deg:φ.natDegree<p)
  {w₀:C}(hw₀_ne0:w₀≠0)(hφ0:φ.eval 0=0)(hφw₀:φ.eval w₀=0):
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
   have hprod_ne0: ∏b∈s.erase w₁,(w₁-b)≠0:=
    Finset.prod_ne_zero_iff.mpr fun b hb=>sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
   exact mul_ne_zero he_ne0 hprod_ne0 (hQ_eval.symm.trans hw₁)
 · rw[hder_eq,Polynomial.eval_mul,hw₁,mul_zero]
end PolyRoot
section DerivBlowup
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
lemma der_mem_locSubalgebra_of_mem{B:Subalgebra C K}{q:Ideal B} [q.IsPrime]
  (D:Derivation C K K)(hD:∀b:B,D b.1∈B):
  ∀f:locSubalgebra B q,D f.1∈locSubalgebra B q:=by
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
lemma blowupChartQuotHom_der_eq_derivative(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (D:Derivation C K K)
  (hDP:∀a:P.1, ∃b:P.1,D a.1=x.1*b.1)
  (hDw:D (u.1/x.1)=1):
  (∀f:blowupChartSubalg P x u,D f.1∈blowupChartSubalg P x u) ∧
  (∀(f:blowupChartSubalg P x u)(hfD:D f.1∈blowupChartSubalg P x u),
   blowupChartQuotHom S P hmax ⟨D f.1,hfD⟩=(blowupChartQuotHom S P hmax f).derivative):=by
 let B:=blowupChartSubalg P x u
 let xB:B:=⟨x.1,le_blowupChartSubalg P x u x.2⟩
 let wB:B:=⟨u.1/x.1,div_mem_blowupChartSubalg P x u⟩
 have hB_mem:∀F:P.1[X],D (blowupChartPolyHom P x u F).1∈B ∧
   ∀hD:D (blowupChartPolyHom P x u F).1∈B,
    blowupChartQuotHom S P hmax ⟨D (blowupChartPolyHom P x u F).1,hD⟩ =
     (blowupChartQuotHom S P hmax (blowupChartPolyHom P x u F)).derivative:=by
  intro F
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂=>
   have hm:D (blowupChartPolyHom P x u (F₁+F₂)).1∈B:=by
    rw[map_add,Subalgebra.coe_add,map_add];exact B.add_mem h₁.1 h₂.1
   refine⟨hm,fun hD=> ?_⟩
   have hsum:(⟨D (blowupChartPolyHom P x u (F₁+F₂)).1,hD⟩:B) =
     ⟨D (blowupChartPolyHom P x u F₁).1,h₁.1⟩+⟨D (blowupChartPolyHom P x u F₂).1,h₂.1⟩:=by
    apply Subtype.ext;dsimp only;rw[map_add,Subalgebra.coe_add,map_add];rfl
   rw[hsum,map_add,h₁.2 h₁.1,h₂.2 h₂.1,map_add,map_add,Polynomial.derivative_add]
  | monomial n a=>
   have hpoly_val:(blowupChartPolyHom P x u (Polynomial.monomial n a)).1=a.1*(u.1/x.1)^n:=by
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    simp[blowupChartPolyHom]
   obtain⟨b,hb⟩:=hDP a
   have hder_val:D (a.1*(u.1/x.1)^n) =
     x.1*b.1*(u.1/x.1)^n+a.1*(n:K)*(u.1/x.1)^(n-1):=by
    rw[D.leibniz,D.leibniz_pow,hDw,hb,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,mul_one];ring
   have hm:D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1∈B:=by
    rw[hpoly_val,hder_val]
    exact B.add_mem (B.mul_mem (B.mul_mem xB.2 (le_blowupChartSubalg P x u b.2)) (pow_mem wB.2 n))
     (B.mul_mem (B.mul_mem (le_blowupChartSubalg P x u a.2) (B.natCast_mem n)) (pow_mem wB.2 (n-1)))
   refine⟨hm,fun hD=> ?_⟩
   have hterm1:blowupChartQuotHom S P hmax (xB*⟨b.1,le_blowupChartSubalg P x u b.2⟩*wB^n)=0:=by
    have hx0:blowupChartQuotHom S P hmax xB=0:=by
     rw[←RingHom.mem_ker,blowupChartQuotHom_ker S P hmax]
     exact Ideal.subset_span rfl
    rw[map_mul,map_mul,hx0,zero_mul,zero_mul]
   have hEqB:(⟨D (blowupChartPolyHom P x u (Polynomial.monomial n a)).1,hD⟩:B) =
     xB*⟨b.1,le_blowupChartSubalg P x u b.2⟩*wB^n +
      ⟨a.1,le_blowupChartSubalg P x u a.2⟩*(n:B)*wB^(n-1):=by
    apply Subtype.ext;dsimp only;rw[hpoly_val,hder_val];push_cast;rfl
   rw[hEqB,map_add,hterm1,zero_add,map_mul,map_mul,map_pow,map_natCast,
    blowupChartQuotHom_of_mem_P S P hmax a,blowupChartQuotHom_tB S P hmax]
   rw[blowupChartQuotHom_comp_polyHom S P hmax,Polynomial.map_monomial,
    ←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow]
   change Polynomial.C (P.ev a)*(n:C[X])*Polynomial.X^(n-1) =
    Polynomial.C (P.ev a*(n:C))*Polynomial.X^(n-1)
   rw[Polynomial.C_mul,map_natCast]
 refine⟨fun f=> ?_,fun f hfD=> ?_⟩
 · obtain⟨F,rfl⟩:=blowupChartPolyHom_surjective P x u f
   exact(hB_mem F).1
 · obtain⟨F,rfl⟩:=blowupChartPolyHom_surjective P x u f
   exact(hB_mem F).2 hfD
end DerivBlowup
section BlowupChain
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
lemma localInterLength_of_associated{R:Type*} [CommRing R]{f₁ f₂:R}(g:R)
  (h:Associated f₁ f₂):
  LocalSurface2D7000.localInterLength R f₁ g=LocalSurface2D7000.localInterLength R f₂ g:=by
 unfold LocalSurface2D7000.localInterLength
 obtain⟨u,rfl⟩:=h
 have hsp1:Ideal.span ({f₁}:Set R)=Ideal.span ({f₁*(u:R)}:Set R):=by
  apply le_antisymm
  · rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact⟨(u⁻¹:Rˣ).1,by rw[mul_assoc,Units.mul_inv,mul_one]⟩
  · rw[Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact⟨u,rfl⟩
 have hsp:Ideal.span ({f₁,g}:Set R)=Ideal.span ({f₁*(u:R),g}:Set R):=by
  rw[span_pair_eq_sup,span_pair_eq_sup,hsp1]
 rw[hsp]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma blowup_param_zero_pt_spec(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (D_u:S.toProjModel.PrimeDiv)(hPu:P.onDiv D_u)
  (hDu_eq:(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom=Ideal.span ({u}:Set P.1)):
  let S':=blowupPoint S P
  let hdom:=blowupPoint_dominates S P
  let Ds:=strictTransform S' S hdom D_u
  let E:=excDiv S P
  let B:=blowupChartSubalg P x u
  ∃(P₀:S'.toProjModel.ClosedPt) (hB_le:B≤P₀.1)
   (_:∃(hQ:(Ideal.span ({(⟨x.1,le_blowupChartSubalg P x u x.2⟩:B),
     ⟨u.1/x.1,div_mem_blowupChartSubalg P x u⟩}:Set B)).IsMaximal),
    P₀.1= @locSubalgebra C K _ _ _ B _ hQ.isPrime)
   (hP₀_Ds:P₀.onDiv Ds)(hP₀_E:P₀.onDiv E),
   let x₀:P₀.1:=⟨x.1,hB_le (le_blowupChartSubalg P x u x.2)⟩
   let w₀:P₀.1:=⟨u.1/x.1,hB_le (div_mem_blowupChartSubalg P x u)⟩
   mapClosedPt hdom P₀=P ∧
   maximalIdeal P₀.1=Ideal.span ({x₀,w₀}:Set P₀.1) ∧
   (∀Q:S'.toProjModel.ClosedPt,(Q.onDiv Ds∧Q.onDiv E)↔Q=P₀) ∧
   ((maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom=Ideal.span ({x₀}:Set P₀.1)) ∧
   ((maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom=Ideal.span ({w₀}:Set P₀.1)):=by
 dsimp only
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom D_u
 let E:=excDiv S P
 let B:=blowupChartSubalg P x u
 let xB:B:=⟨x.1,le_blowupChartSubalg P x u x.2⟩
 let wB:B:=⟨u.1/x.1,div_mem_blowupChartSubalg P x u⟩
 have hQ_eq0:Ideal.span ({xB,wB-algebraMap C B 0}:Set B)=Ideal.span ({xB,wB}:Set B):=by
  rw[map_zero,sub_zero]
 obtain⟨hQ0,P₀,hP₀_eq,hP_le_P₀⟩:=blowupChart_closedPt_exists S P hmax 0
 have hQ:(Ideal.span ({xB,wB}:Set B)).IsMaximal:=hQ_eq0 ▸ hQ0
 have hP₀_loc:P₀.1= @locSubalgebra C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=by
  rw[hP₀_eq];congr 1
 have hB_le:B≤P₀.1:=by
  rw[hP₀_loc];exact @le_locSubalgebra C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime
 let x₀:P₀.1:=⟨x.1,hB_le xB.2⟩
 let w₀:P₀.1:=⟨u.1/x.1,hB_le wB.2⟩
 have hx0:x≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax).1
 have hx1:x.1≠0:=fun h0=>hx0 (Subtype.ext h0)
 have hmax_swap:maximalIdeal P.1=Ideal.span ({u,x}:Set P.1):=by rw[hmax,Set.pair_comm]
 have hu0:u≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).1
 have hu1:u.1≠0:=fun h0=>hu0 (Subtype.ext h0)

 have hmax₀:maximalIdeal P₀.1=Ideal.span ({x₀,w₀}:Set P₀.1):=by
  have:(Ideal.span ({xB,wB}:Set B)).IsPrime:=hQ.isPrime
  apply le_antisymm
  · intro f hf
    have hf_loc:f.1∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=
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
     have hinv_loc:inv.1∈ @locSubalgebra C K _ _ _ B (Ideal.span ({xB,wB}:Set B)) hQ.isPrime:=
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

 have hP₀_E:P₀.onDiv E:=by
  change P₀.1≤E.1
  rw[excDiv_val_eq_excDVR S P hmax,hP₀_loc]
  rintro y ⟨a,s,hs,rfl⟩
  refine⟨a,s,fun hmem=>hs ?_,rfl⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem

 have hmap₀:mapClosedPt hdom P₀=P:=mapClosedPt_eq_of_onDiv_excDiv S P P₀ hP₀_E


 have hDs_val:Ds.1=D_u.1:=strictTransform_val S' S hdom D_u
 have hx_not_Du:x∉(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=by
  rw[hDu_eq]
  exact(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_swap).2.2.1
 have hu_in_Du:u∈(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=by
  rw[hDu_eq];exact Ideal.subset_span rfl
 have hx_unit_Du:IsUnit (⟨x.1,hPu x.2⟩:D_u.1):=by
  by_contra hnu;exact hx_not_Du ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 have hw_in_Du:u.1/x.1∈D_u.1:=by
  rw[div_eq_mul_inv]
  exact D_u.1.mul_mem (hPu u.2) (inv_mem_of_notMem_maximalIdeal_pt (x:=(⟨x.1,hPu x.2⟩:D_u.1)) hx_not_Du)
 have hB_poly_Du:∀F:P.1[X],(blowupChartPolyHom P x u F).1∈D_u.1:=fun F=>by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂=>rw[map_add,Subalgebra.coe_add];exact D_u.1.add_mem h₁ h₂
  | monomial n a=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
   have hc:(blowupChartPolyHom P x u (Polynomial.C a)).1=a.1:=by simp[blowupChartPolyHom]
   have hx_ev:(blowupChartPolyHom P x u Polynomial.X).1=u.1/x.1:=by simp[blowupChartPolyHom]
   rw[hc,hx_ev]
   exact D_u.1.mul_mem (hPu a.2) (pow_mem hw_in_Du n)
 have hB_le_Du:B≤D_u.1:=by
  intro y hy
  obtain⟨F,hF⟩:=blowupChartPolyHom_surjective P x u ⟨y,hy⟩
  have hyEq:y=(blowupChartPolyHom P x u F).1:=(congr_arg Subtype.val hF).symm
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
 have hP₀_Ds:P₀.onDiv Ds:=by
  change P₀.1≤Ds.1;rw[hDs_val,hP₀_loc]
  rintro y ⟨a,s,hs,rfl⟩

  have hs_not_mDu:(⟨s.1,hB_le_Du s.2⟩:D_u.1)∉maximalIdeal D_u.1:=by
   intro hsm
   apply hs

   obtain⟨F,hF⟩:=blowupChartPolyHom_surjective P x u s
   have hs0:P.ev (F.coeff 0)=0:=by
    obtain⟨G,hG⟩:∃G:P.1[X],F=Polynomial.C (F.coeff 0)+Polynomial.X*G:=
     ⟨F.divX,(Polynomial.X_mul_divX_add F).symm.trans (add_comm _ _)⟩
    have hs_eq:(⟨s.1,hB_le_Du s.2⟩:D_u.1) =
      ⟨(F.coeff 0).1,hPu (F.coeff 0).2⟩+⟨u.1/x.1,hw_in_Du⟩*⟨(blowupChartPolyHom P x u G).1,hB_le_Du (blowupChartPolyHom P x u G).2⟩:=by
     apply Subtype.ext;dsimp only
     rw[←hF,hG,map_add,map_mul];simp[blowupChartPolyHom]
    have hf0_mDu:(⟨(F.coeff 0).1,hPu (F.coeff 0).2⟩:D_u.1)∈maximalIdeal D_u.1:=by
     have:=(maximalIdeal D_u.1).sub_mem hsm
      ((maximalIdeal D_u.1).mul_mem_right
       ⟨(blowupChartPolyHom P x u G).1,hB_le_Du (blowupChartPolyHom P x u G).2⟩ hw_mDu)
     rwa[hs_eq,add_sub_cancel_right] at this
    have hf0_mP:F.coeff 0∈maximalIdeal P.1:=by
     have:F.coeff 0∈(maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom:=hf0_mDu
     rw[hDu_eq] at this
     exact(Ideal.span_singleton_le_iff_mem _).mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) this
    exact(ProjModel.ClosedPt.ev_eq_zero_iff P (F.coeff 0)).mpr hf0_mP

   have hq0:(blowupChartQuotHom S P hmax s).eval 0=0:=by
    rw[←hF,blowupChartQuotHom_comp_polyHom S P hmax, ←Polynomial.coeff_zero_eq_eval_zero,
     Polynomial.coeff_map];exact hs0
   have hdvdX:Polynomial.X∣blowupChartQuotHom S P hmax s:=by
    rw[←sub_zero Polynomial.X, ←Polynomial.C_0,Polynomial.dvd_iff_isRoot];exact hq0
   obtain⟨q,hq⟩:=hdvdX
   obtain⟨b,hb⟩:=blowupChartQuotHom_surjective S P hmax q
   have hker:s-wB*b∈RingHom.ker (blowupChartQuotHom S P hmax):=by
    rw[RingHom.mem_ker,map_sub,map_mul,blowupChartQuotHom_tB S P hmax,hb,hq,sub_self]
   rw[blowupChartQuotHom_ker S P hmax,Ideal.mem_span_singleton] at hker
   obtain⟨c,hc⟩:=hker
   have hs_rew:s=xB*c+wB*b:=eq_add_of_sub_eq hc
   rw[hs_rew]
   exact(Ideal.span ({xB,wB}:Set B)).add_mem
    ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
    ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  rw[div_eq_mul_inv]
  exact D_u.1.mul_mem (hB_le_Du a.2) (inv_mem_of_notMem_maximalIdeal_pt (x:=(⟨s.1,hB_le_Du s.2⟩:D_u.1)) hs_not_mDu)

 have huniq:∀Q:S'.toProjModel.ClosedPt,(Q.onDiv Ds∧Q.onDiv E)↔Q=P₀:=by
  obtain⟨_,P₁,hP₁_iff,_⟩:=strictTransform_param_meets_excDiv_unique S P hmax_swap D_u hPu hDu_eq
  have hEq:P₀=P₁:=(hP₁_iff P₀).mp ⟨hP₀_Ds,hP₀_E⟩
  subst hEq;exact hP₁_iff

 have hx₀_prime:Prime x₀:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax₀).2.1
 have hw₀_prime:Prime w₀:=
  (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rwa[Set.pair_comm]:maximalIdeal P₀.1=Ideal.span ({w₀,x₀}:Set P₀.1))).2.1
 have hE_eq:(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom=Ideal.span ({x₀}:Set P₀.1):=by
  have hht:=primeDiv_comap_height_one S' P₀ E hP₀_E
  have hne0:x₀≠0:=fun h0=>hx1 (congr_arg Subtype.val h0)
  have hx_in:x₀∈(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom:=by
   have hord:0<S'.ordVal E x.1:=by
    rw[ordVal_excDiv_eq_multAt S P hx0]
    have:1≤ multAt P.1 x:=(multAt_pos_iff_mem_maximalIdeal hx0).mpr
     (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
    omega
   exact((dvrOrd_pos_iff E.1 hx1).mp hord).2
  have hle:Ideal.span ({x₀}:Set P₀.1)≤(maximalIdeal E.1).comap (Subalgebra.inclusion hP₀_E).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hx_in
  have hsp_prime:(Ideal.span ({x₀}:Set P₀.1)).IsPrime:=(Ideal.span_singleton_prime hne0).mpr hx₀_prime
  have hsp_ne_bot:Ideal.span ({x₀}:Set P₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hne0
  have:=hht.1
  exact(LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 have hDs_eq:(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom=Ideal.span ({w₀}:Set P₀.1):=by
  have hht:=primeDiv_comap_height_one S' P₀ Ds hP₀_Ds
  have hne0:w₀≠0:=fun h0=>div_ne_zero hu1 hx1 (congr_arg Subtype.val h0)
  have hw_in:w₀∈(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom:=by
   have hord_Du:0<S.ordVal D_u (u.1/x.1):=
    (dvrOrd_pos_iff D_u.1 (div_ne_zero hu1 hx1)).mpr ⟨hw_in_Du,hw_mDu⟩
   have hord_Ds:0<S'.ordVal Ds (u.1/x.1):=by
    rwa[ordVal_congr_subalg hDs_val]
   exact((dvrOrd_pos_iff Ds.1 (div_ne_zero hu1 hx1)).mp hord_Ds).2
  have hle:Ideal.span ({w₀}:Set P₀.1)≤(maximalIdeal Ds.1).comap (Subalgebra.inclusion hP₀_Ds).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hw_in
  have hsp_prime:(Ideal.span ({w₀}:Set P₀.1)).IsPrime:=(Ideal.span_singleton_prime hne0).mpr hw₀_prime
  have hsp_ne_bot:Ideal.span ({w₀}:Set P₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hne0
  have:=hht.1
  exact(LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 exact⟨P₀,hB_le,⟨hQ,hP₀_loc⟩,hP₀_Ds,hP₀_E,hmap₀,hmax₀,huniq,hE_eq,hDs_eq⟩
structure BlowupChainData(S0:SmoothProjSurface C K)
  (D0 C0:S0.toProjModel.PrimeDiv)(P0:S0.toProjModel.ClosedPt)
  (z_i:C)(x0 u0 g0:P0.1) where
 r:ℕ
 hr_pos:1≤r
 S_prev:SmoothProjSurface C K
 hdom_prev:Dominates S_prev.toProjModel S0.toProjModel
 P_prev:S_prev.toProjModel.ClosedPt
 hP_prev_map:mapClosedPt hdom_prev P_prev=P0
 hP_prev_D:P_prev.onDiv (strictTransform S_prev S0 hdom_prev D0)
 hP_prev_C:P_prev.onDiv (strictTransform S_prev S0 hdom_prev C0)
 x_prev:P_prev.1
 u_prev:P_prev.1
 hx_prev:x_prev.1=x0.1
 hu_prev:u_prev.1=u0.1/x0.1^(r-1)
 hmax_prev:maximalIdeal P_prev.1=Ideal.span ({x_prev,u_prev}:Set P_prev.1)
 hC_prev_eq:(maximalIdeal (strictTransform S_prev S0 hdom_prev C0).1).comap
   (Subalgebra.inclusion hP_prev_C).toRingHom=Ideal.span ({u_prev}:Set P_prev.1)
 P_end:(blowupPoint S_prev P_prev).toProjModel.ClosedPt
 hP_end_C:P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
  (strictTransform S_prev S0 hdom_prev C0))
 hP_end_E:P_end.onDiv (excDiv S_prev P_prev)
 hP_end_not_D:¬ P_end.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
  (strictTransform S_prev S0 hdom_prev D0))
 hP_end_uniq:∀Q:(blowupPoint S_prev P_prev).toProjModel.ClosedPt,
  (Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
   (strictTransform S_prev S0 hdom_prev C0))∧Q.onDiv (excDiv S_prev P_prev))↔Q=P_end
 hP_end_loc:∃(hQ:(Ideal.span ({(⟨x_prev.1,le_blowupChartSubalg P_prev x_prev u_prev x_prev.2⟩:blowupChartSubalg P_prev x_prev u_prev),
   ⟨u_prev.1/x_prev.1,div_mem_blowupChartSubalg P_prev x_prev u_prev⟩}:Set (blowupChartSubalg P_prev x_prev u_prev))).IsMaximal),
  P_end.1= @locSubalgebra C K _ _ _ (blowupChartSubalg P_prev x_prev u_prev) _ hQ.isPrime
 hdrop_ge_all_of_m2:
  2≤ multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
  (localInter S0 P0 D0 C0:ℤ) ≤
   inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
   inter (blowupPoint S_prev P_prev)
    (canonicalDiv (blowupPoint S_prev P_prev) +
     Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
      (strictTransform S_prev S0 hdom_prev D0)) 1)
    (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
     (strictTransform S_prev S0 hdom_prev D0)) 1)
 hdrop_ge_sub_one_of_tang:
  multAt P_prev.1 (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0))=1 →
  2≤LocalSurface2D7000.localInterLength P_prev.1 x_prev
   (localEq S_prev P_prev (strictTransform S_prev S0 hdom_prev D0)) →
  (localInter S0 P0 D0 C0:ℤ) ≤
   inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
   inter (blowupPoint S_prev P_prev)
    (canonicalDiv (blowupPoint S_prev P_prev) +
     Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
      (strictTransform S_prev S0 hdom_prev D0)) 1)
    (Finsupp.single (strictTransform (blowupPoint S_prev P_prev) S_prev (blowupPoint_dominates S_prev P_prev)
     (strictTransform S_prev S0 hdom_prev D0)) 1)+1
 n_r:ℕ
 hn_r_pos:1≤n_r
 hn_r_le:n_r≤localInter S0 P0 D0 C0+LocalSurface2D7000.localInterLength P0.1 g0 u0
 Φ_r:blowupChartSubalg P_prev x_prev u_prev
 hΦ_val:zk C K-algebraMap C K z_i=x0.1^n_r*Φ_r.1
 hordE_Φ:(blowupPoint S_prev P_prev).ordVal (excDiv S_prev P_prev) Φ_r.1=0
 hφ_ne0:blowupChartQuotHom S_prev P_prev hmax_prev Φ_r≠0
 hφ_deg:(blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).natDegree≤n_r
 hφ_zero:(blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).eval 0=0
 hDw_Φ_mem:x0.1^r*(derZ C K u0.1)⁻¹/x0.1^n_r∈blowupChartSubalg P_prev x_prev u_prev
 hDw_Φ_quot:blowupChartQuotHom S_prev P_prev hmax_prev ⟨x0.1^r*(derZ C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩ =
  (blowupChartQuotHom S_prev P_prev hmax_prev Φ_r).derivative
 hW_inter_ge:∀W0:S0.toProjModel.PrimeDiv,W0≠D0 →
  (∃Q:(blowupPoint S_prev P_prev).toProjModel.ClosedPt,Q.onDiv (excDiv S_prev P_prev) ∧
   Q.onDiv (strictTransform (blowupPoint S_prev P_prev) S0
    ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) W0)) →
  localInter S0 P0 D0 C0≤localInter S0 P0 W0 D0
 hiso_off_P0:∀Q:S0.toProjModel.ClosedPt,Q≠P0 →
  ∃Q':(blowupPoint S_prev P_prev).toProjModel.ClosedPt,
   Q'.1=Q.1∧mapClosedPt ((blowupPoint_dominates S_prev P_prev).trans hdom_prev) Q'=Q
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma strictTransform_trans(S₂ S₁ S0:SmoothProjSurface C K)
  (h21:Dominates S₂.toProjModel S₁.toProjModel)
  (h10:Dominates S₁.toProjModel S0.toProjModel)
  (D:S0.toProjModel.PrimeDiv):
  strictTransform S₂ S₁ h21 (strictTransform S₁ S0 h10 D) =
   strictTransform S₂ S0 (h21.trans h10) D:=by
 apply Subtype.ext
 rw[strictTransform_val S₂ S₁ h21,strictTransform_val S₁ S0 h10,strictTransform_val S₂ S0]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma mapClosedPt_trans{S₂ S₁ S0:ProjModel C K}
  (h21:Dominates S₂ S₁)(h10:Dominates S₁ S0)(Q:S₂.ClosedPt):
  mapClosedPt (h21.trans h10) Q=mapClosedPt h10 (mapClosedPt h21 Q):=by
 have hle:(mapClosedPt h10 (mapClosedPt h21 Q)).1≤Q.1:=
  (mapClosedPt_le h10 (mapClosedPt h21 Q)).trans (mapClosedPt_le h21 Q)
 exact mapClosedPt_unique (mapClosedPt_le (h21.trans h10) Q) hle
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
private lemma blowup_step_g_factor (S_k:SmoothProjSurface C K)
  (P_k:S_k.toProjModel.ClosedPt) (C_k:S_k.toProjModel.PrimeDiv) (hPk_C:P_k.onDiv C_k)
  {x_k u_k g_k:P_k.1}
  (hmax_k:maximalIdeal P_k.1=Ideal.span ({x_k,u_k}:Set P_k.1))
  (hCk_eq:(maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom=Ideal.span ({u_k}:Set P_k.1))
  (hg_k_ne0:g_k≠0) (hg_k_ord:S_k.ordVal C_k g_k.1=0)
  (P':(blowupPoint S_k P_k).toProjModel.ClosedPt)
  (hB_le:blowupChartSubalg P_k x_k u_k≤P'.1)
  (hP'_C:P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k))
  (hP'_E:P'.onDiv (excDiv S_k P_k))
  (hmax':maximalIdeal P'.1=Ideal.span ({(⟨x_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩:P'.1),
   ⟨u_k.1/x_k.1,hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩}:Set P'.1))
  (hP'_uniq : ∀ Q:(blowupPoint S_k P_k).toProjModel.ClosedPt,
   (Q.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k) ∧
    Q.onDiv (excDiv S_k P_k))↔Q=P')
  (hC'_eq:(maximalIdeal (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) C_k).1).comap
   (Subalgebra.inclusion hP'_C).toRingHom =
    Ideal.span ({(⟨u_k.1/x_k.1,hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩:P'.1)}:Set P'.1)) :
  let S':=blowupPoint S_k P_k
  let hdom_step:=blowupPoint_dominates S_k P_k
  let C':=strictTransform S' S_k hdom_step C_k
  let E':=excDiv S_k P_k
  let B:=blowupChartSubalg P_k x_k u_k
  let c_k:=multAt P_k.1 g_k
  ∃ hg'_mem_B:g_k.1/x_k.1^c_k∈B,
   S'.ordVal E' (g_k.1/x_k.1^c_k)=0 ∧
   S'.ordVal C' (g_k.1/x_k.1^c_k)=0 ∧
   c_k+LocalSurface2D7000.localInterLength P'.1
     ⟨g_k.1/x_k.1^c_k,hB_le hg'_mem_B⟩
     ⟨u_k.1/x_k.1,hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩ =
    LocalSurface2D7000.localInterLength P_k.1 g_k u_k ∧
   (blowupChartQuotHom S_k P_k hmax_k ⟨g_k.1/x_k.1^c_k,hg'_mem_B⟩).natDegree≤c_k:=by
 dsimp only
 let S':=blowupPoint S_k P_k
 let hdom_step:=blowupPoint_dominates S_k P_k
 let C':=strictTransform S' S_k hdom_step C_k
 let E':=excDiv S_k P_k
 let B:=blowupChartSubalg P_k x_k u_k
 let c_k:=multAt P_k.1 g_k
 let x':P'.1:=⟨x_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
 let u':P'.1:=⟨u_k.1/x_k.1,hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
 have hx_k0:x_k≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
 have hx_k1:x_k.1≠0:=fun h => hx_k0 (Subtype.ext h)
 have hu_k0:u_k≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
  (by rw [hmax_k,Set.pair_comm])).1
 have hu_k1:u_k.1≠0:=fun h => hu_k0 (Subtype.ext h)
 have hg_k1:g_k.1≠0:=fun h => hg_k_ne0 (Subtype.ext h)
 have hgk_in_span:g_k∈Ideal.span ({x_k,u_k}:Set P_k.1)^c_k:=hmax_k ▸ mem_pow_multAt hg_k_ne0
 obtain ⟨a_hom,ha_hom⟩:=(mem_pow_span_pair_iff_exists_homog x_k u_k c_k g_k).mp hgk_in_span
 have hdiv_eq:g_k.1/x_k.1^c_k = ∑ j:Fin (c_k+1),(a_hom j).1*(u_k.1/x_k.1)^(j:ℕ):=by
  have hcoe:g_k.1 = ∑ j:Fin (c_k+1),(a_hom j).1*x_k.1^(c_k-(j:ℕ))*u_k.1^(j:ℕ):=by
   have h1:=congr_arg (Subalgebra.val P_k.1) ha_hom
   rw [map_sum] at h1
   exact h1.trans (Finset.sum_congr rfl fun j _ => rfl)
  rw [hcoe,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← div_eq_mul_inv]
  have hj:(j:ℕ)≤c_k:=Nat.lt_succ_iff.mp j.2
  have hpow_sp:x_k.1^c_k=x_k.1^(c_k-(j:ℕ))*x_k.1^(j:ℕ):=by
   rw [← pow_add,Nat.sub_add_cancel hj]
  rw [div_pow,hpow_sp]; field_simp [pow_ne_zero _ hx_k1]
 have hg'_mem_B:g_k.1/x_k.1^c_k∈B:=by
  rw [hdiv_eq]
  exact B.sum_mem fun j _ => B.mul_mem (le_blowupChartSubalg P_k x_k u_k (a_hom j).2)
   (pow_mem (div_mem_blowupChartSubalg P_k x_k u_k) (j:ℕ))
 let g'B:B:=⟨g_k.1/x_k.1^c_k,hg'_mem_B⟩
 let g':P'.1:=⟨g_k.1/x_k.1^c_k,hB_le hg'_mem_B⟩
 have hg'_ord_E:S'.ordVal E' g'.1=0:=by
  have hord_x:S'.ordVal E' x_k.1=1:=by
   rw [ordVal_excDiv_eq_multAt S_k P_k hx_k0]
   exact_mod_cast (param_left_multAt_one hmax_k).2
  have hord_g:S'.ordVal E' g_k.1=(c_k:ℤ):=ordVal_excDiv_eq_multAt S_k P_k hg_k_ne0
  change S'.ordVal E' (g_k.1/x_k.1^c_k)=0
  rw [ordVal_div S' E' hg_k1 (pow_ne_zero c_k hx_k1),
   ordVal_pow S' E' hx_k1,hord_g,hord_x,mul_one,sub_self]
 have hg'_ord_C:S'.ordVal C' g'.1=0:=by
  have hx_ordC:S_k.ordVal C_k x_k.1=0:=by
   have hx_nn:0≤S_k.ordVal C_k x_k.1:=(dvrOrd_nonneg_iff C_k.1 hx_k1).mpr (hPk_C x_k.2)
   by_contra hne0
   have hpos:0<S_k.ordVal C_k x_k.1:=by omega
   have hm:x_k∈(maximalIdeal C_k.1).comap (Subalgebra.inclusion hPk_C).toRingHom :=
    ((dvrOrd_pos_iff C_k.1 hx_k1).mp hpos).2
   rw [hCk_eq] at hm
   exact (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
    (by rw [hmax_k,Set.pair_comm])).2.2.1 hm
  rw [ordVal_congr_subalg (strictTransform_val S' S_k hdom_step C_k)]
  change S_k.ordVal C_k (g_k.1/x_k.1^c_k)=0
  rw [ordVal_div S_k C_k hg_k1 (pow_ne_zero c_k hx_k1),
   ordVal_pow S_k C_k hx_k1,hg_k_ord,hx_ordC,mul_zero,sub_zero]
 have hlen_eq:c_k+LocalSurface2D7000.localInterLength P'.1 g' u' =
   LocalSurface2D7000.localInterLength P_k.1 g_k u_k:=by
  have hblow:=sum_localInterLength_blowupPoint S_k P_k C_k hPk_C hg_k_ne0 hg_k_ord
  dsimp only at hblow
  let overC:=(finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).toFinset
  have hP'_mem:P'∈overC :=
   (finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mpr ⟨hP'_C,hP'_E⟩
  have hsum_one : ∑ Q∈overC.attach,
    (LocalSurface2D7000.localInterLength Q.1.1
     ⟨g_k.1,(mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q.1
      ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2).2 ▸
       mapClosedPt_le hdom_step Q.1) g_k.2⟩
     (localEq S' Q.1 C'):ℤ) =
    (LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
     (localEq S' P' C'):ℤ):=by
   rw [Finset.sum_eq_single ⟨P',hP'_mem⟩]
   · intro Q _ hQP
     exfalso; apply hQP; apply Subtype.ext
     exact (hP'_uniq Q.1).mp ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k C_k)).mem_toFinset.mp Q.2)
   · intro hnot; exact absurd (Finset.mem_attach overC ⟨P',hP'_mem⟩) hnot
  rw [hsum_one] at hblow
  have hass_k:Associated (localEq S_k P_k C_k) u_k :=
   Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S_k P_k C_k hPk_C).symm.trans hCk_eq)
  have hass':Associated (localEq S' P' C') u' :=
   Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' C' hP'_C).symm.trans hC'_eq)
  have hlen_k:LocalSurface2D7000.localInterLength P_k.1 g_k (localEq S_k P_k C_k) =
    LocalSurface2D7000.localInterLength P_k.1 g_k u_k:=by
   rw [LocalSurface2D7000.localInterLength_comm,localInterLength_of_associated g_k hass_k,
    LocalSurface2D7000.localInterLength_comm]
  have hlen':LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩
    (localEq S' P' C') =
    LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u':=by
   rw [LocalSurface2D7000.localInterLength_comm,localInterLength_of_associated _ hass',
    LocalSurface2D7000.localInterLength_comm]
  rw [hlen_k,hlen'] at hblow
  have hx'_ne0:x'≠0:=fun h => hx_k1 (congr_arg Subtype.val h)
  have hu'_ne0:u'≠0:=fun h => div_ne_zero hu_k1 hx_k1 (congr_arg Subtype.val h)
  have hg'_ne0:g'≠0:=fun h =>
   hg_k1 ((div_eq_zero_iff.mp (congr_arg Subtype.val h:g_k.1/x_k.1^c_k=0)).resolve_right
    (pow_ne_zero c_k hx_k1))
  have hmul_P':(⟨g_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩:P'.1)=x'^c_k*g':=by
   apply Subtype.ext; push_cast
   change g_k.1=x_k.1^c_k*(g_k.1/x_k.1^c_k)
   rw [mul_div_cancel₀ _ (pow_ne_zero c_k hx_k1)]
  have hcop_x' : ∀ (p:Ideal P'.1) [p.IsPrime],p.height=1 → ¬ (x'∈p∧u'∈p):=by
   intro p hp hht ⟨hx_p,hu_p⟩
   have hle:maximalIdeal P'.1≤p:=by
    rw [hmax',Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨hx_p,hu_p⟩
   have heq:p=maximalIdeal P'.1:=le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) hle
   exact ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2 heq
  have hcop_g' : ∀ (p:Ideal P'.1) [p.IsPrime],p.height=1 → ¬ (g'∈p∧u'∈p):=by
   intro p hp hht ⟨hg_p,hu_p⟩
   have hu'_p:localEq S' P' C'∈p:=by
    obtain ⟨v,hv⟩:=hass'.symm
    rw [← hv]; exact p.mul_mem_right _ hu_p
   exact coprime_localEq_of_ordVal_zero S' C' hP'_C hg'_ne0 hg'_ord_C p hht ⟨hg_p,hu'_p⟩
  have hlen_xu:LocalSurface2D7000.localInterLength P'.1 x' u'=1 :=
   LocalSurface2D7000.localInterLength_params hmax'
  have hlen_xpow : ∀ m:ℕ,LocalSurface2D7000.localInterLength P'.1 (x'^m) u'=m:=by
   intro m
   induction m with
   | zero => rw [pow_zero]; exact LocalSurface2D7000.localInterLength_unit_left P'.1 isUnit_one u'
   | succ m ihm =>
    rw [pow_succ,LocalSurface2D7000.localInterLength_mul_left
     (pow_ne_zero m hx'_ne0) hx'_ne0 hu'_ne0
     (fun p hp hht ⟨hxm,hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem m hxm,hu_p⟩) hcop_x',
     ihm,hlen_xu]
  have hmul_len:LocalSurface2D7000.localInterLength P'.1 ⟨g_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k g_k.2)⟩ u' =
    c_k+LocalSurface2D7000.localInterLength P'.1 g' u':=by
   rw [hmul_P',LocalSurface2D7000.localInterLength_mul_left
    (pow_ne_zero c_k hx'_ne0) hg'_ne0 hu'_ne0
    (fun p hp hht ⟨hxm,hu_p⟩ => hcop_x' p hht ⟨hp.mem_of_pow_mem c_k hxm,hu_p⟩) hcop_g',
    hlen_xpow c_k]
  rw [hmul_len] at hblow; omega
 have hdeg_g':(blowupChartQuotHom S_k P_k hmax_k g'B).natDegree≤c_k:=by
  have hg'B_sum:g'B = ∑ j:Fin (c_k+1),
    (⟨(a_hom j).1,le_blowupChartSubalg P_k x_k u_k (a_hom j).2⟩:B) *
    (⟨u_k.1/x_k.1,div_mem_blowupChartSubalg P_k x_k u_k⟩:B)^(j:ℕ):=by
   apply Subtype.ext
   change g_k.1/x_k.1^c_k=(Subalgebra.val B) (∑ j:Fin (c_k+1),_)
   rw [map_sum,hdiv_eq]
   exact Finset.sum_congr rfl fun j _ => rfl
  rw [hg'B_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [map_mul,map_pow,blowupChartQuotHom_of_mem_P S_k P_k hmax_k (a_hom j),
   blowupChartQuotHom_tB S_k P_k hmax_k]
  exact (Polynomial.natDegree_C_mul_X_pow_le (P_k.ev (a_hom j)) (j:ℕ)).trans (Nat.lt_succ_iff.mp j.2)
 exact ⟨hg'_mem_B,hg'_ord_E,hg'_ord_C,hlen_eq,hdeg_g'⟩
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma blowup_step_mult_and_tang_le(S_k:SmoothProjSurface C K)
  (P_k:S_k.toProjModel.ClosedPt)(D_k:S_k.toProjModel.PrimeDiv)
  (P':(blowupPoint S_k P_k).toProjModel.ClosedPt)
  (hP'_E:P'.onDiv (excDiv S_k P_k))
  (hP'_D:P'.onDiv (strictTransform (blowupPoint S_k P_k) S_k (blowupPoint_dominates S_k P_k) D_k))
  {x' u':P'.1}(hmax':maximalIdeal P'.1=Ideal.span ({x',u'}:Set P'.1))
  (hE'_eq:(maximalIdeal (excDiv S_k P_k).1).comap (Subalgebra.inclusion hP'_E).toRingHom =
   Ideal.span ({x'}:Set P'.1)):
  let S':=blowupPoint S_k P_k
  let D':=strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
  let m_k:=multAt P_k.1 (localEq S_k P_k D_k)
  multAt P'.1 (localEq S' P' D')≤ m_k ∧
   LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D')≤ m_k:=by
 dsimp only
 let S':=blowupPoint S_k P_k
 let D':=strictTransform S' S_k (blowupPoint_dominates S_k P_k) D_k
 let E':=excDiv S_k P_k
 let m_k:=multAt P_k.1 (localEq S_k P_k D_k)
 have hE'D'_inter:inter S' (Finsupp.single E' 1) (Finsupp.single D' 1)=(m_k:ℤ):=by
  have hpb:=blowupPoint_pullback_prime S_k P_k D_k
  have hD'eq:Finsupp.single D' 1 =
    pullbackDiv S' S_k (Finsupp.single D_k 1)-(m_k:ℤ)•Finsupp.single E' 1:=by
   rw[hpb];abel
  rw[hD'eq,map_sub,map_smul,inter_comm S' (Finsupp.single E' 1),
   inter_pullback_excDiv S_k P_k,inter_excDiv_self S_k P_k]
  simp
 have hloc_le:(localInter S' P' E' D':ℤ)≤ inter S' (Finsupp.single E' 1) (Finsupp.single D' 1):=by
  rw[inter_single_single,one_mul,one_mul,primeInter_of_ne S' (strictTransform_ne_excDiv S_k P_k D_k).symm]
  unfold primeInterDistinct
  rw[dite_eq_right (strictTransform_ne_excDiv S_k P_k D_k).symm,Nat.cast_sum]
  have hle_nat:=Finset.single_le_sum (f:=fun Q=>localInter S' Q E' D')
   (fun _ _=>Nat.zero_le _)
   ((finite_common_closedPt S' (strictTransform_ne_excDiv S_k P_k D_k).symm).mem_toFinset.mpr ⟨hP'_E,hP'_D⟩)
  exact_mod_cast hle_nat
 have hlen_ge:multAt P'.1 (localEq S' P' D')≤localInter S' P' E' D':=by
  have hmultE':multAt P'.1 (localEq S' P' E')=1:=
   (strictTransform_param_meets_excDiv_unique S' P' hmax' E' hP'_E hE'_eq).1
  have hdropED:=sum_localInter_strictTransform_over_pt S' P'
   (strictTransform_ne_excDiv S_k P_k D_k).symm
  dsimp only[E',D',S'] at hdropED hmultE' ⊢
  rw[hmultE',one_mul] at hdropED;omega
 have hassE:Associated (localEq S' P' E') x':=
  Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S' P' E' hP'_E).symm.trans hE'_eq)
 have hlen_eq:LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D')=localInter S' P' E' D':=by
  unfold localInter;rw[localInterLength_of_associated _ hassE]
 exact⟨by dsimp only[S',D',m_k] at hlen_ge hloc_le hE'D'_inter ⊢;omega,
  by dsimp only[S',D',m_k] at hlen_eq hloc_le hE'D'_inter ⊢;omega⟩
theorem exists_blowup_chain_along_ratLiftGraph(S0:SmoothProjSurface C K)
  {D0 C0:S0.toProjModel.PrimeDiv}(hDC0:D0≠C0)
  (P0:S0.toProjModel.ClosedPt)(hPD0:P0.onDiv D0)(hPC0:P0.onDiv C0)
  {z_i:C}{x0 u0 g0:P0.1}
  (hmax0:maximalIdeal P0.1=Ideal.span ({x0,u0}:Set P0.1))
  (hC0_eq:(maximalIdeal C0.1).comap (Subalgebra.inclusion hPC0).toRingHom=Ideal.span ({u0}:Set P0.1))
  (hzk_eq:zk C K-algebraMap C K z_i=u0.1*g0.1)
  (hg0_ord:S0.ordVal C0 g0.1=0)
  (hderZ_x0:derZ C K x0.1=0)(hderZ_u0:derZ C K u0.1≠0)
  (hDu0_mem:∀a:P0.1,derZ C K a.1/derZ C K u0.1∈P0.1):
  Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0):=by
 have hx0_ne0:x0≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0).1
 have hx01:x0.1≠0:=fun h=>hx0_ne0 (Subtype.ext h)
 have hmax0_swap:maximalIdeal P0.1=Ideal.span ({u0,x0}:Set P0.1):=by rw[hmax0,Set.pair_comm]
 have hu0_ne0:u0≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax0_swap).1
 have hu01:u0.1≠0:=fun h=>hu0_ne0 (Subtype.ext h)
 have hg0_ne0:g0≠0:=fun h0=>
  zk_sub_const_ne_zero z_i (by rw[hzk_eq,show g0.1=0 from congr_arg Subtype.val h0,mul_zero])
 have hg01:g0.1≠0:=fun h=>hg0_ne0 (Subtype.ext h)

 have hlen_g0_u0:LocalSurface2D7000.localInterLength P0.1 g0 (localEq S0 P0 C0) =
   LocalSurface2D7000.localInterLength P0.1 g0 u0:=by
  have hass:Associated (localEq S0 P0 C0) u0:=
   Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S0 P0 C0 hPC0).symm.trans hC0_eq)
  rw[LocalSurface2D7000.localInterLength_comm,localInterLength_of_associated g0 hass,
   LocalSurface2D7000.localInterLength_comm]

 let Du:Derivation C K K:=(derZ C K u0.1)⁻¹•derZ C K
 have hDu_apply:∀y:K,Du y=derZ C K y/derZ C K u0.1:=fun y=>by
  dsimp only[Du];rw[smul_apply,smul_eq_mul,div_eq_inv_mul]
 have hDu_x0:Du x0.1=0:=by rw[hDu_apply,hderZ_x0,zero_div]
 have hDu_u0:Du u0.1=1:=by rw[hDu_apply,div_self hderZ_u0]
 have hDu_P0:∀a:P0.1,Du a.1∈P0.1:=fun a=>by rw[hDu_apply];exact hDu0_mem a

 suffices ∀(N:ℕ) (k:ℕ) (S_k:SmoothProjSurface C K) (hdom_k:Dominates S_k.toProjModel S0.toProjModel)
   (P_k:S_k.toProjModel.ClosedPt)(hPk_map:mapClosedPt hdom_k P_k=P0)
   (hPk_D:P_k.onDiv (strictTransform S_k S0 hdom_k D0))
   (hPk_C:P_k.onDiv (strictTransform S_k S0 hdom_k C0))
   (x_k u_k g_k:P_k.1)(hx_k:x_k.1=x0.1)(hu_k:u_k.1=u0.1/x0.1^k)
   (hmax_k:maximalIdeal P_k.1=Ideal.span ({x_k,u_k}:Set P_k.1))
   (hCk_eq:(maximalIdeal (strictTransform S_k S0 hdom_k C0).1).comap
    (Subalgebra.inclusion hPk_C).toRingHom=Ideal.span ({u_k}:Set P_k.1))
   (c_sum:ℕ)(hzk_k:zk C K-algebraMap C K z_i=x0.1^(k+c_sum)*(u_k.1*g_k.1))
   (hg_k_ord:S_k.ordVal (strictTransform S_k S0 hdom_k C0) g_k.1=0)
   (hcsum_le:c_sum+LocalSurface2D7000.localInterLength P_k.1 g_k u_k =
    LocalSurface2D7000.localInterLength P0.1 g0 u0)
   (hDu_k:∀a:P_k.1,x0.1^k*Du a.1∈P_k.1)
   (I_k:ℕ)(hI_eq:I_k+localInter S_k P_k (strictTransform S_k S0 hdom_k D0)
    (strictTransform S_k S0 hdom_k C0)=localInter S0 P0 D0 C0)
   (hI_le_k:k≤I_k)
   (hprev_inv:(k=0∧I_k=0 ∧
     inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) =
      inter S_k (canonicalDiv S_k+Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
       (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)) ∨
    ∃m_last:ℕ,1≤ m_last ∧
     multAt P_k.1 (localEq S_k P_k (strictTransform S_k S0 hdom_k D0))≤ m_last ∧
     LocalSurface2D7000.localInterLength P_k.1 x_k
      (localEq S_k P_k (strictTransform S_k S0 hdom_k D0))≤ m_last ∧
     (2≤ m_last→(I_k:ℤ) ≤
      inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S_k (canonicalDiv S_k+Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)
       (Finsupp.single (strictTransform S_k S0 hdom_k D0) 1)))
   (hW_ge:∀W0:S0.toProjModel.PrimeDiv,W0≠D0 →
    P_k.onDiv (strictTransform S_k S0 hdom_k W0) →
    I_k+localInter S_k P_k (strictTransform S_k S0 hdom_k W0)
     (strictTransform S_k S0 hdom_k D0)≤localInter S0 P0 W0 D0)
   (hiso_k:∀Q:S0.toProjModel.ClosedPt,Q≠P0 →
    ∃Q':S_k.toProjModel.ClosedPt,Q'.1=Q.1∧mapClosedPt hdom_k Q'=Q)
   (hN:localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0)≤N),
   Nonempty (BlowupChainData S0 D0 C0 P0 z_i x0 u0 g0) by
  have hdom0:Dominates S0.toProjModel S0.toProjModel:=Dominates.refl _
  have hD0_st:strictTransform S0 S0 hdom0 D0=D0:=Subtype.ext (strictTransform_val S0 S0 hdom0 D0)
  have hC0_st:strictTransform S0 S0 hdom0 C0=C0:=Subtype.ext (strictTransform_val S0 S0 hdom0 C0)
  have hmap_refl:∀Q:S0.toProjModel.ClosedPt,mapClosedPt hdom0 Q=Q:=fun Q=>
   mapClosedPt_unique (mapClosedPt_le hdom0 Q) le_rfl
  have hC0_eq_st:(maximalIdeal (strictTransform S0 S0 hdom0 C0).1).comap
    (Subalgebra.inclusion (hC0_st.symm ▸ hPC0)).toRingHom=Ideal.span ({u0}:Set P0.1):=by
   have hgen:∀(C':S0.toProjModel.PrimeDiv) (hEq:C'=C0) (hP':P0.onDiv C'),
     (maximalIdeal C'.1).comap (Subalgebra.inclusion hP').toRingHom=Ideal.span ({u0}:Set P0.1):=by
    rintro _ rfl _;exact hC0_eq
   exact hgen _ hC0_st _
  exact this (localInter S0 P0 D0 C0) 0 S0 hdom0 P0 (hmap_refl P0)
   (hD0_st.symm ▸ hPD0) (hC0_st.symm ▸ hPC0) x0 u0 g0 rfl (by simp) hmax0
   hC0_eq_st 0 (by simp[hzk_eq])
   (by rw[hC0_st];exact hg0_ord) (by simp) (fun a=>by simp[hDu_P0 a])
   0 (by rw[hD0_st,hC0_st,zero_add]) le_rfl
   (Or.inl ⟨rfl,rfl,by rw[hD0_st]⟩)
   (fun W0 _ _=>by
    have hW0_st:strictTransform S0 S0 hdom0 W0=W0:=Subtype.ext (strictTransform_val S0 S0 hdom0 W0)
    rw[zero_add,hW0_st,hD0_st])
   (fun Q _=>⟨Q,rfl,hmap_refl Q⟩) (by rw[hD0_st,hC0_st])
 intro N
 induction N with
 | zero=>
  intro k S_k hdom_k P_k _ hPk_D hPk_C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN0

  exfalso
  have hDC_k:strictTransform S_k S0 hdom_k D0≠strictTransform S_k S0 hdom_k C0:=
   fun h=>hDC0 (strictTransform_injective S_k S0 hdom_k h)
  have hpos:0<localInter S_k P_k (strictTransform S_k S0 hdom_k D0) (strictTransform S_k S0 hdom_k C0):=
   (localInter_pos_iff S_k P_k hDC_k).mpr ⟨hPk_D,hPk_C⟩
  omega
 | succ N ih=>
  intro k S_k hdom_k P_k hPk_map hPk_D hPk_C x_k u_k g_k hx_k hu_k hmax_k hCk_eq
   c_sum hzk_k hg_k_ord hcsum_le hDu_k I_k hI_eq hI_le_k hprev_inv hW_ge hiso_k hN
  let D_k:=strictTransform S_k S0 hdom_k D0
  let C_k:=strictTransform S_k S0 hdom_k C0
  have hDC_k:D_k≠C_k:=fun h=>hDC0 (strictTransform_injective S_k S0 hdom_k h)
  let S':=blowupPoint S_k P_k
  let hdom_step:=blowupPoint_dominates S_k P_k
  let hdom':=hdom_step.trans hdom_k
  let D':=strictTransform S' S_k hdom_step D_k
  let C':=strictTransform S' S_k hdom_step C_k
  let E':=excDiv S_k P_k
  have hD'_tr:D'=strictTransform S' S0 hdom' D0:=strictTransform_trans S' S_k S0 hdom_step hdom_k D0
  have hC'_tr:C'=strictTransform S' S0 hdom' C0:=strictTransform_trans S' S_k S0 hdom_step hdom_k C0

  obtain⟨P',hB_le,hP'_loc,hP'_C,hP'_E,hP'_map_k,hmax',hP'_uniq,hE'_eq,hC'_eq⟩:=
   blowup_param_zero_pt_spec S_k P_k hmax_k C_k hPk_C hCk_eq
  let B:=blowupChartSubalg P_k x_k u_k
  let x':P'.1:=⟨x_k.1,hB_le (le_blowupChartSubalg P_k x_k u_k x_k.2)⟩
  let u':P'.1:=⟨u_k.1/x_k.1,hB_le (div_mem_blowupChartSubalg P_k x_k u_k)⟩
  have hx'_eq:x'.1=x0.1:=hx_k
  have hu'_eq:u'.1=u0.1/x0.1^(k+1):=by
   change u_k.1/x_k.1=u0.1/x0.1^(k+1)
   rw[hu_k,hx_k,div_div,pow_succ]
  have hP'_map:mapClosedPt hdom' P'=P0:=by
   rw[mapClosedPt_trans hdom_step hdom_k P',hP'_map_k,hPk_map]

  let m_k:ℕ:=multAt P_k.1 (localEq S_k P_k D_k)
  have hm_k_pos:1≤ m_k:=(multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k D_k)).mpr
   (IsLocalRing.le_maximalIdeal
    (localEq_span_of_onDiv S_k P_k D_k hPk_D ▸ (primeDiv_comap_height_one S_k P_k D_k hPk_D).1).ne_top
    (Ideal.subset_span rfl))
  have hmult_Ck:multAt P_k.1 (localEq S_k P_k C_k)=1:=
   (strictTransform_param_meets_excDiv_unique S_k P_k (by rw[hmax_k,Set.pair_comm]) C_k hPk_C hCk_eq).1
  have hDC_drop:localInter S_k P_k D_k C_k=m_k+localInter S' P' D' C':=by
   have hsum:=sum_localInter_strictTransform_over_pt S_k P_k hDC_k
   dsimp only at hsum
   rw[hmult_Ck,mul_one] at hsum
   have hterm: ∑Q∈((finite_common_closedPt S' (fun h=>hDC_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
     (fun Q=>Q.onDiv E'),localInter S' Q D' C'=localInter S' P' D' C':=by
    by_cases hP'D:P'.onDiv D'
    · rw[Finset.sum_eq_single P']
      · intro Q hQ hQP'
        obtain⟨hQDC,hQE⟩:=Finset.mem_filter.mp hQ
        obtain⟨_,hQC⟩:=
         (finite_common_closedPt S' (fun h=>hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
        exact absurd ((hP'_uniq Q).mp ⟨hQC,hQE⟩) hQP'
      · intro hnot
        exfalso;apply hnot
        exact Finset.mem_filter.mpr
         ⟨(finite_common_closedPt S' (fun h=>hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
          ⟨hP'D,hP'_C⟩,hP'_E⟩
    · rw[localInter_eq_zero_of_not_onDiv_left S' P' hP'D,Finset.sum_eq_zero]
      intro Q hQ
      obtain⟨hQDC,hQE⟩:=Finset.mem_filter.mp hQ
      obtain⟨hQD,hQC⟩:=
       (finite_common_closedPt S' (fun h=>hDC_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mp hQDC
      have hQP':Q=P':=(hP'_uniq Q).mp ⟨hQC,hQE⟩
      exact absurd (hQP' ▸ hQD) hP'D
   rw[hterm] at hsum;omega

  have hadj_drop:
    inter S_k (canonicalDiv S_k+Finsupp.single D_k 1) (Finsupp.single D_k 1) =
     inter S' (canonicalDiv S'+Finsupp.single D' 1) (Finsupp.single D' 1) +
      (m_k:ℤ)*((m_k:ℤ)-1):=
   blowup_adjunction_drop S_k P_k D_k

  have hg_k_ne0:g_k≠0:=fun h0=>
   zk_sub_const_ne_zero z_i (by rw[hzk_k,show g_k.1=0 from congr_arg Subtype.val h0,mul_zero,mul_zero])
  have hg_k1:g_k.1≠0:=fun h=>hg_k_ne0 (Subtype.ext h)
  let c_k:ℕ:=multAt P_k.1 g_k
  obtain⟨hg'_mem_B,hg'_ord_E,hg'_ord_C,hlen_step,hdeg_g'⟩:=
   blowup_step_g_factor S_k P_k C_k hPk_C hmax_k hCk_eq hg_k_ne0 hg_k_ord P' hB_le hP'_C hP'_E hmax' hP'_uniq hC'_eq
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
  have hcsum'_le:(c_sum+c_k)+LocalSurface2D7000.localInterLength P'.1 g' u' =
    LocalSurface2D7000.localInterLength P0.1 g0 u0:=by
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
  have hDnext_B_and_quot:=blowupChartQuotHom_der_eq_derivative S_k P_k hmax_k D_next hDnext_P hDnext_w
  have hDu_next:∀a:P'.1,x0.1^(k+1)*Du a.1∈P'.1:=fun a=>by
   obtain⟨hQ,hloc⟩:=hP'_loc
   have:=hQ.isPrime
   have ha_loc:a.1∈ @locSubalgebra C K _ _ _ (blowupChartSubalg P_k x_k u_k) _ hQ.isPrime:=
    (Set.ext_iff.mp (congr_arg SetLike.coe hloc) a.1).mp a.2
   have hmem:=der_mem_locSubalgebra_of_mem D_next hDnext_B_and_quot.1 ⟨a.1,ha_loc⟩
   have heq:D_next a.1=x0.1^(k+1)*Du a.1:=by
    dsimp only[D_next];rw[smul_apply,smul_eq_mul]
   exact(Set.ext_iff.mp (congr_arg SetLike.coe hloc) (x0.1^(k+1)*Du a.1)).mpr (heq ▸ hmem)

  have hiso':∀Q:S0.toProjModel.ClosedPt,Q≠P0 →
    ∃Q':S'.toProjModel.ClosedPt,Q'.1=Q.1∧mapClosedPt hdom' Q'=Q:=by
   intro Q hQne
   obtain⟨Qk,hQk_eq,hQk_map⟩:=hiso_k Q hQne
   have hQk_ne:Qk≠P_k:=fun h=>hQne (hQk_map.symm.trans (h ▸ hPk_map))
   obtain⟨Q',hQ'_eq⟩:=(blowupPoint_iso_off_pt S_k P_k Qk hQk_ne).2
   refine⟨Q',hQ'_eq.trans hQk_eq, ?_⟩
   rw[mapClosedPt_trans hdom_step hdom_k Q',
    mapClosedPt_unique (mapClosedPt_le hdom_step Q') (le_of_eq hQ'_eq.symm),hQk_map]

  by_cases hP'D:P'.onDiv D'
  ·
   have hN':localInter S' P' D' C'≤N:=by dsimp only[D_k,C_k] at hDC_drop;omega

   have hprev_inv':∃m_last:ℕ,1≤ m_last ∧
     multAt P'.1 (localEq S' P' D')≤ m_last ∧
     LocalSurface2D7000.localInterLength P'.1 x' (localEq S' P' D')≤ m_last ∧
     (2≤ m_last→((I_k+m_k:ℕ):ℤ) ≤
      inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S' (canonicalDiv S'+Finsupp.single D' 1) (Finsupp.single D' 1)):=by
    have hmt:=blowup_step_mult_and_tang_le S_k P_k D_k P' hP'_E hP'D hmax' hE'_eq
    refine⟨m_k,hm_k_pos,hmt.1,hmt.2, ?_⟩
    intro hm2
    have hmk_sq:(m_k:ℤ)≤(m_k:ℤ)*((m_k:ℤ)-1):=by
     have:(2:ℤ)≤(m_k:ℤ):=by exact_mod_cast hm2
     nlinarith
    rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,hm_le,_,himp⟩
    · push_cast;rw[hIk0,Nat.cast_zero,zero_add];linarith
    · have hIk_le:=himp (le_trans hm2 hm_le)
      push_cast;linarith

   have hW_ge':∀W0:S0.toProjModel.PrimeDiv,W0≠D0 →
     P'.onDiv (strictTransform S' S0 hdom' W0) →
     (I_k+m_k)+localInter S' P' (strictTransform S' S0 hdom' W0) (strictTransform S' S0 hdom' D0) ≤
      localInter S0 P0 W0 D0:=by
    intro W0 hWD0 hP'W
    let W_k:=strictTransform S_k S0 hdom_k W0
    let W':=strictTransform S' S_k hdom_step W_k
    have hW'_tr:W'=strictTransform S' S0 hdom' W0:=strictTransform_trans S' S_k S0 hdom_step hdom_k W0
    rw[←hW'_tr] at hP'W
    rw[←hW'_tr, ←hD'_tr]
    have hPk_W:P_k.onDiv W_k:=by
     change P_k.1≤W_k.1
     rw[←strictTransform_val S' S_k hdom_step W_k]
     exact(hP'_map_k ▸ mapClosedPt_le hdom_step P').trans hP'W
    have hWD_k:W_k≠D_k:=fun h=>hWD0 (strictTransform_injective S_k S0 hdom_k h)
    have hW_mult:1≤ multAt P_k.1 (localEq S_k P_k W_k):=
     (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
      (IsLocalRing.le_maximalIdeal
       (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
       (Ideal.subset_span rfl))
    have hdropW:=sum_localInter_strictTransform_over_pt S_k P_k hWD_k
    dsimp only at hdropW
    have hP'_le_sum:localInter S' P' W' D' ≤
      ∑Q∈((finite_common_closedPt S' (fun h=>hWD_k (strictTransform_injective S' S_k hdom_step h))).toFinset).filter
       (fun Q=>Q.onDiv E'),localInter S' Q W' D':=
     Finset.single_le_sum (f:=fun Q=>localInter S' Q W' D') (fun _ _=>Nat.zero_le _)
      (Finset.mem_filter.mpr
       ⟨(finite_common_closedPt S' (fun h=>hWD_k (strictTransform_injective S' S_k hdom_step h))).mem_toFinset.mpr
        ⟨hP'W,hP'D⟩,hP'_E⟩)
    have hmul_ge:m_k≤ multAt P_k.1 (localEq S_k P_k W_k)*m_k:=Nat.le_mul_of_pos_left m_k hW_mult
    have hle_WD:m_k+localInter S' P' W' D'≤localInter S_k P_k W_k D_k:=by
     dsimp only[m_k,S',hdom_step,W',D',E'] at hdropW hP'_le_sum hmul_ge ⊢
     omega
    have hihW:=hW_ge W0 hWD0 hPk_W
    dsimp only[W_k,D_k] at hle_WD
    omega
   have hC'_eq_st:(maximalIdeal (strictTransform S' S0 hdom' C0).1).comap
     (Subalgebra.inclusion (hC'_tr ▸ hP'_C)).toRingHom=Ideal.span ({u'}:Set P'.1):=by
    have hgen:∀(C'':S'.toProjModel.PrimeDiv) (hEq:C'=C'') (hP'':P'.onDiv C''),
      (maximalIdeal C''.1).comap (Subalgebra.inclusion hP'').toRingHom=Ideal.span ({u'}:Set P'.1):=by
     rintro _ rfl _;exact hC'_eq
    exact hgen _ hC'_tr _
   exact ih (k+1) S' hdom' P' hP'_map (hD'_tr ▸ hP'D) (hC'_tr ▸ hP'_C)
    x' u' g' hx'_eq hu'_eq hmax' hC'_eq_st
    (c_sum+c_k) hzk' (by rw[←hC'_tr];exact hg'_ord_C) hcsum'_le hDu_next
    (I_k+m_k) (by rw[←hD'_tr, ←hC'_tr];dsimp only[D_k,C_k] at hDC_drop;omega) (by omega)
    (Or.inr (by rwa[←hD'_tr])) hW_ge' hiso' (by rw[←hD'_tr, ←hC'_tr];exact hN')
  ·
   have hloc_end:localInter S' P' D' C'=0:=localInter_eq_zero_of_not_onDiv_left S' P' hP'D C'
   have hI_final:I_k+m_k=localInter S0 P0 D0 C0:=by dsimp only[D_k,C_k] at hDC_drop;omega

   let n_r:ℕ:=k+1+(c_sum+c_k)
   let Φ_r:B:=⟨u_k.1/x_k.1,div_mem_blowupChartSubalg P_k x_k u_k⟩*g'B
   have hΦ_val:zk C K-algebraMap C K z_i=x0.1^n_r*Φ_r.1:=hzk'
   have hn_r_pos:1≤n_r:=by omega
   have hn_r_le:n_r≤localInter S0 P0 D0 C0+LocalSurface2D7000.localInterLength P0.1 g0 u0:=by omega
   have hu'_ord_E:S'.ordVal E' (u_k.1/x_k.1)=0:=by
    have hu_k0:u_k≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
     (by rw[hmax_k,Set.pair_comm])).1
    have hx_k0:x_k≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1
    rw[ordVal_div S' E' (fun h=>hu_k0 (Subtype.ext h)) (fun h=>hx_k0 (Subtype.ext h)),
     ordVal_excDiv_eq_multAt S_k P_k hu_k0,ordVal_excDiv_eq_multAt S_k P_k hx_k0,
     (param_left_multAt_one (by rw[hmax_k,Set.pair_comm])).2,(param_left_multAt_one hmax_k).2,sub_self]
   have hordE_Φ:S'.ordVal E' Φ_r.1=0:=by
    have hu'_ne0:u_k.1/x_k.1≠0:=
     div_ne_zero (fun h=>(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair
      (by rw[hmax_k,Set.pair_comm])).1 (Subtype.ext h)) (hx_k.symm ▸ hx01)
    have hg'_ne0:g'B.1≠0:=div_ne_zero hg_k1 (pow_ne_zero c_k (hx_k.symm ▸ hx01))
    change S'.ordVal E' ((u_k.1/x_k.1)*g'B.1)=0
    rw[ordVal_mul S' E' hu'_ne0 hg'_ne0,hu'_ord_E,hg'_ord_E,add_zero]
   have hφ_ne0:blowupChartQuotHom S_k P_k hmax_k Φ_r≠0:=by
    intro h0
    have hker:Φ_r∈RingHom.ker (blowupChartQuotHom S_k P_k hmax_k):=h0
    rw[blowupChartQuotHom_ker S_k P_k hmax_k,Ideal.mem_span_singleton] at hker
    obtain⟨c,hc⟩:=hker
    have hΦ_ne0:Φ_r.1≠0:=fun h=>zk_sub_const_ne_zero z_i (by rw[hΦ_val,h,mul_zero])
    have hΦ_eq_xc:Φ_r.1=x_k.1*c.1:=by
     have h1:=congr_arg Subtype.val hc;exact h1
    have hc_ne0:c.1≠0:=fun h=>hΦ_ne0 (by rw[hΦ_eq_xc,h,mul_zero])
    have hord_c:0≤S'.ordVal E' c.1:=(dvrOrd_nonneg_iff E'.1 hc_ne0).mpr (by
     rw[excDiv_val_eq_excDVR S_k P_k hmax_k]
     exact @le_locSubalgebra C K _ _ _ B _ (blowupChart_excIdeal_prime S_k P_k hmax_k).1 c.1 c.2)
    have hord_x:S'.ordVal E' x_k.1=1:=by
     rw[ordVal_excDiv_eq_multAt S_k P_k (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_k).1]
     exact_mod_cast (param_left_multAt_one hmax_k).2
    have hord_mul:S'.ordVal E' Φ_r.1=S'.ordVal E' x_k.1+S'.ordVal E' c.1:=by
     rw[hΦ_eq_xc]
     exact ordVal_mul S' E' (hx_k.symm ▸ hx01) hc_ne0
    omega
   have hφ_zero:(blowupChartQuotHom S_k P_k hmax_k Φ_r).eval 0=0:=by
    dsimp only[Φ_r]
    rw[map_mul,blowupChartQuotHom_tB S_k P_k hmax_k,Polynomial.eval_mul,Polynomial.eval_X,zero_mul]
   have hφ_deg:(blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree≤n_r:=by
    have hdeg_Φ:(blowupChartQuotHom S_k P_k hmax_k Φ_r).natDegree≤1+c_k:=by
     dsimp only[Φ_r];rw[map_mul,blowupChartQuotHom_tB S_k P_k hmax_k]
     calc (Polynomial.X*blowupChartQuotHom S_k P_k hmax_k g'B).natDegree
       ≤ Polynomial.X.natDegree+(blowupChartQuotHom S_k P_k hmax_k g'B).natDegree:=
        Polynomial.natDegree_mul_le
      _≤1+c_k:=by rw[Polynomial.natDegree_X];dsimp only[g'B,c_k] at hdeg_g' ⊢;omega
    omega

   have hDnext_Φ:D_next Φ_r.1=x0.1^(k+1)*(derZ C K u0.1)⁻¹/x0.1^n_r:=by
    have hΦ_div:Φ_r.1=(zk C K-algebraMap C K z_i)*(x0.1^n_r)⁻¹:=by
     rw[←div_eq_mul_inv];exact eq_div_of_mul_eq (pow_ne_zero n_r hx01) (by rw[mul_comm, ←hΦ_val])
    rw[hΦ_div]
    dsimp only[D_next];rw[smul_apply,smul_eq_mul,hDu_apply]
    rw[(derZ C K).leibniz,Derivation.leibniz_inv,(derZ C K).leibniz_pow,hderZ_x0,
     map_sub,derZ_z0,Derivation.map_algebraMap,sub_zero]
    simp only[smul_eq_mul,nsmul_eq_mul,mul_zero]
    field_simp [hderZ_u0,pow_ne_zero n_r hx01];simp
   have hDw_Φ_mem:x0.1^(k+1)*(derZ C K u0.1)⁻¹/x0.1^n_r∈B:=
    hDnext_Φ ▸ hDnext_B_and_quot.1 Φ_r
   have hDw_Φ_quot:blowupChartQuotHom S_k P_k hmax_k
     ⟨x0.1^(k+1)*(derZ C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩ =
     (blowupChartQuotHom S_k P_k hmax_k Φ_r).derivative:=by
    have hsub:(⟨x0.1^(k+1)*(derZ C K u0.1)⁻¹/x0.1^n_r,hDw_Φ_mem⟩:B) =
      ⟨D_next Φ_r.1,hDnext_B_and_quot.1 Φ_r⟩:=Subtype.ext hDnext_Φ.symm
    rw[hsub];exact hDnext_B_and_quot.2 Φ_r (hDnext_B_and_quot.1 Φ_r)
   refine⟨{
    r:=k+1
    hr_pos:=Nat.succ_pos k
    S_prev:=S_k
    hdom_prev:=hdom_k
    P_prev:=P_k
    hP_prev_map:=hPk_map
    hP_prev_D:=hPk_D
    hP_prev_C:=hPk_C
    x_prev:=x_k
    u_prev:=u_k
    hx_prev:=hx_k
    hu_prev:=by simpa using hu_k
    hmax_prev:=hmax_k
    hC_prev_eq:=hCk_eq
    P_end:=P'
    hP_end_C:=hP'_C
    hP_end_E:=hP'_E
    hP_end_not_D:=hP'D
    hP_end_uniq:=hP'_uniq
    hP_end_loc:=hP'_loc
    hdrop_ge_all_of_m2:=fun hm2=>by
     have hmk_sq:(m_k:ℤ)≤(m_k:ℤ)*((m_k:ℤ)-1):=by
      have:(2:ℤ)≤(m_k:ℤ):=by exact_mod_cast hm2
      nlinarith
     rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,hm_le,_,himp⟩
     · have hloc_eq:(localInter S0 P0 D0 C0:ℤ)=(m_k:ℤ):=by omega
       linarith
     · have hIk_le:=himp (le_trans hm2 hm_le)
       have hloc_eq:(localInter S0 P0 D0 C0:ℤ)=(I_k:ℤ)+(m_k:ℤ):=by exact_mod_cast hI_final.symm
       linarith
    hdrop_ge_sub_one_of_tang:=fun hm1 htang=>by
     have hmk1:m_k=1:=hm1
     have hmk0:(m_k:ℤ)*((m_k:ℤ)-1)=0:=by rw[hmk1];ring
     rcases hprev_inv with ⟨_,hIk0,hadj0⟩ | ⟨m_last,_,_,hlen_le,himp⟩
     · have hloc_eq:(localInter S0 P0 D0 C0:ℤ)=1:=by omega
       linarith
     · have hIk_le:=himp (le_trans htang hlen_le)
       have hloc_eq:(localInter S0 P0 D0 C0:ℤ)=(I_k:ℤ)+1:=by
        have:localInter S0 P0 D0 C0=I_k+1:=by omega
        exact_mod_cast this
       linarith
    n_r:=n_r
    hn_r_pos:=hn_r_pos
    hn_r_le:=hn_r_le
    Φ_r:=Φ_r
    hΦ_val:=hΦ_val
    hordE_Φ:=hordE_Φ
    hφ_ne0:=hφ_ne0
    hφ_deg:=hφ_deg
    hφ_zero:=hφ_zero
    hDw_Φ_mem:=hDw_Φ_mem
    hDw_Φ_quot:=hDw_Φ_quot
    hW_inter_ge:=fun W0 hWD0 ⟨Q,hQE,hQW⟩=>by
     let W_k:=strictTransform S_k S0 hdom_k W0
     let W':=strictTransform S' S_k hdom_step W_k
     have hW'_tr:W'=strictTransform S' S0 hdom' W0:=strictTransform_trans S' S_k S0 hdom_step hdom_k W0
     rw[←hW'_tr] at hQW
     have hQ_map:mapClosedPt hdom_step Q=P_k:=mapClosedPt_eq_of_onDiv_excDiv S_k P_k Q hQE
     have hPk_W:P_k.onDiv W_k:=by
      change P_k.1≤W_k.1
      rw[←strictTransform_val S' S_k hdom_step W_k]
      exact(hQ_map ▸ mapClosedPt_le hdom_step Q).trans hQW
     have hWD_k:W_k≠D_k:=fun h=>hWD0 (strictTransform_injective S_k S0 hdom_k h)
     have hW_mult:1≤ multAt P_k.1 (localEq S_k P_k W_k):=
      (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_k P_k W_k)).mpr
       (IsLocalRing.le_maximalIdeal
        (localEq_span_of_onDiv S_k P_k W_k hPk_W ▸ (primeDiv_comap_height_one S_k P_k W_k hPk_W).1).ne_top
        (Ideal.subset_span rfl))
     have hdropW:=sum_localInter_strictTransform_over_pt S_k P_k hWD_k
     dsimp only at hdropW
     have hmul_ge:m_k≤ multAt P_k.1 (localEq S_k P_k W_k)*m_k:=Nat.le_mul_of_pos_left m_k hW_mult
     have hle_WD:m_k≤localInter S_k P_k W_k D_k:=by
      dsimp only[m_k] at hmul_ge ⊢
      omega
     have hihW:=hW_ge W0 hWD0 hPk_W
     dsimp only[W_k,D_k] at hle_WD
     omega
    hiso_off_P0:=hiso'
   }⟩
end BlowupChain
end
end BranchContactChain7000
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace InsepFiber7000
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing IsDedekindDomain
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000
open SurfaceInter7000 SurfaceCanonical7000 SmoothAdjunction7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
private def ev2Hom{C L:Type*} [Field C][Field L][Algebra C L](u v:L):C[X][X] →ₐ[C] L:=
 { Polynomial.eval₂RingHom (Polynomial.aeval (R:=C) u).toRingHom v with
   commutes':=fun c=>by
    change Polynomial.eval₂ (Polynomial.aeval (R:=C) u).toRingHom v (Polynomial.C (Polynomial.C c)) =
     algebraMap C L c
    rw[Polynomial.eval₂_C]
    exact(Polynomial.aeval (R:=C) u).commutes c }
private lemma ev2Hom_C{C L:Type*} [Field C][Field L][Algebra C L](u v:L)(g:C[X]):
  ev2Hom (C:=C) u v (Polynomial.C g)=Polynomial.aeval (R:=C) u g:=
 Polynomial.eval₂_C _ _
private lemma ev2Hom_X{C L:Type*} [Field C][Field L][Algebra C L](u v:L):
  ev2Hom (C:=C) u v Polynomial.X=v:=
 Polynomial.eval₂_X _ _
private lemma aeval_mem_adjoin_pair{C L:Type*} [Field C][Field L][Algebra C L]
  {u:L}{M:IntermediateField C L}(hu:u∈M)(g:C[X]):
  Polynomial.aeval (R:=C) u g∈M:=by
 induction g using Polynomial.induction_on' with
 | add g₁ g₂ h₁ h₂=>rw[map_add];exact M.add_mem h₁ h₂
 | monomial m c=>
  rw[Polynomial.aeval_monomial]
  exact M.mul_mem (M.algebraMap_mem c) (pow_mem hu m)
private lemma ev2Hom_mem_adjoin{C L:Type*} [Field C][Field L][Algebra C L]
  {u v:L}{M:IntermediateField C L}(hu:u∈M)(hv:v∈M)(F:C[X][X]):
  ev2Hom (C:=C) u v F∈M:=by
 induction F using Polynomial.induction_on' with
 | add F₁ F₂ h₁ h₂=>rw[map_add];exact M.add_mem h₁ h₂
 | monomial n g=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,ev2Hom_C,ev2Hom_X]
  exact M.mul_mem (aeval_mem_adjoin_pair hu g) (pow_mem hv n)
private lemma X_horiz_of_pth_root_zbar{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  {D_j:S.toProjModel.PrimeDiv}
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  {p:ℕ}(hp:p.Prime)(hd_lt_p:Module.finrank (K0Field C) K<p)
  (y_z:IsLocalRing.ResidueField D_j.1)
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩):
  S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let zbar:L:=IsLocalRing.residue D_j.1
  ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩
 have hzbar_nc:zbar∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hsub_m:(⟨zk C K-algebraMap C K c,D_j.1.sub_mem
    ((dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega))
    (D_j.1.algebraMap_mem c)⟩:D_j.1)∈maximalIdeal D_j.1:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change zbar-algebraMap C L c=0;rw[hc,sub_self]
  have hpos:0<S.ordVal D_j (zk C K-algebraMap C K c):=
   (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_,hsub_m⟩
  have:=hDj_zhoriz c;omega
 have hAD_pos:0< inter S (poleDivX S) (Finsupp.single D_j 1):=by
  have hAD_nn:0≤ inter S (poleDivX S) (Finsupp.single D_j 1):=by
   rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
  by_contra hle
  have hAD0:inter S (poleDivX S) (Finsupp.single D_j 1)=0:=by omega
  have hBD_le_d:inter S (poleDivZ S) (Finsupp.single D_j 1)≤(Module.finrank (K0Field C) K:ℤ):=by
   have hAB:inter S (poleDivX S) (poleDivZ S)=(Module.finrank (K0Field C) K:ℤ):=
    TameJung7000.inter_poleDivX_poleDivZ S hnoX
   have hpoleZ_eff:∀E:S.toProjModel.PrimeDiv →₀ ℤ,0≤E→0≤ inter S (poleDivZ S) E:=fun E hE=>by
    conv_rhs=>rw[←Finsupp.sum_single E]
    rw[Finsupp.sum,map_sum]
    refine Finset.sum_nonneg fun W _=> ?_
    rw[show Finsupp.single W (E W)=E W•Finsupp.single W 1 from by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hE W)
     (by rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W)
   rcases (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j).mpr
     (by rw[poleDiv_X0_eq S];exact hAD0) with hneg | ⟨x₀,hpos⟩
   · have hDj_le:Finsupp.single D_j 1≤poleDivX S:=fun W=>by
      by_cases hW:W=D_j
      · subst hW;rw[Finsupp.single_eq_same,poleDivX_apply];change 1≤ max 0 (-S.ordVal W (Xk C K));omega
      · rw[Finsupp.single_eq_of_ne hW];exact div_nonneg_apply (poleDivX_nonneg S) W
     have hrem_nn:0≤poleDivX S-Finsupp.single D_j 1:=fun W=>by
      rw[Finsupp.zero_apply,Finsupp.sub_apply];have:=hDj_le W;omega
     have hrem_B:=hpoleZ_eff _ hrem_nn
     rw[map_sub,inter_comm S (poleDivZ S) (poleDivX S),hAB] at hrem_B;linarith
   · let F:=zeroDiv S (Xk C K-algebraMap C K x₀)
     have hFeq:F=poleDivX S+S.principalDiv (Xk C K-algebraMap C K x₀):=by
      have h1:=principalDiv_eq_zeroDiv_sub_poleDiv S (Xk_sub_const_ne_zero x₀)
      have h2:poleDiv S (Xk C K-algebraMap C K x₀)=poleDivX S:=by
       rw[poleDiv_sub_const S x₀ (Xk_sub_const_ne_zero x₀),poleDiv_X0_eq S]
      dsimp only[F];rw[←h2,h1];abel
     have hFB:inter S (poleDivZ S) F=(Module.finrank (K0Field C) K:ℤ):=by
      rw[hFeq,map_add,inter_comm S (poleDivZ S) (poleDivX S),hAB,inter_principalDiv_right,add_zero]
     have hDj_le:Finsupp.single D_j 1≤F:=fun W=>by
      by_cases hW:W=D_j
      · subst hW;rw[Finsupp.single_eq_same,zeroDiv_apply];omega
      · rw[Finsupp.single_eq_of_ne hW];exact div_nonneg_apply (zeroDiv_nonneg S _) W
     have hrem_nn:0≤F-Finsupp.single D_j 1:=fun W=>by
      rw[Finsupp.zero_apply,Finsupp.sub_apply];have:=hDj_le W;omega
     have hrem_B:=hpoleZ_eff _ hrem_nn
     rw[map_sub,hFB] at hrem_B;linarith
  have hy_nc:y_z∉Set.range (algebraMap C L):=by
   rintro ⟨c,hc⟩;exact hzbar_nc ⟨c^p,by rw[map_pow,hc,hy_z]⟩
  obtain⟨hzbar_nc',hfin_z,hBD_eq⟩:=
   inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz
  rw[poleDiv_z0_eq S] at hBD_eq
  have hp_le:p≤Module.finrank (RatFunc C) (LxOf hzbar_nc'):=by
   let yL:LxOf hzbar_nc':=y_z
   have hli:LinearIndependent (RatFunc C) (fun i:Fin p=>yL^(i:ℕ)):=by
    rw[Fintype.linearIndependent_iff]
    intro c hc
    have hclear:∀i:Fin p, ∃a b:C[X],b≠0 ∧
      c i=algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b:=fun i=>by
     obtain⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=C[X]) (c i)
     exact⟨a,b,nonZeroDivisors.ne_zero hb,h.symm⟩
    choose ca cb hcb hcab using hclear
    let D0:C[X]:= ∏i:Fin p,cb i
    have hD0_ne:D0≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hcb i
    let q:Fin p→ C[X]:=fun i=>ca i * ∏j∈Finset.univ.erase i,cb j
    have hq_eq:∀i:Fin p,algebraMap C[X] (RatFunc C) D0*c i=algebraMap C[X] (RatFunc C) (q i):=fun i=>by
     dsimp only[D0,q]
     rw[←Finset.mul_prod_erase Finset.univ cb (Finset.mem_univ i),hcab i,map_mul,map_mul]
     have hcbR:algebraMap C[X] (RatFunc C) (cb i)≠0:=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
     field_simp [hcbR]
    let P:C[X]:= ∑i:Fin p,(q i).comp (Polynomial.X^p)*Polynomial.X^(i:ℕ)
    have hP_ev:Polynomial.aeval (R:=C) y_z P=0:=by
     dsimp only[P];rw[map_sum]
     let r0:RatFunc C:=algebraMap C[X] (RatFunc C) D0
     have hmul0: ∑i:Fin p,r0•(c i•yL^(i:ℕ))=0:=by
      rw[←Finset.smul_sum,hc,smul_zero]
     have hterm:∀i:Fin p,
       (Polynomial.aeval (R:=C) y_z ((q i).comp (Polynomial.X^p)*Polynomial.X^(i:ℕ)):LxOf hzbar_nc') =
       r0•(c i•yL^(i:ℕ)):=fun i=>by
      rw[smul_smul,hq_eq i]
      change Polynomial.aeval (R:=C) y_z ((q i).comp (Polynomial.X^p)*Polynomial.X^(i:ℕ)) =
       ratFuncHomOfTrans hzbar_nc' (algebraMap C[X] (RatFunc C) (q i))*y_z^(i:ℕ)
      rw[map_mul,Polynomial.aeval_comp,map_pow,map_pow,Polynomial.aeval_X,hy_z,
       ratFuncHomOfTrans_algebraMap_poly]
     change (∑i:Fin p,
      (Polynomial.aeval (R:=C) y_z ((q i).comp (Polynomial.X^p)*Polynomial.X^(i:ℕ)):LxOf hzbar_nc'))=0
     simp_rw [hterm];exact hmul0
    have hP0:P=0:=aeval_injective_of_notMem_range hy_nc (by rwa[map_zero])
    have hcomp_coeff:∀(g:C[X]) (k:ℕ),
      (g.comp (Polynomial.X^p)).coeff k=if p∣k then g.coeff (k/p) else 0:=fun g=>by
     induction g using Polynomial.induction_on' with
     | add g₁ g₂ h₁ h₂=>
      intro k;rw[Polynomial.add_comp,Polynomial.coeff_add,h₁ k,h₂ k,Polynomial.coeff_add]
      split_ifs<;>simp
     | monomial m c=>
      intro k
      rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
       Polynomial.pow_comp,Polynomial.X_comp, ←pow_mul,
       Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial,
       Polynomial.coeff_monomial,Polynomial.coeff_monomial]
      by_cases hdvd:p∣k
      · simp only[hdvd, ↓reduceIte]
        obtain⟨q₀,rfl⟩:=hdvd
        rw[Nat.mul_div_cancel_left q₀ hp.pos]
        by_cases hmq:m=q₀
        · subst hmq;rw[Finsupp.single_eq_same,Finsupp.single_eq_same]
        · rw[Finsupp.single_eq_of_ne (fun h=>hmq (Nat.eq_of_mul_eq_mul_left hp.pos h.symm)),
           Finsupp.single_eq_of_ne (Ne.symm hmq)]
      · simp only[hdvd, ↓reduceIte]
        exact Finsupp.single_eq_of_ne (fun h=>hdvd ⟨m,h⟩)
    intro i
    have hqi0:q i=0:=by
     ext m
     have hcoeff:=congr_arg (fun f:C[X]=>f.coeff (p*m+(i:ℕ))) hP0
     rw[Polynomial.coeff_zero] at hcoeff
     dsimp only[P] at hcoeff
     rw[←Polynomial.lcoeff_apply,map_sum] at hcoeff
     simp_rw [Polynomial.lcoeff_apply] at hcoeff
     rw[Finset.sum_eq_single i] at hcoeff
     · rw[Polynomial.coeff_mul_X_pow,hcomp_coeff,
        Nat.mul_div_cancel_left m hp.pos] at hcoeff
       simpa[dvd_mul_right p m] using hcoeff
     · intro j _ hji
       rw[Polynomial.coeff_mul_X_pow']
       split_ifs with hle'
       · rw[hcomp_coeff]
         have hndvd:¬ p∣(p*m+(i:ℕ)-(j:ℕ)):=by
          intro ⟨k,hk⟩
          have hi_lt:(i:ℕ)<p:=i.2
          have hj_lt:(j:ℕ)<p:=j.2
          have hne_val:(i:ℕ)≠(j:ℕ):=fun h=>hji (Fin.ext h.symm)
          have h1:p*m+(i:ℕ)=p*k+(j:ℕ):=by omega
          have h2:=congr_arg (· % p) h1
          simp[Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hi_lt,Nat.mod_eq_of_lt hj_lt] at h2
          exact hne_val h2
         simp only[hndvd, ↓reduceIte]
       · rfl
     · intro hnot;exact absurd (Finset.mem_univ i) hnot
    have hD0c:algebraMap C[X] (RatFunc C) D0*c i=0:=by rw[hq_eq i,hqi0,map_zero]
    have hD0R:algebraMap C[X] (RatFunc C) D0≠0:=
     (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne
    exact(mul_eq_zero.mp hD0c).resolve_left hD0R
   simpa using hli.fintype_card_le_finrank
  omega
 have hnv:¬ (S.ordVal D_j (Xk C K)<0∨ ∃c₀:C,0<S.ordVal D_j (Xk C K-algebraMap C K c₀)):=by
  rw[vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.Xk_notMem_range hnoX D_j,poleDiv_X0_eq S];omega
 push Not at hnv
 have h0:S.ordVal D_j (Xk C K)=0:=by have:=hnv.2 0;rw[map_zero,sub_zero] at this;omega
 refine⟨h0,fun c=> ?_⟩
 have hin:Xk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at h0;omega)
 have hge:0≤S.ordVal D_j (Xk C K-algebraMap C K c):=
  (dvrOrd_nonneg_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr (D_j.1.sub_mem hin (D_j.1.algebraMap_mem c))
 have:=hnv.2 c;omega
private lemma clear_denominators_ratFuncPoly{C:Type*} [Field C](P:Polynomial (RatFunc C)):
  ∃(d:C[X]) (F:C[X][X]),d≠0 ∧
   F.map (algebraMap C[X] (RatFunc C))=Polynomial.C (algebraMap C[X] (RatFunc C) d)*P:=by
 have hclear:∀i:ℕ, ∃a b:C[X],b≠0 ∧
   P.coeff i=algebraMap C[X] (RatFunc C) a/algebraMap C[X] (RatFunc C) b:=fun i=>by
  obtain⟨a,b,hb,h⟩:=IsFractionRing.div_surjective (A:=C[X]) (P.coeff i)
  exact⟨a,b,nonZeroDivisors.ne_zero hb,h.symm⟩
 choose ca cb hcb hcab using hclear
 refine⟨∏i∈Finset.range (P.natDegree+1),cb i,
  ∑i∈Finset.range (P.natDegree+1),
   Polynomial.monomial i (ca i * ∏j∈(Finset.range (P.natDegree+1)).erase i,cb j),
  Finset.prod_ne_zero_iff.mpr fun i _=>hcb i, ?_⟩
 ext i
 rw[Polynomial.coeff_map,Polynomial.coeff_C_mul, ←Polynomial.lcoeff_apply,map_sum]
 simp_rw [Polynomial.lcoeff_apply]
 by_cases hi:i∈Finset.range (P.natDegree+1)
 · rw[Finset.sum_eq_single i]
   · rw[Polynomial.coeff_monomial,Finsupp.single_eq_same,hcab i,map_mul,
      ←Finset.mul_prod_erase _ cb hi,map_mul]
     have hcbR:algebraMap C[X] (RatFunc C) (cb i)≠0:=
      (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr (hcb i)
     field_simp [hcbR]
   · intro j _ hji;rw[Polynomial.coeff_monomial,Finsupp.single_eq_of_ne hji.symm]
   · intro hnot;exact absurd hi hnot
 · have hgt:P.natDegree< i:=by simp only[Finset.mem_range] at hi;omega
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt hgt,mul_zero,Finset.sum_eq_zero,map_zero]
   intro j hj
   rw[Polynomial.coeff_monomial,Finsupp.single_eq_of_ne (by simp only[Finset.mem_range] at hj;omega)]
private lemma exists_irred_generator_ker_ev2{C L:Type*} [Field C][IsAlgClosed C][Field L][Algebra C L]
  {Xbar zbar:L}(hXbar_nc:Xbar∉Set.range (algebraMap C L))
  (hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc)):
  ∃f₀:C[X][X],Irreducible f₀∧ev2Hom (C:=C) Xbar zbar f₀=0 ∧
   ∀F:C[X][X],ev2Hom (C:=C) Xbar zbar F=0↔f₀∣F:=by
 have:=hfin_X
 let zL:LxOf hXbar_nc:=zbar
 have hz_int:IsIntegral (RatFunc C) zL:=Algebra.IsIntegral.isIntegral zL
 obtain⟨Pz,hPz_def⟩:∃Pz:Polynomial (RatFunc C),Pz=minpoly (RatFunc C) zL:=⟨_,rfl⟩
 have hPz_irr:Irreducible Pz:=hPz_def ▸ minpoly.irreducible hz_int
 have hPz_ne0:Pz≠0:=hPz_irr.ne_zero
 have hker_toRat:∀F:C[X][X],ev2Hom (C:=C) Xbar zbar F=0↔
   Pz∣F.map (algebraMap C[X] (RatFunc C)):=fun F=>by
  have hev_eq:(Polynomial.aeval (R:=RatFunc C) zL (F.map (algebraMap C[X] (RatFunc C))):L) =
    ev2Hom (C:=C) Xbar zbar F:=by
   induction F using Polynomial.induction_on' with
   | add F₁ F₂ h₁ h₂=>
    rw[Polynomial.map_add,map_add,map_add]
    exact congr_arg₂ (· + ·) h₁ h₂
   | monomial n g=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
     Polynomial.map_C,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,
     Polynomial.aeval_C,Polynomial.aeval_X,ev2Hom_C,ev2Hom_X]
    change ratFuncHomOfTrans hXbar_nc (algebraMap C[X] (RatFunc C) g)*zbar^n=_
    rw[ratFuncHomOfTrans_algebraMap_poly]
  constructor
  · intro hF0;rw[hPz_def];exact minpoly.dvd (RatFunc C) zL (hev_eq.trans hF0)
  · rintro ⟨G,hG⟩
    rw[←hev_eq,hG,hPz_def,map_mul,minpoly.aeval,zero_mul];rfl
 obtain⟨D0,F0,hD0_ne,hF0_rat⟩:=clear_denominators_ratFuncPoly Pz
 have hF0_ne0:F0≠0:=fun h0=>by
  rw[h0,Polynomial.map_zero] at hF0_rat
  have hD0R:Polynomial.C (algebraMap C[X] (RatFunc C) D0)≠0:=
   Polynomial.C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
  exact hPz_ne0 ((mul_eq_zero.mp hF0_rat.symm).resolve_left hD0R)
 obtain⟨f₀,hf₀_def⟩:∃f₀:C[X][X],f₀=F0.primPart:=⟨_,rfl⟩
 have hf₀_prim:f₀.IsPrimitive:=hf₀_def ▸ Polynomial.isPrimitive_primPart F0
 have hF0_eq:Polynomial.C F0.content*f₀=F0:=hf₀_def ▸ F0.eq_C_content_mul_primPart.symm
 have hcont_ne0:F0.content≠0:=Polynomial.content_eq_zero_iff.not.mpr hF0_ne0
 obtain⟨cRat,hcRat_def⟩:∃cRat:Polynomial (RatFunc C),
   cRat=Polynomial.C (algebraMap C[X] (RatFunc C) D0/algebraMap C[X] (RatFunc C) F0.content):=⟨_,rfl⟩
 have hf₀_rat:f₀.map (algebraMap C[X] (RatFunc C))=cRat*Pz:=by
  have h1:=congr_arg (Polynomial.map (algebraMap C[X] (RatFunc C))) hF0_eq
  rw[Polynomial.map_mul,Polynomial.map_C,hF0_rat] at h1
  have hcR:algebraMap C[X] (RatFunc C) F0.content≠0:=
   (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcR)
  rw[h1, ←mul_assoc,hcRat_def, ←map_mul,mul_div_cancel₀ _ hcR]
 have hunit_c:IsUnit cRat:=by
  rw[hcRat_def]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (div_ne_zero
   ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hD0_ne)
   ((map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hcont_ne0)))
 have hass:Associated Pz (f₀.map (algebraMap C[X] (RatFunc C))):=
  ⟨hunit_c.unit,by rw[hf₀_rat];exact mul_comm Pz cRat⟩
 have hf₀_irr_rat:Irreducible (f₀.map (algebraMap C[X] (RatFunc C))):=hass.irreducible_iff.mp hPz_irr
 have hf₀_irr:Irreducible f₀:=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hf₀_prim).mpr hf₀_irr_rat
 have hf₀_q:ev2Hom (C:=C) Xbar zbar f₀=0:=(hker_toRat f₀).mpr (by rw[hf₀_rat];exact dvd_mul_left Pz _)
 refine⟨f₀,hf₀_irr,hf₀_q,fun F=> ?_⟩
 rw[hker_toRat F]
 constructor
 · intro hPz_dvd
   obtain⟨Q,hQ⟩:=hass.dvd_iff_dvd_left.mp hPz_dvd
   obtain⟨dQ,G,hdQ_ne,hG_rat⟩:=clear_denominators_ratFuncPoly Q
   have hmul_eq:Polynomial.C dQ*F=f₀*G:=by
    apply Polynomial.map_injective (algebraMap C[X] (RatFunc C)) (IsFractionRing.injective C[X] (RatFunc C))
    rw[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,hG_rat,hQ];ring
   have hdQ_dvd_Gcont:dQ∣G.content:=by
    have hcont_eq:=congr_arg Polynomial.content hmul_eq
    rw[Polynomial.content_C_mul,Polynomial.content_mul,hf₀_prim.content_eq_one,one_mul] at hcont_eq
    exact normalize_dvd_iff.mp ⟨F.content,hcont_eq.symm⟩
   have hdQ_dvd_G:Polynomial.C dQ∣G:=by
    rw[G.eq_C_content_mul_primPart]
    exact dvd_mul_of_dvd_left (map_dvd Polynomial.C hdQ_dvd_Gcont) _
   obtain⟨G',hG'⟩:=hdQ_dvd_G
   rw[hG',mul_left_comm] at hmul_eq
   exact⟨G',mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hdQ_ne) hmul_eq⟩
 · rintro ⟨G,rfl⟩
   exact⟨cRat*G.map (algebraMap C[X] (RatFunc C)),by rw[Polynomial.map_mul,hf₀_rat];ring⟩
private lemma finite_and_separable_adjoin_pair{C L:Type*} [Field C][IsAlgClosed C][Field L][Algebra C L]
  {u v:L}{M:IntermediateField C L}
  (hM_eq:M=IntermediateField.adjoin C ({u,v}:Set L))
  (hu_nc:u∉Set.range (algebraMap C L))
  (hfin_u:FiniteDimensional (RatFunc C) (LxOf hu_nc))
  (f:C[X][X])
  (hf0:ev2Hom (C:=C) u v f=0)
  (hfder:ev2Hom (C:=C) u v f.derivative≠0):
  let hu_M:u∈M:=by rw[hM_eq];exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
  let w:M:=⟨u,hu_M⟩
  let hw_nc:w∉Set.range (algebraMap C M):=fun ⟨c,hc⟩=>hu_nc ⟨c,congr_arg Subtype.val hc⟩
  FiniteDimensional (RatFunc C) (LxOf hw_nc)∧Algebra.IsSeparable (RatFunc C) (LxOf hw_nc):=by
 have hu_M:u∈M:=by rw[hM_eq];exact IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
 have hv_M:v∈M:=by rw[hM_eq];exact IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
 let w:M:=⟨u,hu_M⟩
 have hw_nc:w∉Set.range (algebraMap C M):=fun ⟨c,hc⟩=>hu_nc ⟨c,congr_arg Subtype.val hc⟩
 have hcomp:M.val.comp (ratFuncHomOfTrans hw_nc)=ratFuncHomOfTrans hu_nc:=by
  ext q
  obtain⟨a,b,_,hq⟩:=IsFractionRing.div_surjective (A:=C[X]) q
  rw[←hq,map_div₀,map_div₀]
  congr 1 <;>
  · change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) _))=_
    rw[ratFuncHomOfTrans_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly]
    exact(Polynomial.aeval_algHom_apply M.val w _).symm
 have:=hfin_u
 have hfinW:FiniteDimensional (RatFunc C) (LxOf hw_nc):=by
  let emb:LxOf hw_nc →ₗ[RatFunc C] LxOf hu_nc:=
   { toFun:=fun x=>M.val x
     map_add':=fun _ _=>rfl
     map_smul':=fun r x=>by
      let xM:M:=x
      have hxM:M.val (ratFuncHomOfTrans hw_nc r*xM) =
        ratFuncHomOfTrans hu_nc r*M.val xM:=by
       have hr:=AlgHom.congr_fun hcomp r
       dsimp only[AlgHom.comp_apply] at hr
       rw[map_mul,hr]
      exact hxM }
  exact Module.Finite.of_injective emb (fun _ _ h=>Subtype.ext h)
 let vL:LxOf hw_nc:=⟨v,hv_M⟩
 let embM:LxOf hw_nc →ₐ[C] L:=M.val
 have hev_F:∀F:C[X][X],
   embM (Polynomial.aeval (R:=RatFunc C) vL (F.map (algebraMap C[X] (RatFunc C)))) =
    ev2Hom (C:=C) u v F:=fun F=>by
  induction F using Polynomial.induction_on' with
  | add a b ha hb=>
   rw[Polynomial.map_add,map_add,map_add,map_add]
   exact congr_arg₂ (· + ·) ha hb
  | monomial n g=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,ev2Hom_C,ev2Hom_X]
   dsimp only[embM]
   change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g))*v^n=_
   have h2:=AlgHom.congr_fun hcomp (algebraMap C[X] (RatFunc C) g)
   change M.val (ratFuncHomOfTrans hw_nc (algebraMap C[X] (RatFunc C) g)) =
    ratFuncHomOfTrans hu_nc (algebraMap C[X] (RatFunc C) g) at h2
   rw[h2,ratFuncHomOfTrans_algebraMap_poly]
 have hv_sep:(minpoly (RatFunc C) vL).Separable:=by
  have h1:Polynomial.aeval (R:=RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C)))=0:=by
   apply Subtype.ext;exact(hev_F f).trans hf0
  have hdvd_f:=minpoly.dvd (RatFunc C) vL h1
  have hder_ne0:Polynomial.aeval (R:=RatFunc C) vL (f.map (algebraMap C[X] (RatFunc C))).derivative≠0:=by
   intro h0;apply hfder
   rw[Polynomial.derivative_map] at h0
   rw[←hev_F f.derivative,h0,map_zero]
  have hirr_m:=minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=RatFunc C) vL)
  have hmd_ne0:(minpoly (RatFunc C) vL).derivative≠0:=by
   intro h0
   obtain⟨Q,hQ⟩:=hdvd_f
   have hder:=congr_arg Polynomial.derivative hQ
   rw[Polynomial.derivative_mul,h0,zero_mul,zero_add] at hder
   have hev:=congr_arg (Polynomial.aeval (R:=RatFunc C) vL) hder
   rw[map_mul,minpoly.aeval,zero_mul] at hev
   exact hder_ne0 hev
  exact(Polynomial.separable_iff_derivative_ne_zero hirr_m).mpr hmd_ne0
 have htop:IntermediateField.adjoin (RatFunc C) ({vL}:Set (LxOf hw_nc))= ⊤ := by
  rw[eq_top_iff];intro x _
  let S_ad:IntermediateField C (LxOf hw_nc):=
   (IntermediateField.adjoin (RatFunc C) ({vL}:Set (LxOf hw_nc))).restrictScalars C
  have hM_le:M≤S_ad.map embM:=
   calc M=IntermediateField.adjoin C ({u,v}:Set L):=hM_eq
    _≤S_ad.map embM:=IntermediateField.adjoin_le_iff.mpr (by
     rintro y (rfl | rfl)
     · let wL:LxOf hw_nc:=w
       refine⟨wL, ?_,rfl⟩
       have hw_eq:wL=algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X:=
        (ratFuncHomOfTrans_X hw_nc).symm
       change wL∈IntermediateField.adjoin (RatFunc C) _
       rw[hw_eq];exact IntermediateField.algebraMap_mem _ _
     · exact⟨vL,IntermediateField.subset_adjoin _ _ rfl,rfl⟩)
  obtain⟨y,hy,hyEq⟩:=hM_le (x:M).2
  have hxy:x=y:=Subtype.ext hyEq.symm
  rwa[hxy]
 have hsep_ad:Algebra.IsSeparable (RatFunc C)
   (IntermediateField.adjoin (RatFunc C) ({vL}:Set (LxOf hw_nc))):=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc C) (LxOf hw_nc)).mpr hv_sep
 let eTop:=IntermediateField.equivOfEq htop |>.trans IntermediateField.topEquiv
 exact⟨hfinW,Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc C)) eTop.toRingEquiv (by ext r;rfl)⟩
private lemma not_both_pth_roots_mem_adjoin{C L:Type*} [Field C][IsAlgClosed C][Field L][Algebra C L]
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {Xbar zbar y_x y_z:L}
  (hy_x:y_x^p=Xbar)(hy_z:y_z^p=zbar)
  (hXbar_nc:Xbar∉Set.range (algebraMap C L))(hzbar_nc:zbar∉Set.range (algebraMap C L))
  (hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
  (hfin_Z:FiniteDimensional (RatFunc C) (LxOf hzbar_nc))
  {f₀:C[X][X]}(hf₀_irr:Irreducible f₀)
  (hf₀_q:ev2Hom (C:=C) Xbar zbar f₀=0)
  (hq_iff:∀F:C[X][X],ev2Hom (C:=C) Xbar zbar F=0↔f₀∣F):
  let M:IntermediateField C L:=IntermediateField.adjoin C ({Xbar,zbar}:Set L)
  y_x∉M∨y_z∉M:=by
 dsimp only
 let M:IntermediateField C L:=IntermediateField.adjoin C ({Xbar,zbar}:Set L)
 by_contra hboth;push Not at hboth
 obtain⟨hyx_M,hyz_M⟩:=hboth
 have hM_pth:∀w:M, ∃r:M,r^p=w:=by
  have:Fact p.Prime:=⟨hp⟩
  let S_p:IntermediateField C L:=
   { carrier:={ w:L | ∃r:M,(r:L)^p=w }
     mul_mem':=by rintro _ _ ⟨r₁,rfl⟩ ⟨r₂,rfl⟩;exact⟨r₁*r₂,by push_cast;rw[mul_pow]⟩
     one_mem':=⟨1,by simp⟩
     add_mem':=by
      rintro _ _ ⟨r₁,rfl⟩ ⟨r₂,rfl⟩
      have:CharP L p:=charP_of_injective_algebraMap (algebraMap C L).injective p
      exact⟨r₁+r₂,by push_cast;rw[add_pow_char]⟩
     zero_mem':=⟨0,by simp[hp.ne_zero]⟩
     inv_mem':=by rintro _ ⟨r,rfl⟩;exact⟨r⁻¹,by push_cast;rw[inv_pow]⟩
     algebraMap_mem':=fun c=>by
      obtain⟨r,hr⟩:=IsAlgClosed.exists_root (Polynomial.X^p-Polynomial.C c) (by
       rw[Polynomial.degree_X_pow_sub_C hp.pos];exact Nat.cast_ne_zero.mpr hp.ne_zero)
      rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
       sub_eq_zero] at hr
      exact⟨algebraMap C M r,by change (algebraMap C L r)^p=_;rw[←map_pow,hr]⟩ }
  have hM_le:M≤S_p:=IntermediateField.adjoin_le_iff.mpr (by
   rintro x (rfl | rfl)
   · exact⟨⟨y_x,hyx_M⟩,hy_x⟩
   · exact⟨⟨y_z,hyz_M⟩,hy_z⟩)
  intro w;obtain⟨r,hr⟩:=hM_le w.2;exact⟨r,Subtype.ext hr⟩
 have hder_ne:f₀.derivative≠0∨polyCoeffDer (polyDerivDer (C:=C) (A:=C)) f₀≠0:=by
  by_contra hboth0;push Not at hboth0
  obtain⟨hdz,hdx⟩:=hboth0
  have hdvd_ij:∀i j:ℕ,(f₀.coeff i).coeff j≠0→p∣i∧p∣j:=fun i j hne=>by
   constructor
   · have hi:=congr_arg (fun g:C[X][X]=>(g.coeff (i-1)).coeff j) hdz
     rw[Polynomial.coeff_zero,Polynomial.coeff_zero] at hi
     by_cases hi0:i=0
     · rw[hi0];exact dvd_zero p
     · rw[Polynomial.coeff_derivative,Nat.sub_add_cancel (by omega:1≤ i),
        show((i-1:ℕ):C[X])+1=(i:C[X]) from by
         rw[←Nat.cast_add_one,Nat.sub_add_cancel (by omega:1≤ i)],
        Polynomial.coeff_mul_natCast] at hi
       exact(CharP.cast_eq_zero_iff C p i).mp ((mul_eq_zero.mp hi).resolve_left hne)
   · have hj:=congr_arg (fun g:C[X][X]=>(g.coeff i).coeff (j-1)) hdx
     rw[Polynomial.coeff_zero,Polynomial.coeff_zero,coeff_polyCoeffDer] at hj
     by_cases hj0:j=0
     · rw[hj0];exact dvd_zero p
     · change ((f₀.coeff i).derivative).coeff (j-1)=0 at hj
       rw[Polynomial.coeff_derivative,Nat.sub_add_cancel (by omega:1≤j),
        show((j-1:ℕ):C)+1=(j:C) from by
         rw[←Nat.cast_add_one,Nat.sub_add_cancel (by omega:1≤j)]] at hj
       exact(CharP.cast_eq_zero_iff C p j).mp ((mul_eq_zero.mp hj).resolve_left hne)
  have hroot:∀c:C, ∃r:C,r^p=c:=fun c=>by
   obtain⟨r,hr⟩:=IsAlgClosed.exists_root (Polynomial.X^p-Polynomial.C c) (by
    rw[Polynomial.degree_X_pow_sub_C hp.pos];exact Nat.cast_ne_zero.mpr hp.ne_zero)
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    sub_eq_zero] at hr
   exact⟨r,hr⟩
  let g:C[X][X]:= ∑i∈f₀.support,Polynomial.monomial (i/p)
   (∑j∈(f₀.coeff i).support,Polynomial.monomial (j/p) (hroot ((f₀.coeff i).coeff j)).choose)
  have hg_pow:g^p=f₀:=by
   have:CharP C[X] p:=charP_of_injective_ringHom Polynomial.C_injective p
   have:CharP C[X][X] p:=charP_of_injective_ringHom Polynomial.C_injective p
   have:Fact p.Prime:=⟨hp⟩
   dsimp only[g]
   rw[←frobenius_def,map_sum];simp_rw [frobenius_def]
   conv_rhs=>rw[Polynomial.as_sum_support f₀]
   refine Finset.sum_congr rfl fun i hi=> ?_
   rw[Polynomial.monomial_pow, ←frobenius_def,map_sum];simp_rw [frobenius_def]
   have hi_dvd:p∣i:=by
    obtain⟨j,hj⟩:∃j,(f₀.coeff i).coeff j≠0:=by
     by_contra h;push Not at h
     exact(Polynomial.mem_support_iff.mp hi) (by ext j;rw[Polynomial.coeff_zero];exact h j)
    exact(hdvd_ij i j hj).1
   rw[Nat.div_mul_cancel hi_dvd]
   congr 1
   conv_rhs=>rw[Polynomial.as_sum_support (f₀.coeff i)]
   refine Finset.sum_congr rfl fun j hj=> ?_
   rw[Polynomial.monomial_pow,(hroot ((f₀.coeff i).coeff j)).choose_spec,
    Nat.div_mul_cancel (hdvd_ij i j (Polynomial.mem_support_iff.mp hj)).2]
  have hnu_g:¬ IsUnit g:=fun hu=>hf₀_irr.not_isUnit (hg_pow ▸ hu.pow p)
  have hfactor:f₀=g*g^(p-1):=by
   rw[←hg_pow, ←pow_succ',show p-1+1=p by have:=hp.pos;omega]
  rcases hf₀_irr.isUnit_or_isUnit hfactor with h1 | h2
  · exact hnu_g h1
  · have hp1:p-1≠0:=by have:=hp.two_le;omega
    exact hnu_g ((isUnit_pow_iff hp1).mp h2)
 have hcontra_sep:∀(w:M) (hw_nc:w∉Set.range (algebraMap C M)),
   FiniteDimensional (RatFunc C) (LxOf hw_nc)→ Algebra.IsSeparable (RatFunc C) (LxOf hw_nc)→False:=by
  intro w hw_nc hfinW hsepW
  let:Algebra (RatFunc C) (LxOf hw_nc):=inferInstance
  let DW:Derivation C (LxOf hw_nc) (LxOf hw_nc):=extDerivation (L:=LxOf hw_nc) (derRatFuncX C)
  obtain⟨r,hr⟩:=hM_pth w
  let wL:LxOf hw_nc:=w
  let rL:LxOf hw_nc:=r
  have h1:DW wL=1:=by
   have hw_eq:wL=algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X:=
    (ratFuncHomOfTrans_X hw_nc).symm
   calc DW wL
     = DW (algebraMap (RatFunc C) (LxOf hw_nc) RatFunc.X):=congr_arg DW hw_eq
    _=1:=by dsimp only[DW];rw[extDerivation_algebraMap,derRatFuncX_X,map_one]
  have h0:DW wL=0:=by
   have hr':rL^p=wL:=hr
   have:CharP (LxOf hw_nc) p:=charP_of_injective_algebraMap (algebraMap C M).injective p
   calc DW wL
     = DW (rL^p):=congr_arg DW hr'.symm
    _=0:=by rw[DW.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  exact one_ne_zero (h1.symm.trans h0)
 rcases hder_ne with hdz | hdx
 · have hf₀_deg:0<f₀.natDegree:=by
    by_contra h0;push Not at h0
    rw[Polynomial.eq_C_of_natDegree_eq_zero (p:=f₀) (by omega),Polynomial.derivative_C] at hdz
    exact hdz rfl
   have hndvd:¬ f₀∣f₀.derivative:=fun hd=>by
    have hle:=Polynomial.natDegree_le_of_dvd hd hdz
    have hlt:=Polynomial.natDegree_derivative_lt (ne_of_gt hf₀_deg)
    omega
   have hev_dz:ev2Hom (C:=C) Xbar zbar f₀.derivative≠0:=fun h0=>hndvd ((hq_iff _).mp h0)
   obtain⟨hfinW,hsepW⟩:=finite_and_separable_adjoin_pair rfl hXbar_nc hfin_X f₀ hf₀_q hev_dz
   exact hcontra_sep _ _ hfinW hsepW
 · let f₁:C[X][X]:=swapPoly2 C f₀
   have hf₁_der_ne0:f₁.derivative≠0:=by
    have hswap_der:∀F:C[X][X],
      (swapPoly2 C F).derivative=swapPoly2 C (polyCoeffDer (polyDerivDer (C:=C) (A:=C)) F):=by
     intro F
     induction F using Polynomial.induction_on' with
     | add a b ha hb=>simp only[map_add,ha,hb]
     | monomial n g=>
      rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,swapPoly2_X]
      have hC_der:(swapPoly2 C (Polynomial.C g)).derivative=swapPoly2 C (Polynomial.C g.derivative):=by
       induction g using Polynomial.induction_on' with
       | add a b ha hb=>
        rw[Polynomial.C_add,map_add,Polynomial.derivative_add,Polynomial.derivative_add,
         Polynomial.C_add,map_add,ha,hb]
       | monomial m c=>
        rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,map_mul,map_pow,
         swapPoly2_C_X,Polynomial.derivative_mul,Polynomial.derivative_pow]
        have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
         (swapPoly2 C).commutes c
        rw[hcc,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_X,mul_one,
         Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
         Polynomial.derivative_pow,Polynomial.derivative_X,mul_one,
         Polynomial.C_mul,Polynomial.C_mul,map_natCast,Polynomial.C_pow,
         map_mul,map_mul,map_natCast,map_natCast,map_natCast,map_pow,hcc,swapPoly2_C_X]
      rw[Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_C,
       mul_zero,mul_zero,add_zero,hC_der]
      have hpd_mon:polyCoeffDer (polyDerivDer (C:=C) (A:=C)) (Polynomial.C g*Polynomial.X^n) =
        Polynomial.C g.derivative*Polynomial.X^n:=by
       rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
       refine AddMonoidAlgebra.ext (Finsupp.ext fun k=> ?_)
       change (polyCoeffDer (polyDerivDer (C:=C) (A:=C)) (Polynomial.monomial n g)).coeff k =
        (Polynomial.monomial n g.derivative).coeff k
       rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
       by_cases hk:n=k
       · subst hk;simp[polyDerivDer]
       · simp[hk,map_zero]
      rw[hpd_mon,map_mul,map_pow,swapPoly2_X]
    rw[hswap_der];intro h0;exact hdx ((swapPoly2 C).injective (h0.trans (map_zero _).symm))
   have hev2_swap:∀F:C[X][X],ev2Hom (C:=C) zbar Xbar F=ev2Hom (C:=C) Xbar zbar (swapPoly2 C F):=fun F=>by
    induction F using Polynomial.induction_on' with
    | add a b ha hb=>simp only[map_add,ha,hb]
    | monomial n g=>
     rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
      ev2Hom_C,ev2Hom_X,swapPoly2_X,ev2Hom_C,Polynomial.aeval_X]
     congr 1
     induction g using Polynomial.induction_on' with
     | add g₁ g₂ h₁ h₂=>rw[Polynomial.C_add,map_add,map_add,map_add,h₁,h₂]
     | monomial m c=>
      rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,
       map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
       swapPoly2_C_X,ev2Hom_X]
      have hcc:swapPoly2 C (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=
       (swapPoly2 C).commutes c
      rw[hcc];congr 1;exact((ev2Hom (C:=C) Xbar zbar).commutes c).symm
   have hker'_iff:∀F:C[X][X],ev2Hom (C:=C) zbar Xbar F=0↔f₁∣F:=fun F=>by
    rw[hev2_swap F,hq_iff (swapPoly2 C F)]
    constructor
    · rintro ⟨G,hG⟩;exact⟨swapPoly2 C G,by
       have:=congr_arg (swapPoly2 C) hG;rw[swapPoly2_swapPoly2,map_mul] at this;exact this⟩
    · rintro ⟨G,hG⟩;exact⟨swapPoly2 C G,by
       have:=congr_arg (swapPoly2 C) hG;rw[map_mul,swapPoly2_swapPoly2] at this;exact this⟩
   have hf₁_deg:0<f₁.natDegree:=by
    by_contra h0;push Not at h0
    rw[Polynomial.eq_C_of_natDegree_eq_zero (p:=f₁) (by omega),Polynomial.derivative_C] at hf₁_der_ne0
    exact hf₁_der_ne0 rfl
   have hndvd:¬ f₁∣f₁.derivative:=fun hd=>by
    have hle:=Polynomial.natDegree_le_of_dvd hd hf₁_der_ne0
    have hlt:=Polynomial.natDegree_derivative_lt (ne_of_gt hf₁_deg)
    omega
   have hev'_dz:ev2Hom (C:=C) zbar Xbar f₁.derivative≠0:=fun h0=>hndvd ((hker'_iff _).mp h0)
   have hM_swap:M=IntermediateField.adjoin C ({zbar,Xbar}:Set L):=by
    dsimp only[M];rw[Set.pair_comm]
   obtain⟨hfinW,hsepW⟩:=
    finite_and_separable_adjoin_pair hM_swap hzbar_nc hfin_Z f₁ ((hker'_iff f₁).mpr dvd_rfl) hev'_dz
   exact hcontra_sep _ _ hfinW hsepW
private lemma finiteDimensional_over_adjoin{C L:Type*} [Field C][IsAlgClosed C][Field L][Algebra C L]
  {u:L}{M:IntermediateField C L}(hu_M:u∈M)
  (hu_nc:u∉Set.range (algebraMap C L))
  (hfin_u:FiniteDimensional (RatFunc C) (LxOf hu_nc)):
  FiniteDimensional M L:=by
 obtain⟨s,hs⟩:=Module.Finite.fg_top (R:=RatFunc C) (M:=LxOf hu_nc)
 let sL:Finset L:=s
 let toL:LxOf hu_nc→ L:=id
 refine Module.Finite.of_fg_top ⟨sL,eq_top_iff.mpr fun w _=> ?_⟩
 let wL:LxOf hu_nc:=w
 have hw:wL∈Submodule.span (RatFunc C) (s:Set (LxOf hu_nc)):=hs ▸ trivial
 refine Submodule.span_induction (p:=fun z _=>toL z∈Submodule.span M (sL:Set L))
  (fun x hx=>Submodule.subset_span hx) (Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>Submodule.add_mem _ ha hb) (fun r x _ hx=> ?_) hw
 have hr_M:ratFuncHomOfTrans hu_nc r∈M:=by
  obtain⟨a,b,_,hr_eq⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  rw[←hr_eq,map_div₀,ratFuncHomOfTrans_algebraMap_poly,ratFuncHomOfTrans_algebraMap_poly]
  exact M.div_mem (aeval_mem_adjoin_pair hu_M a) (aeval_mem_adjoin_pair hu_M b)
 exact Submodule.smul_mem _ ⟨ratFuncHomOfTrans hu_nc r,hr_M⟩ hx
private lemma p_le_finrank_of_pth_root_notMem{C L:Type*} [Field C][Field L][Algebra C L]
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {M:IntermediateField C L} [FiniteDimensional M L]
  {y:L}(hy_notM:y∉M)(hyp_M:y^p∈M):
  p≤Module.finrank M L:=by
 have hInt:IsIntegral M y:=⟨Polynomial.X^p-Polynomial.C ⟨y^p,hyp_M⟩,
  Polynomial.monic_X_pow_sub_C _ hp.ne_zero,by simp⟩
 have hdvd:minpoly M y∣Polynomial.X^p-Polynomial.C ⟨y^p,hyp_M⟩:=minpoly.dvd M y (by simp)
 have hnatdeg:(minpoly M y).natDegree=p:=by
  have hle_p:(minpoly M y).natDegree≤p:=by
   have h:=Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero hp.pos _)
   rwa[Polynomial.natDegree_X_pow_sub_C] at h
  have hpos_deg:0<(minpoly M y).natDegree:=minpoly.natDegree_pos hInt
  by_contra hne_p
  have hlt_p:(minpoly M y).natDegree<p:=by omega
  have hmap_dvd:(minpoly M y).map (algebraMap M L)∣(Polynomial.X-Polynomial.C y)^p:=by
   have h1:=Polynomial.map_dvd (algebraMap M L) hdvd
   have:CharP L p:=charP_of_injective_algebraMap (algebraMap C L).injective p
   have:CharP L[X] p:=charP_of_injective_ringHom Polynomial.C_injective p
   have:Fact p.Prime:=⟨hp⟩
   rw[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] at h1
   have hpow:(Polynomial.X-Polynomial.C y:L[X])^p=Polynomial.X^p-Polynomial.C (y^p):=by
    rw[sub_pow_char,Polynomial.C_pow]
   change Polynomial.map (algebraMap (↥M) L) (minpoly (↥M) y)∣Polynomial.X^p-Polynomial.C (y^p) at h1
   rwa[←hpow] at h1
  obtain⟨k,_,hass⟩:=(dvd_prime_pow (Polynomial.irreducible_X_sub_C y).prime p).mp hmap_dvd
  have hmon1:((minpoly M y).map (algebraMap M L)).Monic:=(minpoly.monic hInt).map _
  have hmon2:((Polynomial.X-Polynomial.C y:L[X])^k).Monic:=(Polynomial.monic_X_sub_C y).pow k
  have hmap_eq:(minpoly M y).map (algebraMap M L)=(Polynomial.X-Polynomial.C y)^k:=
   Polynomial.eq_of_monic_of_associated hmon1 hmon2 hass
  have hk_eq:k=(minpoly M y).natDegree:=by
   have h1:=congr_arg Polynomial.natDegree hmap_eq
   rw[Polynomial.natDegree_map_eq_of_injective (algebraMap M L).injective,
    Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at h1
   exact h1.symm
  have hk_pos:1≤k:=by omega
  have hk_lt:k<p:=by omega
  have hcoeff_eq:=congr_arg (fun f:L[X]=>f.coeff (k-1)) hmap_eq
  rw[Polynomial.coeff_map] at hcoeff_eq
  have hbinom:((Polynomial.X-Polynomial.C y:L[X])^k).coeff (k-1)= - ((k:L)*y):=by
   rw[sub_eq_add_neg,add_pow, ←Polynomial.lcoeff_apply,map_sum]
   simp_rw [Polynomial.lcoeff_apply]
   rw[Finset.sum_eq_single (k-1)]
   · rw[Nat.sub_sub_self hk_pos,pow_one, ←Polynomial.C_neg,
      show Polynomial.X^(k-1)*Polynomial.C (-y)*(k.choose (k-1):L[X]) =
       Polynomial.C (-y*(k.choose (k-1):L))*Polynomial.X^(k-1) from by
        rw[Polynomial.C_mul,Polynomial.C_neg,map_natCast];ring,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,
      Nat.choose_symm_of_eq_add (Nat.sub_add_cancel hk_pos).symm,Nat.choose_one_right];ring
   · intro j _ hne
     rw[←Polynomial.C_neg, ←Polynomial.C_pow,
      show Polynomial.X^j*Polynomial.C ((-y)^(k-j))*(k.choose j:L[X]) =
       Polynomial.C (((-y)^(k-j))*(k.choose j:L))*Polynomial.X^j from by
        rw[Polynomial.C_mul,map_natCast];ring,
      Polynomial.coeff_C_mul_X_pow,ite_eq_right hne.symm]
   · intro hnot;exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw[hbinom] at hcoeff_eq
  have hk_ne0:(k:C)≠0:=by
   rw[ne_eq,CharP.cast_eq_zero_iff C p k];exact Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
  have hy_eq:y=algebraMap C L (-(k:C)⁻¹)*algebraMap M L ((minpoly M y).coeff (k-1)):=by
   rw[hcoeff_eq,map_neg,map_inv₀,map_natCast]
   have hkL:(k:L)≠0:=by
    rw[show(k:L)=algebraMap C L (k:C) by simp]
    exact(map_ne_zero_iff _ (algebraMap C L).injective).mpr hk_ne0
   field_simp [hkL]
  exact hy_notM (hy_eq ▸ M.mul_mem (M.algebraMap_mem _) ((minpoly M y).coeff (k-1)).2)
 have hli:LinearIndependent M (fun i:Fin p=>y^(i:ℕ)):=by
  rw[Fintype.linearIndependent_iff];intro c hc
  let hpb:=Algebra.adjoin.powerBasis' hInt
  have hdim:hpb.dim=p:=by dsimp only[hpb];rw[Algebra.adjoin.powerBasis'_dim,hnatdeg]
  have hli':=hpb.basis.linearIndependent
  have hc': ∑j:Fin hpb.dim,c (Fin.cast hdim j)•hpb.basis j=0:=by
   apply Subtype.ext
   change (Subalgebra.val _) (∑j:Fin hpb.dim,c (Fin.cast hdim j)•hpb.basis j)=0
   rw[map_sum]
   have hterm:∀j:Fin hpb.dim,
     (Subalgebra.val _) (c (Fin.cast hdim j)•hpb.basis j) =
      c (Fin.cast hdim j)•y^(j:ℕ):=fun j=>by
    change ((c (Fin.cast hdim j)•hpb.basis j:Algebra.adjoin M ({y}:Set L)):L)=_
    rw[Subalgebra.coe_smul,hpb.basis_eq_pow,Subalgebra.coe_pow]
    dsimp only[hpb];rw[Algebra.adjoin.powerBasis'_gen]
   simp_rw [hterm]
   convert hc using 1
   refine Fintype.sum_equiv (Fin.castOrderIso hdim).toEquiv _ _ fun j=> ?_
   simp
  have h0:=Fintype.linearIndependent_iff.mp hli' _ hc'
  intro i;simpa using h0 (Fin.cast hdim.symm i)
 simpa using hli.fintype_card_le_finrank
omit [IsAlgClosed C] [Algebra.IsSeparable (K0Field C) K] in
private lemma finrank_adjoin_le_finrank_K0{S:SmoothProjSurface C K}
  {D_j:S.toProjModel.PrimeDiv}
  (hX_in:Xk C K∈D_j.1)(hz_in:zk C K∈D_j.1)
  {f₀:C[X][X]}(hf₀_irr:Irreducible f₀)
  (hf₀_q:ev2Hom (C:=C) (IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩)
   (IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩) f₀=0)
  (hq_iff:∀F:C[X][X],ev2Hom (C:=C) (IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩)
   (IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩) F=0↔f₀∣F)
  (hfin_ML:FiniteDimensional
   (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩,
    IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩}:Set (IsLocalRing.ResidueField D_j.1)))
   (IsLocalRing.ResidueField D_j.1)):
  Module.finrank
   (IntermediateField.adjoin C ({IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩,
    IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩}:Set (IsLocalRing.ResidueField D_j.1)))
   (IsLocalRing.ResidueField D_j.1)≤Module.finrank (K0Field C) K:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let Xbar:L:=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩
 let zbar:L:=IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩
 let M:IntermediateField C L:=IntermediateField.adjoin C ({Xbar,zbar}:Set L)
 have hX_M:Xbar∈M:=IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
 have hz_M:zbar∈M:=IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
 let A0:=(P1xP1Model C).affineChart (0:Fin 4)
 have:IsFractionRing A0 (K0Field C):=(P1xP1Model C).affineChart_isFractionRing (0:Fin 4)
 let e0:=P1xP1_chartEquiv C (0:Fin 4)
 have hF_in:∀G:C[X][X],algebraMap (K0Field C) K (e0 G).1∈D_j.1:=fun G=>by
  induction G using Polynomial.induction_on' with
  | add G₁ G₂ h₁ h₂=>rw[map_add,Subalgebra.coe_add,map_add];exact D_j.1.add_mem h₁ h₂
  | monomial n g=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
   dsimp only[e0];rw[P1xP1_chartEquiv_zero_X,map_mul,map_pow]
   have hg_in:algebraMap (K0Field C) K (e0 (Polynomial.C g)).1∈D_j.1:=by
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ h₁ h₂=>rw[Polynomial.C_add,map_add,Subalgebra.coe_add,map_add];exact D_j.1.add_mem h₁ h₂
    | monomial m c=>
     rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,map_mul,map_pow,
      Subalgebra.coe_mul,Subalgebra.coe_pow]
     dsimp only[e0];rw[P1xP1_chartEquiv_zero_C_X,map_mul,map_pow]
     have hcc:algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1=algebraMap C K c:=by
      change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1=_
      rw[(P1xP1_chartEquiv C 0).commutes]
      change algebraMap (K0Field C) K (algebraMap C (K0Field C) c)=algebraMap C K c
      rw[←IsScalarTower.algebraMap_apply C (K0Field C) K]
     rw[hcc];exact D_j.1.mul_mem (D_j.1.algebraMap_mem c) (pow_mem hX_in m)
   exact D_j.1.mul_mem hg_in (pow_mem hz_in n)
 have he0_res_C:∀g:C[X],
   IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1,hF_in (Polynomial.C g)⟩ =
    Polynomial.aeval (R:=C) Xbar g:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂=>
   have hadd:(⟨algebraMap (K0Field C) K (e0 (Polynomial.C (g₁+g₂))).1,hF_in _⟩:D_j.1) =
     ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₁)).1,hF_in _⟩ +
     ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g₂)).1,hF_in _⟩:=by
    apply Subtype.ext;dsimp only
    rw[Polynomial.C_add,map_add,Subalgebra.coe_add,map_add];rfl
   rw[hadd,map_add,map_add,h₁,h₂]
  | monomial m c=>
   have hm2:(⟨algebraMap (K0Field C) K (e0 (Polynomial.C (Polynomial.monomial m c))).1,hF_in _⟩:D_j.1) =
     algebraMap C D_j.1 c*⟨Xk C K,hX_in⟩^m:=by
    apply Subtype.ext;dsimp only
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul,Polynomial.C_pow,map_mul,map_pow,
     Subalgebra.coe_mul,Subalgebra.coe_pow]
    dsimp only[e0];rw[P1xP1_chartEquiv_zero_C_X,map_mul,map_pow]
    have hcc:algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (Polynomial.C (Polynomial.C c))).1=algebraMap C K c:=by
     change algebraMap (K0Field C) K ((P1xP1_chartEquiv C 0) (algebraMap C _ c)).1=_
     rw[(P1xP1_chartEquiv C 0).commutes]
     change algebraMap (K0Field C) K (algebraMap C (K0Field C) c)=algebraMap C K c
     rw[←IsScalarTower.algebraMap_apply C (K0Field C) K]
    rw[hcc];rfl
   rw[hm2,map_mul,map_pow,Polynomial.aeval_monomial];rfl
 have he0_res:∀F:C[X][X],
   IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (e0 F).1,hF_in F⟩ =
    ev2Hom (C:=C) Xbar zbar F:=fun F=>by
  induction F using Polynomial.induction_on' with
  | add G₁ G₂ h₁ h₂=>
   have hadd:(⟨algebraMap (K0Field C) K (e0 (G₁+G₂)).1,hF_in (G₁+G₂)⟩:D_j.1) =
     ⟨algebraMap (K0Field C) K (e0 G₁).1,hF_in G₁⟩ +
     ⟨algebraMap (K0Field C) K (e0 G₂).1,hF_in G₂⟩:=by
    apply Subtype.ext;dsimp only;rw[map_add,Subalgebra.coe_add,map_add];rfl
   rw[hadd,map_add,map_add,h₁,h₂]
  | monomial n g=>
   have hmul:(⟨algebraMap (K0Field C) K (e0 (Polynomial.monomial n g)).1,hF_in _⟩:D_j.1) =
     ⟨algebraMap (K0Field C) K (e0 (Polynomial.C g)).1,hF_in _⟩*⟨zk C K,hz_in⟩^n:=by
    apply Subtype.ext;dsimp only
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    dsimp only[e0];rw[P1xP1_chartEquiv_zero_X,map_mul,map_pow];rfl
   rw[hmul,map_mul,map_pow, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,ev2Hom_C,ev2Hom_X,
    he0_res_C g]
 have hex_fac:∀H:C[X][X],H≠0→ ∃(m:ℕ) (H₁:C[X][X]),H=f₀^m*H₁∧ ¬ f₀∣H₁:=fun H hH0=>by
  set m:=(UniqueFactorizationMonoid.normalizedFactors H).count (normalize f₀)
  have hf₀_p:Prime f₀:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf₀_irr
  have hdvd_m:f₀^m∣H:=by
   rw[UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hf₀_p.ne_zero) hH0,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
    Multiset.nsmul_singleton,Multiset.le_iff_count]
   intro x
   by_cases hx:x=normalize f₀
   · subst hx;simp[m]
   · rw[Multiset.count_replicate,ite_eq_right (Ne.symm hx)];exact Nat.zero_le _
  obtain⟨H₁,hH₁⟩:=hdvd_m
  refine⟨m,H₁,hH₁,fun hd=> ?_⟩
  obtain⟨H₂,rfl⟩:=hd
  have hdvd_succ:f₀^(m+1)∣H:=⟨H₂,by rw[hH₁,pow_succ];ring⟩
  have hle:=(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
   (pow_ne_zero (m+1) hf₀_p.ne_zero) hH0).mp hdvd_succ
  have hc:=Multiset.count_le_of_le (normalize f₀) hle
  rw[UniqueFactorizationMonoid.normalizedFactors_pow,
   UniqueFactorizationMonoid.normalizedFactors_irreducible hf₀_irr,
   Multiset.nsmul_singleton,Multiset.count_replicate_self] at hc
  omega
 have hK0_res_M:∀(r:K0Field C) (hr:algebraMap (K0Field C) K r∈D_j.1),
   IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r,hr⟩∈M:=by
  intro r hr
  obtain⟨⟨aA,sA⟩,hrs⟩:=IsLocalization.surj (nonZeroDivisors A0) r
  obtain⟨F,rfl⟩:=e0.surjective aA
  obtain⟨G,hGs⟩:=e0.surjective sA.1
  have hG0:G≠0:=fun h0=>nonZeroDivisors.ne_zero sA.2 (by rw[←hGs,h0,map_zero])
  by_cases hF0:F=0
  · have hr0:r=0:=by
     have hs0:(sA:A0).1≠0:=fun h0=>nonZeroDivisors.ne_zero sA.2 (Subtype.ext h0)
     have h1:r*(sA:A0).1=0:=by
      change r*(sA:A0).1=(e0 F).1 at hrs
      rw[hrs,hF0,map_zero];rfl
     exact(mul_eq_zero.mp h1).resolve_right hs0
    have hzero:(⟨algebraMap (K0Field C) K r,hr⟩:D_j.1)=0:=by
     apply Subtype.ext;dsimp only;rw[hr0,map_zero];rfl
    rw[hzero,map_zero];exact M.zero_mem
  · obtain⟨mF,F₁,hF_eq,hF₁_ndvd⟩:=hex_fac F hF0
    obtain⟨mG,G₁,hG_eq,hG₁_ndvd⟩:=hex_fac G hG0
    have hF₁_ev:ev2Hom (C:=C) Xbar zbar F₁≠0:=fun h0=>hF₁_ndvd ((hq_iff F₁).mp h0)
    have hG₁_ev:ev2Hom (C:=C) Xbar zbar G₁≠0:=fun h0=>hG₁_ndvd ((hq_iff G₁).mp h0)
    have hord0_of_ev:∀H:C[X][X],ev2Hom (C:=C) Xbar zbar H≠0 →
      algebraMap (K0Field C) K (e0 H).1≠0∧S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1)=0:=fun H hH=>by
     have hne:algebraMap (K0Field C) K (e0 H).1≠0:=fun h0=>hH (by
      rw[←he0_res H,show(⟨algebraMap (K0Field C) K (e0 H).1,hF_in H⟩:D_j.1)=0 from Subtype.ext h0,map_zero])
     refine⟨hne, ?_⟩
     have hnn:0≤S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1):=
      (dvrOrd_nonneg_iff D_j.1 hne).mpr (hF_in H)
     by_contra hne0
     have hpos:0<S.ordVal D_j (algebraMap (K0Field C) K (e0 H).1):=by omega
     have hm:=((dvrOrd_pos_iff D_j.1 hne).mp hpos).2
     exact hH ((he0_res H).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
    obtain⟨hF₁K_ne0,hF₁_ord0⟩:=hord0_of_ev F₁ hF₁_ev
    obtain⟨hG₁K_ne0,hG₁_ord0⟩:=hord0_of_ev G₁ hG₁_ev
    have hf₀K_ne0:algebraMap (K0Field C) K (e0 f₀).1≠0:=
     (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0=>
      hf₀_irr.ne_zero (e0.injective (Subtype.ext h0)))
    have hf₀_ord_pos:0<S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1):=
     (dvrOrd_pos_iff D_j.1 hf₀K_ne0).mpr ⟨hF_in f₀,
      Ideal.Quotient.eq_zero_iff_mem.mp ((he0_res f₀).trans hf₀_q)⟩
    have hGK_ne0:algebraMap (K0Field C) K (e0 G).1≠0:=
     (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0=>
      hG0 (e0.injective (Subtype.ext h0)))
    have hFK_ne0:algebraMap (K0Field C) K (e0 F).1≠0:=
     (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (fun h0=>
      hF0 (e0.injective (Subtype.ext h0)))
    have hr_eq:algebraMap (K0Field C) K r =
      algebraMap (K0Field C) K (e0 F).1/algebraMap (K0Field C) K (e0 G).1:=by
     have h1:=congr_arg (algebraMap (K0Field C) K) hrs
     rw[map_mul, ←hGs] at h1
     exact eq_div_of_mul_eq hGK_ne0 h1
    have hr_ord_nn:0≤S.ordVal D_j (algebraMap (K0Field C) K r):=
     (dvrOrd_nonneg_iff D_j.1 (by rw[hr_eq];exact div_ne_zero hFK_ne0 hGK_ne0)).mpr hr
    have hord_F:S.ordVal D_j (algebraMap (K0Field C) K (e0 F).1) =
      (mF:ℤ)*S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1):=by
     rw[hF_eq,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,map_mul,map_pow,
      ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hF₁K_ne0,ordVal_pow S D_j hf₀K_ne0,hF₁_ord0,add_zero]
    have hord_G:S.ordVal D_j (algebraMap (K0Field C) K (e0 G).1) =
      (mG:ℤ)*S.ordVal D_j (algebraMap (K0Field C) K (e0 f₀).1):=by
     rw[hG_eq,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,map_mul,map_pow,
      ordVal_mul S D_j (pow_ne_zero _ hf₀K_ne0) hG₁K_ne0,ordVal_pow S D_j hf₀K_ne0,hG₁_ord0,add_zero]
    rw[hr_eq,ordVal_div S D_j hFK_ne0 hGK_ne0,hord_F,hord_G] at hr_ord_nn
    have hm_le:mG≤ mF:=by nlinarith
    have hmul_D:(⟨algebraMap (K0Field C) K r,hr⟩:D_j.1)*⟨algebraMap (K0Field C) K (e0 G₁).1,hF_in _⟩ =
      ⟨algebraMap (K0Field C) K (e0 f₀).1,hF_in _⟩^(mF-mG) *
       ⟨algebraMap (K0Field C) K (e0 F₁).1,hF_in _⟩:=by
     apply Subtype.ext;push_cast
     rw[hr_eq,hF_eq,hG_eq,map_mul,map_pow,map_mul,map_pow,
      Subalgebra.coe_mul,Subalgebra.coe_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,
      map_mul,map_pow,map_mul,map_pow]
     have hpow_sp:(algebraMap (K0Field C) K (e0 f₀).1)^mF =
       (algebraMap (K0Field C) K (e0 f₀).1)^(mF-mG)*(algebraMap (K0Field C) K (e0 f₀).1)^mG:=by
      rw[←pow_add,Nat.sub_add_cancel hm_le]
     rw[hpow_sp];field_simp [pow_ne_zero mG hf₀K_ne0,hG₁K_ne0]
    have hres_mul:=congr_arg (IsLocalRing.residue D_j.1) hmul_D
    rw[map_mul,map_mul,map_pow,he0_res G₁,he0_res f₀,he0_res F₁] at hres_mul
    have hres_eq:IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K r,hr⟩ =
      (ev2Hom (C:=C) Xbar zbar f₀)^(mF-mG)*ev2Hom (C:=C) Xbar zbar F₁ /
       ev2Hom (C:=C) Xbar zbar G₁:=eq_div_of_mul_eq hG₁_ev hres_mul
    rw[hres_eq]
    exact M.div_mem (M.mul_mem (pow_mem (ev2Hom_mem_adjoin hX_M hz_M f₀) _)
     (ev2Hom_mem_adjoin hX_M hz_M F₁)) (ev2Hom_mem_adjoin hX_M hz_M G₁)
 let bM:=Module.finBasis M L
 choose e he using fun i=>IsLocalRing.residue_surjective (bM i)
 have hli_K0:LinearIndependent (K0Field C) (fun i=>(e i).1):=by
  rw[Fintype.linearIndependent_iff]
  intro a ha
  by_contra hne_all
  push Not at hne_all
  let S_nz:Finset (Fin (Module.finrank M L)):=Finset.univ.filter fun i=>a i≠0
  have hSnz_ne:S_nz.Nonempty:=by
   obtain⟨i,hi⟩:=hne_all;exact⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain⟨i₀,hi₀_mem,hi₀_min⟩:=
   Finset.exists_min_image S_nz (fun i=>S.ordVal D_j (algebraMap (K0Field C) K (a i))) hSnz_ne
  have ha0:a i₀≠0:=(Finset.mem_filter.mp hi₀_mem).2
  have ha0K:algebraMap (K0Field C) K (a i₀)≠0:=
   (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr ha0
  have hb_in:∀i,algebraMap (K0Field C) K (a i/a i₀)∈D_j.1:=fun i=>by
   by_cases hai:a i=0
   · rw[hai,zero_div,map_zero];exact D_j.1.zero_mem
   · have hne_div:algebraMap (K0Field C) K (a i/a i₀)≠0:=
      (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (div_ne_zero hai ha0)
     rw[←dvrOrd_nonneg_iff D_j.1 hne_div]
     change 0≤S.ordVal D_j (algebraMap (K0Field C) K (a i/a i₀))
     rw[map_div₀,ordVal_div S D_j ((map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr hai) ha0K]
     have hle:=hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hai⟩)
     omega
  have hsum_div: ∑i:Fin (Module.finrank M L),
    (⟨algebraMap (K0Field C) K (a i/a i₀),hb_in i⟩:D_j.1)*e i=0:=by
   apply Subtype.ext;push_cast
   have h1: ∑i,algebraMap (K0Field C) K (a i/a i₀)*(e i).1 =
     (algebraMap (K0Field C) K (a i₀))⁻¹ * ∑i,a i•(e i).1:=by
    rw[Finset.mul_sum];refine Finset.sum_congr rfl fun i _=> ?_
    rw[Algebra.smul_def,map_div₀];field_simp [ha0K]
   rw[h1,ha,mul_zero]
  have hsum_res:=congr_arg (IsLocalRing.residue D_j.1) hsum_div
  rw[map_sum,map_zero] at hsum_res
  let cM:Fin (Module.finrank M L)→M:=fun i=>
   ⟨IsLocalRing.residue D_j.1 ⟨algebraMap (K0Field C) K (a i/a i₀),hb_in i⟩,hK0_res_M _ (hb_in i)⟩
  have hcM_eq: ∑i,cM i•bM i=0:=by
   rw[←hsum_res];refine Finset.sum_congr rfl fun i _=> ?_
   rw[map_mul,he i];rfl
  have hcM0:=Fintype.linearIndependent_iff.mp bM.linearIndependent cM hcM_eq i₀
  have hcM_one:(cM i₀:L)=1:=by
   dsimp only[cM]
   have h1:(⟨algebraMap (K0Field C) K (a i₀/a i₀),hb_in i₀⟩:D_j.1)=1:=by
    apply Subtype.ext;dsimp only;rw[div_self ha0,map_one];rfl
   rw[h1,map_one]
  exact one_ne_zero (hcM_one.symm.trans (congr_arg Subtype.val hcM0))
 simpa using hli_K0.fintype_card_le_finrank
theorem inseparable_implies_X_separable{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  {D_j:S.toProjModel.PrimeDiv}
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  (hDz0:extDerivation (L:=IsLocalRing.ResidueField D_j.1) (derRatFuncX C)
   (IsLocalRing.residue D_j.1 ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩)=0):
  let L:=IsLocalRing.ResidueField D_j.1
  let zbar:L:=IsLocalRing.residue D_j.1 ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩
  (∃(p:ℕ)(_:p.Prime)(_:CharP C p)(y:L),y^p=zbar) ∧
  (S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0) ∧
  (∀hX_in:Xk C K∈D_j.1,
   extDerivation (L:=L) (derRatFuncX C) (IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩)≠0):=by
 dsimp only
 let L:=IsLocalRing.ResidueField D_j.1
 have hz_in:zk C K∈D_j.1:=
  (dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
 let zbar:L:=IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩
 have hzbar_nc:zbar∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hsub_m:(⟨zk C K-algebraMap C K c,D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩:D_j.1) ∈
    maximalIdeal D_j.1:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change zbar-algebraMap C L c=0;rw[hc,sub_self]
  have hpos:0<S.ordVal D_j (zk C K-algebraMap C K c):=
   (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_,hsub_m⟩
  have:=hDj_zhoriz c;omega
 obtain⟨p,hp,hCharP,y_z,hy_z⟩:=exists_pth_root_of_der_eq_zero (C:=C) (L:=L) hzbar_nc hDz0
 have hringChar:ringChar C=p:=ringChar.eq C p
 have hd_lt_p:Module.finrank (K0Field C) K<p:=by
  rcases htame with h0 | hlt
  · rw[hringChar] at h0;exact absurd h0 hp.ne_zero
  · rwa[hringChar] at hlt
 have hX_horiz:=X_horiz_of_pth_root_zbar hnoX hnoZ hDj_z0 hDj_zhoriz hp hd_lt_p y_z hy_z
 refine⟨⟨p,hp,hCharP,y_z,hy_z⟩,hX_horiz, ?_⟩
 intro hX_in hDx0
 let Xbar:L:=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩
 have hXbar_nc:Xbar∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hsub_m:(⟨Xk C K-algebraMap C K c,D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩:D_j.1) ∈
    maximalIdeal D_j.1:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change Xbar-algebraMap C L c=0;rw[hc,sub_self]
  have hpos:0<S.ordVal D_j (Xk C K-algebraMap C K c):=
   (dvrOrd_pos_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr ⟨_,hsub_m⟩
  have:=hX_horiz.2 c;omega
 obtain⟨p',_,hCharP',y_x,hy_x⟩:=exists_pth_root_of_der_eq_zero (C:=C) (L:=L) hXbar_nc hDx0
 have hp_eq:p'=p:=CharP.eq C hCharP' hCharP
 subst p'
 have hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc):=
  (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.Xk_notMem_range hnoX hX_horiz.1 hX_horiz.2).choose_spec.1
 have hfin_Z:FiniteDimensional (RatFunc C) (LxOf hzbar_nc):=
  (inter_poleDiv_single_horiz_eq_finrank S BranchContactCore7000.zk_notMem_range hnoZ hDj_z0 hDj_zhoriz).choose_spec.1
 obtain⟨f₀,hf₀_irr,hf₀_q,hq_iff⟩:=exists_irred_generator_ker_ev2 hXbar_nc hfin_X
 have hnot_both:=not_both_pth_roots_mem_adjoin hp hy_x hy_z hXbar_nc hzbar_nc hfin_X hfin_Z hf₀_irr hf₀_q hq_iff
 let M:IntermediateField C L:=IntermediateField.adjoin C ({Xbar,zbar}:Set L)
 have hX_M:Xbar∈M:=IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)
 have hz_M:zbar∈M:=IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ rfl)
 have hfin_ML:FiniteDimensional M L:=finiteDimensional_over_adjoin hX_M hXbar_nc hfin_X
 have hp_le_LM:p≤Module.finrank M L:=by
  rcases hnot_both with hyx | hyz
  · exact p_le_finrank_of_pth_root_notMem hp hyx (by rw[hy_x];exact hX_M)
  · exact p_le_finrank_of_pth_root_notMem hp hyz (by rw[hy_z];exact hz_M)
 have hLM_le_d:Module.finrank M L≤Module.finrank (K0Field C) K:=
  finrank_adjoin_le_finrank_K0 hX_in hz_in hf₀_irr hf₀_q hq_iff hfin_ML
 omega
end
end InsepFiber7000
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace BranchContact7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open Polynomial
open IsLocalRing
open LocalSurface2D7000
open SurfaceAtlas7000
open SurfaceAtlas7000.ProjModel
open SurfaceInter7000
open SurfaceBlowup7000
open PointBlowup7000
open SurfaceCanonical7000
open CurveFiberDeg7000
open SmoothAdjunction7000
open TameJung7000
open BranchContactCore7000
open BranchContactHoriz7000
open InsepFiber7000
open BranchContactChain7000
section DominanceAndPlaces
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
lemma noBasePt_of_dominates{S' S:SmoothProjSurface C K}
  (hdom:Dominates S'.toProjModel S.toProjModel){f:K}(hno:NoBasePt S f):
  NoBasePt S' f:=fun Q=>by
 rcases hno (mapClosedPt hdom Q) with hf | hfinv
 · exact Or.inl (mapClosedPt_le hdom Q hf)
 · exact Or.inr (mapClosedPt_le hdom Q hfinv)
lemma exists_primeDiv_eq_of_closedPt_le_dvr(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(W_O:Subalgebra C K)
  [IsDiscreteValuationRing W_O][IsFractionRing W_O K]
  (hPW:P.1≤W_O)
  {x_out:P.1}(hx_mP:x_out∈maximalIdeal P.1)
  (hx_not_mW:(⟨x_out.1,hPW x_out.2⟩:W_O)∉maximalIdeal W_O):
  ∃W_S:S.toProjModel.PrimeDiv,W_S.1=W_O:=by
 rcases S.toProjModel.exists_unique_center_of_dvr W_O with ⟨P_W,hdom_PW⟩ | ⟨D,hdom_D⟩
 ·
  exfalso
  have hP_eq:P=P_W:=by
   obtain⟨j₁,m₁,hm₁,hP₁⟩:=P.2
   obtain⟨j₂,m₂,hm₂,hP₂⟩:=P_W.2
   have hA1_le_P:S.toProjModel.affineChart j₁≤P.1:=
    hP₁.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₁) m₁ hm₁.isPrime
   have hA2_le_PW:S.toProjModel.affineChart j₂≤P_W.1:=
    hP₂.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₂) m₂ hm₂.isPrime
   let r:K:=S.toProjModel.coords j₂/S.toProjModel.coords j₁
   let rinv:K:=S.toProjModel.coords j₁/S.toProjModel.coords j₂
   have hr_P:r∈P.1:=hA1_le_P (S.toProjModel.ratio_mem_affineChart j₂ j₁)
   have hrinv_PW:rinv∈P_W.1:=hA2_le_PW (S.toProjModel.ratio_mem_affineChart j₁ j₂)
   have hr_mul:r*rinv=1:=by
    dsimp only[r,rinv]
    field_simp [S.toProjModel.coords_ne_zero j₁,S.toProjModel.coords_ne_zero j₂]
   have hrinv_not_mPW:(⟨rinv,hrinv_PW⟩:P_W.1)∉maximalIdeal P_W.1:=fun hmem=>by
    have h1:(⟨r,hPW hr_P⟩:W_O)*⟨rinv,hdom_PW.1 hrinv_PW⟩=1:=Subtype.ext hr_mul
    have hmu:(⟨rinv,hdom_PW.1 hrinv_PW⟩:W_O)∈maximalIdeal W_O:=hdom_PW.2 ⟨rinv,hrinv_PW⟩ hmem
    exact(IsLocalRing.maximalIdeal.isMaximal W_O).ne_top
     (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal W_O).mul_mem_left _ hmu) isUnit_one)
   have hr_PW:r∈P_W.1:=by
    have hinv_u:IsUnit (⟨rinv,hrinv_PW⟩:P_W.1):=by
     by_contra hnu;exact hrinv_not_mPW ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hinv_u.exists_left_inv
    have hu_eq:u.1=r:=by
     have h1:u.1*rinv=1:=congr_arg Subtype.val hu
     have hrinv0:rinv≠0:=div_ne_zero (S.toProjModel.coords_ne_zero j₁) (S.toProjModel.coords_ne_zero j₂)
     exact mul_right_cancel₀ hrinv0 (h1.trans hr_mul.symm)
    exact hu_eq ▸ u.2
   have hA1_le_PW:S.toProjModel.affineChart j₁≤P_W.1:=by
    show Algebra.adjoin C (Set.range fun i=>S.toProjModel.coords i/S.toProjModel.coords j₁)≤P_W.1
    rw[Algebra.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    dsimp only
    have hEq:S.toProjModel.coords i/S.toProjModel.coords j₁ =
      (S.toProjModel.coords i/S.toProjModel.coords j₂)*r:=by
     dsimp only[r];field_simp [S.toProjModel.coords_ne_zero j₁,S.toProjModel.coords_ne_zero j₂]
    rw[hEq]
    exact P_W.1.mul_mem (hA2_le_PW (S.toProjModel.ratio_mem_affineChart i j₂)) hr_PW
   obtain⟨hm₁',hP₁_loc⟩:=P.eq_locSubalgebra_of_le j₁ hA1_le_P
   obtain⟨hm₂',hP₂_loc⟩:=P_W.eq_locSubalgebra_of_le j₁ hA1_le_PW
   have hm_eq:(maximalIdeal P.1).comap (Subalgebra.inclusion hA1_le_P).toRingHom =
     (maximalIdeal P_W.1).comap (Subalgebra.inclusion hA1_le_PW).toRingHom:=by
    refine(hm₂'.eq_of_le hm₁'.ne_top fun a ha=> ?_).symm
    by_contra ha_not

    have ha_P_unit:IsUnit (⟨a.1,hA1_le_P a.2⟩:P.1):=by
     by_contra hnu;exact ha_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have ha_W_unit:IsUnit (⟨a.1,hPW (hA1_le_P a.2)⟩:W_O):=
     ha_P_unit.map (Subalgebra.inclusion hPW).toRingHom
    exact(IsLocalRing.mem_maximalIdeal _).mp (hdom_PW.2 ⟨a.1,hA1_le_PW a.2⟩ ha) ha_W_unit
   apply Subtype.ext
   rw[hP₁_loc,hP₂_loc];congr 1
  exact hx_not_mW (hdom_PW.2 ⟨x_out.1,hP_eq ▸ x_out.2⟩ (by cases hP_eq;exact hx_mP))
 ·
  refine⟨D,le_antisymm hdom_D.1 fun y hy=> ?_⟩
  by_contra hy_not
  have hy0:y≠0:=fun h0=>hy_not (h0 ▸ D.1.zero_mem)
  have hyinv_D:y⁻¹∈D.1:=(dvrValuationSubring D.1).mem_or_inv_mem y |>.resolve_left hy_not
  have hinv_mD:(⟨y⁻¹,hyinv_D⟩:D.1)∈maximalIdeal D.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
   obtain⟨u,hu_eq⟩:=hu.exists_right_inv
   have h1:y⁻¹*u.1=1:=congr_arg Subtype.val hu_eq
   have hyu:y=u.1:=mul_left_cancel₀ (inv_ne_zero hy0) (by rw[inv_mul_cancel₀ hy0,h1])
   exact hy_not (hyu ▸ u.2)
  have hinv_mW:=hdom_D.2 _ hinv_mD
  have h1:(⟨y,hy⟩:W_O)*⟨y⁻¹,hdom_D.1 hyinv_D⟩=1:=Subtype.ext (mul_inv_cancel₀ hy0)
  exact(IsLocalRing.maximalIdeal.isMaximal W_O).ne_top
   (Ideal.eq_top_of_isUnit_mem _ (h1 ▸ (maximalIdeal W_O).mul_mem_left _ hinv_mW) isUnit_one)
def DominatesClosedPt{S:SmoothProjSurface C K}(D_j:S.toProjModel.PrimeDiv)
  (P:S.toProjModel.ClosedPt)(hPD:P.onDiv D_j)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  (v:CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)):Prop:=
 (∀a:P.1,CurveRR7000.Place.val C (IsLocalRing.ResidueField D_j.1) v
  (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩)≤1) ∧
 (∀a:P.1,a∈maximalIdeal P.1→ CurveRR7000.Place.val C (IsLocalRing.ResidueField D_j.1) v
  (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩)<1)
lemma closedPt_eq_of_dominated_by_place{S:SmoothProjSurface C K}(D_j:S.toProjModel.PrimeDiv)
  {P₁ P₂:S.toProjModel.ClosedPt}{hP₁D:P₁.onDiv D_j}{hP₂D:P₂.onDiv D_j}
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  {v:CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)}
  (h1:DominatesClosedPt D_j P₁ hP₁D v)(h2:DominatesClosedPt D_j P₂ hP₂D v):
  P₁=P₂:=by
 let L:=IsLocalRing.ResidueField D_j.1
 obtain⟨j₁,m₁,hm₁,hP₁⟩:=P₁.2
 obtain⟨j₂,m₂,hm₂,hP₂⟩:=P₂.2
 have hA1_le_P1:S.toProjModel.affineChart j₁≤P₁.1:=
  hP₁.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₁) m₁ hm₁.isPrime
 have hA2_le_P2:S.toProjModel.affineChart j₂≤P₂.1:=
  hP₂.symm ▸ @le_locSubalgebra C K _ _ _ (S.toProjModel.affineChart j₂) m₂ hm₂.isPrime
 let r:K:=S.toProjModel.coords j₂/S.toProjModel.coords j₁
 let rinv:K:=S.toProjModel.coords j₁/S.toProjModel.coords j₂
 have hr_P1:r∈P₁.1:=hA1_le_P1 (S.toProjModel.ratio_mem_affineChart j₂ j₁)
 have hrinv_P2:rinv∈P₂.1:=hA2_le_P2 (S.toProjModel.ratio_mem_affineChart j₁ j₂)
 have hr_mul:r*rinv=1:=by
  dsimp only[r,rinv]
  field_simp [S.toProjModel.coords_ne_zero j₁,S.toProjModel.coords_ne_zero j₂]
 have hres_mul:IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩*IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩=1:=by
  rw[←map_mul];exact(congr_arg (IsLocalRing.residue D_j.1) (Subtype.ext hr_mul)).trans (map_one _)
 have hval_r_le:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩)≤1:=h1.1 ⟨r,hr_P1⟩
 have hval_rinv_le:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)≤1:=h2.1 ⟨rinv,hrinv_P2⟩
 have hval_prod:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩) *
   CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)=1:=by
  rw[←map_mul,hres_mul,map_one]
 have hrinv_not_mP2:(⟨rinv,hrinv_P2⟩:P₂.1)∉maximalIdeal P₂.1:=fun hmem=>by
  have hlt:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)<1:=
   h2.2 ⟨rinv,hrinv_P2⟩ hmem
  have hprod_lt:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩) *
    CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)<1:=
   (mul_le_mul_of_nonneg_right hval_r_le zero_le).trans_lt (by simpa using hlt)
  exact lt_irrefl 1 (hval_prod ▸ hprod_lt)
 have hr_P2:r∈P₂.1:=by
  have hinv_u:IsUnit (⟨rinv,hrinv_P2⟩:P₂.1):=by
   by_contra hnu;exact hrinv_not_mP2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hinv_u.exists_left_inv
  have hu_eq:u.1=r:=by
   have h1':u.1*rinv=1:=congr_arg Subtype.val hu
   have hrinv0:rinv≠0:=div_ne_zero (S.toProjModel.coords_ne_zero j₁) (S.toProjModel.coords_ne_zero j₂)
   exact mul_right_cancel₀ hrinv0 (h1'.trans hr_mul.symm)
  exact hu_eq ▸ u.2
 have hA1_le_P2:S.toProjModel.affineChart j₁≤P₂.1:=by
  show Algebra.adjoin C (Set.range fun i=>S.toProjModel.coords i/S.toProjModel.coords j₁)≤P₂.1
  rw[Algebra.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  dsimp only
  have hEq:S.toProjModel.coords i/S.toProjModel.coords j₁ =
    (S.toProjModel.coords i/S.toProjModel.coords j₂)*r:=by
   dsimp only[r];field_simp [S.toProjModel.coords_ne_zero j₁,S.toProjModel.coords_ne_zero j₂]
  rw[hEq]
  exact P₂.1.mul_mem (hA2_le_P2 (S.toProjModel.ratio_mem_affineChart i j₂)) hr_P2
 obtain⟨hm₁',hP₁_loc⟩:=P₁.eq_locSubalgebra_of_le j₁ hA1_le_P1
 obtain⟨hm₂',hP₂_loc⟩:=P₂.eq_locSubalgebra_of_le j₁ hA1_le_P2
 have hm_eq:(maximalIdeal P₁.1).comap (Subalgebra.inclusion hA1_le_P1).toRingHom =
   (maximalIdeal P₂.1).comap (Subalgebra.inclusion hA1_le_P2).toRingHom:=by
  refine hm₁'.eq_of_le hm₂'.ne_top fun a ha=> ?_


  have hlt1:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩)<1:=
   h1.2 ⟨a.1,hA1_le_P1 a.2⟩ ha
  let c₂:C:=P₂.ev ⟨a.1,hA1_le_P2 a.2⟩
  have hsub_m2:(⟨a.1,hA1_le_P2 a.2⟩:P₂.1)-algebraMap C P₂.1 c₂∈maximalIdeal P₂.1:=
   P₂.sub_ev_mem_maximalIdeal ⟨a.1,hA1_le_P2 a.2⟩
  have hlt2:CurveRR7000.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩ -
    algebraMap C L c₂)<1:=by
   have hres_sub:IsLocalRing.residue D_j.1
      ⟨(⟨a.1,hA1_le_P2 a.2⟩-algebraMap C P₂.1 c₂:P₂.1).1,
       hP₂D (P₂.1.sub_mem (hA1_le_P2 a.2) (P₂.1.algebraMap_mem c₂))⟩ =
     IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩-algebraMap C L c₂:=by
    change IsLocalRing.residue D_j.1 (⟨a.1,hP₁D (hA1_le_P1 a.2)⟩-algebraMap C D_j.1 c₂)=_
    rw[map_sub];rfl
   rw[←hres_sub];exact h2.2 _ hsub_m2
  have hc2_zero:c₂=0:=by
   by_contra hc2
   have hrew:algebraMap C L c₂ =
     IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩ -
      (IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩-algebraMap C L c₂):=by ring
   have hlt_c:CurveRR7000.Place.val C L v (algebraMap C L c₂)<1:=by
    rw[hrew];exact(Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
   rw[CurveRR7000.Place.val_algebraMap_F C L v hc2] at hlt_c
   exact lt_irrefl 1 hlt_c
  exact(ProjModel.ClosedPt.ev_eq_zero_iff P₂ ⟨a.1,hA1_le_P2 a.2⟩).mp hc2_zero
 apply Subtype.ext
 rw[hP₁_loc,hP₂_loc];congr 1
lemma place_of_smooth_pt_dominating[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S S₁:SmoothProjSurface C K}
  (hdom:Dominates S₁.toProjModel S.toProjModel)
  (D_j:S.toProjModel.PrimeDiv)(hnoZ₁:NoBasePt S₁ (zk C K))
  (P₁:S₁.toProjModel.ClosedPt)
  (hP₁D:P₁.onDiv (strictTransform S₁ S hdom D_j))
  (hm1:multAt P₁.1 (localEq S₁ P₁ (strictTransform S₁ S hdom D_j))=1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:
  let D₁:=strictTransform S₁ S hdom D_j
  let hD₁_val:D₁.1=D_j.1:=strictTransform_val S₁ S hdom D_j
  let hPD:(mapClosedPt hdom P₁).onDiv D_j:=
   (mapClosedPt_le hdom P₁).trans (hD₁_val ▸ hP₁D)
  ∃v:CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1),
   DominatesClosedPt D_j (mapClosedPt hdom P₁) hPD v ∧
   (∀a:P₁.1,a≠0→ S₁.ordVal D₁ a.1=0 →
    CurveRR7000.Place.ord C (IsLocalRing.ResidueField D_j.1) v
     (IsLocalRing.residue D_j.1 ⟨a.1,hD₁_val ▸ hP₁D a.2⟩) =
    (LocalSurface2D7000.localInterLength P₁.1 a (localEq S₁ P₁ D₁):ℤ)):=by
 dsimp only
 let L:=IsLocalRing.ResidueField D_j.1
 let D₁:=strictTransform S₁ S hdom D_j
 have hD₁_val:D₁.1=D_j.1:=strictTransform_val S₁ S hdom D_j
 have hPD:(mapClosedPt hdom P₁).onDiv D_j:=(mapClosedPt_le hdom P₁).trans (hD₁_val ▸ hP₁D)

 obtain⟨S_sm,hdom_sm,hsm,_,_,_,hover⟩:=exists_smooth_res_preserving_localInter S₁ D₁ hnoZ₁
 let D_sm:=strictTransform S_sm S₁ hdom_sm D₁
 have hDsm_val:D_sm.1=D_j.1:=(strictTransform_val S_sm S₁ hdom_sm D₁).trans hD₁_val

 have hplace_bij_aux:∀(D':S_sm.toProjModel.PrimeDiv) (hD:D'.1=D_j.1),IsSmoothCurve S_sm D' →
   ∃e:{Q:S_sm.toProjModel.ClosedPt // Q.onDiv D'} ≃ CurveRR7000.Place C L,
    ∀(Q:{Q:S_sm.toProjModel.ClosedPt // Q.onDiv D'}) (a:Q.1.1),
     a≠0→ S_sm.ordVal D' a.1=0 →
     (LocalSurface2D7000.localInterLength Q.1.1 a (localEq S_sm Q.1 D'):ℤ) =
      CurveRR7000.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1,hD ▸ Q.2 a.2⟩):=by
  intro D' hD hsmD
  cases D' with
  | mk R' hR'=>
   dsimp only at hD;subst hD
   obtain⟨e,_,hlen⟩:=SmoothAdjunction7000.smooth_place_bijection S_sm ⟨D_j.1,hR'⟩ hsmD
   exact⟨e,hlen⟩
 obtain⟨e,he_len⟩:=hplace_bij_aux D_sm hDsm_val hsm
 obtain⟨overP,_,hsum_len⟩:=hover P₁ hP₁D

 obtain⟨t,hmax_t⟩:=exists_regular_params_of_multAt_one hm1
 have ht_mP:t∈maximalIdeal P₁.1:=hmax_t.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
 have ht_ne0:t≠0:=
  (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rwa[Set.pair_comm])).1
 have ht_ord:S₁.ordVal D₁ t.1=0:=by
  have hnn:0≤S₁.ordVal D₁ t.1:=
   (dvrOrd_nonneg_iff D₁.1 (fun h=>ht_ne0 (Subtype.ext h))).mpr (hP₁D t.2)
  by_contra hne0
  have hpos:0<S₁.ordVal D₁ t.1:=by omega
  have hm:t∈(maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁D).toRingHom:=
   ((dvrOrd_pos_iff D₁.1 (fun h=>ht_ne0 (Subtype.ext h))).mp hpos).2
  rw[localEq_span_of_onDiv S₁ P₁ D₁ hP₁D] at hm
  exact(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax_t).2.2.1 hm
 have ht_len1:LocalSurface2D7000.localInterLength P₁.1 t (localEq S₁ P₁ D₁)=1:=by
  rw[LocalSurface2D7000.localInterLength_comm];exact LocalSurface2D7000.localInterLength_params hmax_t
 have hsum_t: ∑Q∈overP,
   (LocalSurface2D7000.localInterLength Q.1.1
    ⟨t.1,(Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm):ℤ)=1:=by
  rw[hsum_len t ht_ne0 ht_ord,ht_len1];rfl
 have hterm_pos:∀Q∈overP,(1:ℤ) ≤
   (LocalSurface2D7000.localInterLength Q.1.1
    ⟨t.1,(Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm):ℤ):=fun Q _=>by
  have hle_Q:P₁.1≤Q.1.1:=by have h:=mapClosedPt_le hdom_sm Q.1;rwa[Q.2.2] at h
  have hdom_Q:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P₁ Q.1 hle_Q
  let tQ:Q.1.1:=⟨t.1,hle_Q t.2⟩
  have htQ_m:tQ∈maximalIdeal Q.1.1:=hdom_Q.2 t ht_mP
  have htQ_ne0:tQ≠0:=fun h=>ht_ne0 (Subtype.ext (by simpa[tQ] using congr_arg Subtype.val h))
  have htQ_ord:S_sm.ordVal D_sm tQ.1=0:=by
   rw[ordVal_congr_subalg (strictTransform_val S_sm S₁ hdom_sm D₁)];exact ht_ord
  have hcop:=coprime_localEq_of_ordVal_zero S_sm D_sm Q.2.1 htQ_ne0 htQ_ord
  have hI_le:Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
   rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
   exact⟨htQ_m,IsLocalRing.le_maximalIdeal
    (localEq_span_of_onDiv S_sm Q.1 D_sm Q.2.1 ▸ (primeDiv_comap_height_one S_sm Q.1 D_sm Q.2.1).1).ne_top
    (Ideal.subset_span rfl)⟩
  have hne_top:Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1)≠ ⊤ := fun htop=>
   (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
  have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1))≠ ⊤ :=
   LocalSurface2D7000.length_quotient_span_pair_ne_top htQ_ne0 hcop
  have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1)):=
   Ideal.Quotient.nontrivial_iff.mpr hne_top
  have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1))≠0:=
   ne_of_gt (Module.length_pos_iff.mpr hnt)
  have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1))).toNat≠0:=
   fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
  change (1:ℤ)≤((Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,localEq S_sm Q.1 D_sm}:Set Q.1.1))).toNat:ℤ)
  omega
 have hcard_eq_one:overP.card=1:=by
  have hle1:(overP.card:ℤ)≤1:=by
   calc (overP.card:ℤ)= ∑_∈overP,(1:ℤ):=by simp
    _≤ ∑Q∈overP,(LocalSurface2D7000.localInterLength Q.1.1
       ⟨t.1,(Q.2.2 ▸ mapClosedPt_le hdom_sm Q.1) t.2⟩ (localEq S_sm Q.1 D_sm):ℤ):=
      Finset.sum_le_sum hterm_pos
    _=1:=hsum_t
  have hne:overP.Nonempty:=by
   by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.sum_empty] at hsum_t
   exact zero_ne_one hsum_t
  have hge1:1≤overP.card:=Finset.one_le_card.mpr hne
  omega
 obtain⟨Q₀,hover_eq⟩:=Finset.card_eq_one.mp hcard_eq_one
 let v:CurveRR7000.Place C L:=e ⟨Q₀.1,Q₀.2.1⟩
 have hord_eq:∀a:P₁.1,a≠0→ S₁.ordVal D₁ a.1=0 →
   CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hD₁_val ▸ hP₁D a.2⟩) =
   (LocalSurface2D7000.localInterLength P₁.1 a (localEq S₁ P₁ D₁):ℤ):=fun a ha0 ha_ord=>by
  have hsum_a:=hsum_len a ha0 ha_ord
  rw[hover_eq,Finset.sum_singleton] at hsum_a
  rw[←hsum_a]
  let aQ:Q₀.1.1:=⟨a.1,(Q₀.2.2 ▸ mapClosedPt_le hdom_sm Q₀.1) a.2⟩
  have haQ_ne0:aQ≠0:=fun h=>ha0 (Subtype.ext (by simpa[aQ] using congr_arg Subtype.val h))
  have haQ_ord:S_sm.ordVal D_sm aQ.1=0:=by
   rw[ordVal_congr_subalg (strictTransform_val S_sm S₁ hdom_sm D₁)];exact ha_ord
  exact(he_len ⟨Q₀.1,Q₀.2.1⟩ aQ haQ_ne0 haQ_ord).symm
 refine⟨v,⟨?_, ?_⟩,hord_eq⟩
 · intro a
   let a₁:P₁.1:=⟨a.1,mapClosedPt_le hdom P₁ a.2⟩
   by_cases hres0:IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
   · rw[hres0,map_zero];exact bot_le
   · have ha₁_ne0:a₁≠0:=fun h0=>hres0 (by
      have h1:a.1=0:=congr_arg Subtype.val h0
      change IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
      rw[show(⟨a.1,hPD a.2⟩:D_j.1)=0 from Subtype.ext h1,map_zero])
     have ha₁_ord:S₁.ordVal D₁ a₁.1=0:=by
      have hnn:0≤S₁.ordVal D₁ a₁.1:=(dvrOrd_nonneg_iff D₁.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
      by_contra hne0
      have hpos:0<S.ordVal D_j a.1:=by
       have:0<S₁.ordVal D₁ a₁.1:=by omega
       rwa[ordVal_congr_subalg hD₁_val] at this
      have hm:=((dvrOrd_pos_iff D_j.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mp hpos).2
      exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
     have hord_nn:0≤CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩):=by
      rw[hord_eq a₁ ha₁_ne0 ha₁_ord];exact Nat.cast_nonneg _
     rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hres0, ←WithZero.exp_zero,WithZero.exp_le_exp]
     omega
 · intro a ha_m
   let a₁:P₁.1:=⟨a.1,mapClosedPt_le hdom P₁ a.2⟩
   have ha₁_m:a₁∈maximalIdeal P₁.1:=
    (ProjModel.ClosedPt.isDominatedBy_of_closedPt (mapClosedPt hdom P₁) P₁ (mapClosedPt_le hdom P₁)).2 a ha_m
   by_cases hres0:IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
   · rw[hres0,map_zero];exact zero_lt_one
   · have ha₁_ne0:a₁≠0:=fun h0=>hres0 (by
      have h1:a.1=0:=congr_arg Subtype.val h0
      rw[show(⟨a.1,hPD a.2⟩:D_j.1)=0 from Subtype.ext h1,map_zero])
     have ha₁_ord:S₁.ordVal D₁ a₁.1=0:=by
      have hnn:0≤S₁.ordVal D₁ a₁.1:=(dvrOrd_nonneg_iff D₁.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
      by_contra hne0
      have hpos:0<S.ordVal D_j a.1:=by
       have:0<S₁.ordVal D₁ a₁.1:=by omega
       rwa[ordVal_congr_subalg hD₁_val] at this
      have hm:=((dvrOrd_pos_iff D_j.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mp hpos).2
      exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
     have hcop:=coprime_localEq_of_ordVal_zero S₁ D₁ hP₁D ha₁_ne0 ha₁_ord
     have hI_le:Ideal.span ({a₁,localEq S₁ P₁ D₁}:Set P₁.1)≤ maximalIdeal P₁.1:=by
      rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact⟨ha₁_m,IsLocalRing.le_maximalIdeal
       (localEq_span_of_onDiv S₁ P₁ D₁ hP₁D ▸ (primeDiv_comap_height_one S₁ P₁ D₁ hP₁D).1).ne_top
       (Ideal.subset_span rfl)⟩
     have hne_top:Ideal.span ({a₁,localEq S₁ P₁ D₁}:Set P₁.1)≠ ⊤ := fun htop=>
      (IsLocalRing.maximalIdeal.isMaximal P₁.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
     have hlen_ne:Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,localEq S₁ P₁ D₁}:Set P₁.1))≠ ⊤ :=
      LocalSurface2D7000.length_quotient_span_pair_ne_top ha₁_ne0 hcop
     have hne0:Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,localEq S₁ P₁ D₁}:Set P₁.1))≠0:=
      ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
     have htoNat:(Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,localEq S₁ P₁ D₁}:Set P₁.1))).toNat≠0:=
      fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
     have hord_pos:1≤CurveRR7000.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩):=by
      rw[hord_eq a₁ ha₁_ne0 ha₁_ord];unfold LocalSurface2D7000.localInterLength;omega
     rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hres0, ←WithZero.exp_zero,WithZero.exp_lt_exp]
     omega
end DominanceAndPlaces
section InsepCases
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma blowupChart_ev_eq_eval{S:SmoothProjSurface C K}
  {P:S.toProjModel.ClosedPt}{x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (Q:(blowupPoint S P).toProjModel.ClosedPt)
  (c:C)(hPQ:P.1≤Q.1)(htQ:u.1/x.1∈Q.1)
  (hmaxQ:maximalIdeal Q.1 =
   Ideal.span ({(⟨x.1,hPQ x.2⟩:Q.1),⟨u.1/x.1,htQ⟩-algebraMap C Q.1 c}:Set Q.1)):
  ∃hBQ:blowupChartSubalg P x u≤Q.1,
   ∀b:blowupChartSubalg P x u,
    Q.ev ⟨b.1,hBQ b.2⟩=(blowupChartQuotHom S P hmax b).eval c:=by
 let B:=blowupChartSubalg P x u
 have hBQ:B≤Q.1:=by
  have hpoly:∀F:P.1[X],(blowupChartPolyHom P x u F).1∈Q.1:=fun F=>by
   induction F using Polynomial.induction_on' with
   | add F₁ F₂ h₁ h₂=>rw[map_add,Subalgebra.coe_add];exact Q.1.add_mem h₁ h₂
   | monomial n a=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    have h1:(blowupChartPolyHom P x u (Polynomial.C a)).1=a.1:=by simp[blowupChartPolyHom]
    have h2:(blowupChartPolyHom P x u Polynomial.X).1=u.1/x.1:=by simp[blowupChartPolyHom]
    rw[h1,h2];exact Q.1.mul_mem (hPQ a.2) (pow_mem htQ n)
  intro y hy
  obtain⟨F,hF⟩:=blowupChartPolyHom_surjective P x u ⟨y,hy⟩
  have hyEq:y=(blowupChartPolyHom P x u F).1:=(congr_arg Subtype.val hF).symm
  rw[hyEq];exact hpoly F
 refine⟨hBQ,fun b=> ?_⟩
 have hdomPQ:=ProjModel.ClosedPt.isDominatedBy_of_closedPt P Q hPQ
 have hev_P:∀a:P.1,Q.ev ⟨a.1,hPQ a.2⟩=P.ev a:=fun a=>by
  have hm:(⟨a.1,hPQ a.2⟩:Q.1)-algebraMap C Q.1 (P.ev a)∈maximalIdeal Q.1:=
   hdomPQ.2 (a-algebraMap C P.1 (P.ev a)) (P.sub_ev_mem_maximalIdeal a)
  have h0:=(ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr hm
  rw[map_sub,ProjModel.ClosedPt.ev_algebraMap] at h0
  exact sub_eq_zero.mp h0
 have hev_t:Q.ev ⟨u.1/x.1,htQ⟩=c:=by
  have hm:(⟨u.1/x.1,htQ⟩:Q.1)-algebraMap C Q.1 c∈maximalIdeal Q.1:=
   hmaxQ.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h0:=(ProjModel.ClosedPt.ev_eq_zero_iff Q _).mpr hm
  rw[map_sub,ProjModel.ClosedPt.ev_algebraMap] at h0
  exact sub_eq_zero.mp h0
 obtain⟨F,rfl⟩:=blowupChartPolyHom_surjective P x u b
 rw[blowupChartQuotHom_comp_polyHom S P hmax]
 induction F using Polynomial.induction_on' with
 | add F₁ F₂ h₁ h₂=>
  have hsum:(⟨(blowupChartPolyHom P x u (F₁+F₂)).1,hBQ (blowupChartPolyHom P x u (F₁+F₂)).2⟩:Q.1) =
    ⟨(blowupChartPolyHom P x u F₁).1,hBQ (blowupChartPolyHom P x u F₁).2⟩ +
    ⟨(blowupChartPolyHom P x u F₂).1,hBQ (blowupChartPolyHom P x u F₂).2⟩:=
   Subtype.ext (by rw[map_add];rfl)
  rw[hsum,map_add,h₁,h₂,Polynomial.map_add,Polynomial.eval_add]
 | monomial n a=>
  have h1:(blowupChartPolyHom P x u (Polynomial.C a)).1=a.1:=by simp[blowupChartPolyHom]
  have h2:(blowupChartPolyHom P x u Polynomial.X).1=u.1/x.1:=by simp[blowupChartPolyHom]
  have hmon:(⟨(blowupChartPolyHom P x u (Polynomial.monomial n a)).1,
    hBQ (blowupChartPolyHom P x u (Polynomial.monomial n a)).2⟩:Q.1) =
    ⟨a.1,hPQ a.2⟩*⟨u.1/x.1,htQ⟩^n:=Subtype.ext (by
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,
    h1,h2];rfl)
  rw[hmon,map_mul,map_pow,hev_P a,hev_t,Polynomial.map_monomial,Polynomial.eval_monomial];rfl
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma localInter_congr_subalg{S₁ S₂:SmoothProjSurface C K}
  {P₁:S₁.toProjModel.ClosedPt}{P₂:S₂.toProjModel.ClosedPt}(hP:P₁.1=P₂.1)
  {D₁ E₁:S₁.toProjModel.PrimeDiv}{D₂ E₂:S₂.toProjModel.PrimeDiv}
  (hD:D₁.1=D₂.1)(hE:E₁.1=E₂.1):
  localInter S₁ P₁ D₁ E₁=localInter S₂ P₂ D₂ E₂:=by
 have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂]
   (hR:R₁=R₂)(I₁ J₁:Ideal R₁)(I₂ J₂:Ideal R₂)(u₁ v₁:R₁)(u₂ v₂:R₂),
   (∀x:K,(hx₁:x∈R₁)→(hx₂:x∈R₂)→(⟨x,hx₁⟩∈I₁↔⟨x,hx₂⟩∈I₂)) →
   (∀x:K,(hx₁:x∈R₁)→(hx₂:x∈R₂)→(⟨x,hx₁⟩∈J₁↔⟨x,hx₂⟩∈J₂)) →
   I₁=Ideal.span ({u₁}:Set R₁)→I₂=Ideal.span ({u₂}:Set R₂) →
   J₁=Ideal.span ({v₁}:Set R₁)→J₂=Ideal.span ({v₂}:Set R₂) →
   LocalSurface2D7000.localInterLength R₁ u₁ v₁=LocalSurface2D7000.localInterLength R₂ u₂ v₂:=by
  rintro R _ _ _ rfl I₁ J₁ I₂ J₂ u₁ v₁ u₂ v₂ hI hJ hu₁ hu₂ hv₁ hv₂
  have hIeq:I₁=I₂:=Ideal.ext fun x=>hI x.1 x.2 x.2
  have hJeq:J₁=J₂:=Ideal.ext fun x=>hJ x.1 x.2 x.2
  have hass_u:Associated u₁ u₂:=Ideal.span_singleton_eq_span_singleton.mp (hu₁.symm.trans (hIeq.trans hu₂))
  have hass_v:Associated v₁ v₂:=Ideal.span_singleton_eq_span_singleton.mp (hv₁.symm.trans (hJeq.trans hv₂))
  rw[localInterLength_of_associated v₁ hass_u,LocalSurface2D7000.localInterLength_comm,
   localInterLength_of_associated u₂ hass_v,LocalSurface2D7000.localInterLength_comm]
 by_cases hPD1:P₁.onDiv D₁
 · have hPD2:P₂.onDiv D₂:=by change P₂.1≤D₂.1;rw[←hP, ←hD];exact hPD1
   by_cases hPE1:P₁.onDiv E₁
   · have hPE2:P₂.onDiv E₂:=by change P₂.1≤E₂.1;rw[←hP, ←hE];exact hPE1
     unfold localInter
     refine hgen P₁.1 P₂.1 hP
      ((maximalIdeal D₁.1).comap (Subalgebra.inclusion hPD1).toRingHom)
      ((maximalIdeal E₁.1).comap (Subalgebra.inclusion hPE1).toRingHom)
      ((maximalIdeal D₂.1).comap (Subalgebra.inclusion hPD2).toRingHom)
      ((maximalIdeal E₂.1).comap (Subalgebra.inclusion hPE2).toRingHom)
      (localEq S₁ P₁ D₁) (localEq S₁ P₁ E₁) (localEq S₂ P₂ D₂) (localEq S₂ P₂ E₂)
      ?_ ?_
      (localEq_span_of_onDiv S₁ P₁ D₁ hPD1) (localEq_span_of_onDiv S₂ P₂ D₂ hPD2)
      (localEq_span_of_onDiv S₁ P₁ E₁ hPE1) (localEq_span_of_onDiv S₂ P₂ E₂ hPE2)
     · intro x hx₁ hx₂
       by_cases hx0:x=0
       · subst hx0;exact⟨fun _=>Ideal.zero_mem _,fun _=>Ideal.zero_mem _⟩
       · constructor<;>intro hm
         · have hpos:0<S₁.ordVal D₁ x:=(dvrOrd_pos_iff D₁.1 hx0).mpr ⟨hPD1 hx₁,hm⟩
           rw[ordVal_congr_subalg hD] at hpos
           exact((dvrOrd_pos_iff D₂.1 hx0).mp hpos).2
         · have hpos:0<S₂.ordVal D₂ x:=(dvrOrd_pos_iff D₂.1 hx0).mpr ⟨hPD2 hx₂,hm⟩
           rw[ordVal_congr_subalg hD.symm] at hpos
           exact((dvrOrd_pos_iff D₁.1 hx0).mp hpos).2
     · intro x hx₁ hx₂
       by_cases hx0:x=0
       · subst hx0;exact⟨fun _=>Ideal.zero_mem _,fun _=>Ideal.zero_mem _⟩
       · constructor<;>intro hm
         · have hpos:0<S₁.ordVal E₁ x:=(dvrOrd_pos_iff E₁.1 hx0).mpr ⟨hPE1 hx₁,hm⟩
           rw[ordVal_congr_subalg hE] at hpos
           exact((dvrOrd_pos_iff E₂.1 hx0).mp hpos).2
         · have hpos:0<S₂.ordVal E₂ x:=(dvrOrd_pos_iff E₂.1 hx0).mpr ⟨hPE2 hx₂,hm⟩
           rw[ordVal_congr_subalg hE.symm] at hpos
           exact((dvrOrd_pos_iff E₁.1 hx0).mp hpos).2
   · have hPE2:¬ P₂.onDiv E₂:=fun h=>hPE1 (by change P₁.1≤E₁.1;rw[hP,hE];exact h)
     rw[localInter_eq_zero_of_not_onDiv_right S₁ P₁ D₁ hPE1,localInter_eq_zero_of_not_onDiv_right S₂ P₂ D₂ hPE2]
 · have hPD2:¬ P₂.onDiv D₂:=fun h=>hPD1 (by change P₁.1≤D₁.1;rw[hP,hD];exact h)
   rw[localInter_eq_zero_of_not_onDiv_left S₁ P₁ hPD1 E₁,localInter_eq_zero_of_not_onDiv_left S₂ P₂ hPD2 E₂]
lemma insep_case2b_other_branch{S S0:SmoothProjSurface C K}
  (hdom0:Dominates S0.toProjModel S.toProjModel)
  (hnoZ:NoBasePt S (zk C K))(hnoZ0:NoBasePt S0 (zk C K))
  {D_j C_i:S.toProjModel.PrimeDiv}
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0)
  {P:S.toProjModel.ClosedPt}{P0:S0.toProjModel.ClosedPt}
  (hP0_eq:P0.1=P.1)
  {z_i:C}{x0 u0 g0:P0.1}
  (hx0_form:(∃c:C,x0.1=Xk C K-algebraMap C K c)∨x0.1=(Xk C K)⁻¹)
  (hmax0:maximalIdeal P0.1=Ideal.span ({x0,u0}:Set P0.1))
  (hzk_eq:zk C K-algebraMap C K z_i=u0.1*g0.1)
  (hderZ_u0:derZ C K u0.1≠0)
  (hord_R:∀W:S.toProjModel.PrimeDiv,P.onDiv W→ S.ordVal W (derZ C K u0.1)⁻¹=differentDiv S W)
  {p:ℕ}(hp:p.Prime)[CharP C p]
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩)
  (data:BlowupChainData S0 (strictTransform S0 S hdom0 D_j) (strictTransform S0 S hdom0 C_i) P0 z_i x0 u0 g0)
  (hn_r_lt_p:data.n_r<p)
  (Q₀:(blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt)
  (hQ₀_E:Q₀.onDiv (excDiv data.S_prev data.P_prev))
  (hQ₀_D:Q₀.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
   (blowupPoint_dominates data.S_prev data.P_prev)
   (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))))
  (hQ₀_uniq_D:∀Q:(blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt,
   Q.onDiv (excDiv data.S_prev data.P_prev) →
   Q.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
    (blowupPoint_dominates data.S_prev data.P_prev)
    (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) →
   Q=Q₀)
  (hQ₀_inter1:localInter (blowupPoint data.S_prev data.P_prev) Q₀
   (excDiv data.S_prev data.P_prev)
   (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
    (blowupPoint_dominates data.S_prev data.P_prev)
    (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j)))=1)
  {w₀:C}(hPQ₀:data.P_prev.1≤Q₀.1)(htQ₀:data.u_prev.1/data.x_prev.1∈Q₀.1)
  (hmaxQ₀:maximalIdeal Q₀.1 =
   Ideal.span ({(⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩:Q₀.1),
    ⟨data.u_prev.1/data.x_prev.1,htQ₀⟩-algebraMap C Q₀.1 w₀}:Set Q₀.1)):
  ∃W_S∈(horizDifferent S).support.erase D_j,
   localInter S P D_j C_i≤localInter S P W_S D_j:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let D0:=strictTransform S0 S hdom0 D_j
 let C0:=strictTransform S0 S hdom0 C_i
 let S_prev:=data.S_prev
 let P_prev:=data.P_prev
 let S_end:=blowupPoint S_prev P_prev
 let hdom_step:=blowupPoint_dominates S_prev P_prev
 let hdom_end0:Dominates S_end.toProjModel S0.toProjModel:=hdom_step.trans data.hdom_prev
 let hdom_endS:Dominates S_end.toProjModel S.toProjModel:=hdom_end0.trans hdom0
 let E_end:=excDiv S_prev P_prev
 let D_prev:=strictTransform S_prev S0 data.hdom_prev D0
 let D_end:=strictTransform S_end S_prev hdom_step D_prev
 have hDend_trS:D_end=strictTransform S_end S hdom_endS D_j:=by
  apply Subtype.ext
  rw[strictTransform_val S_end S_prev hdom_step,strictTransform_val S_prev S0 data.hdom_prev,
   strictTransform_val S0 S hdom0,strictTransform_val S_end S hdom_endS]
 let B:=blowupChartSubalg P_prev data.x_prev data.u_prev
 let xB:B:=⟨data.x_prev.1,le_blowupChartSubalg P_prev data.x_prev data.u_prev data.x_prev.2⟩
 let wB:B:=⟨data.u_prev.1/data.x_prev.1,div_mem_blowupChartSubalg P_prev data.x_prev data.u_prev⟩
 let φ:C[X]:=blowupChartQuotHom S_prev P_prev data.hmax_prev data.Φ_r
 obtain⟨hB_le_Q₀,hQ₀_ev⟩:=blowupChart_ev_eq_eval data.hmax_prev Q₀ w₀ hPQ₀ htQ₀ hmaxQ₀

 have hw₀_ne0:w₀≠0:=by
  intro hw0
  subst hw0
  obtain⟨hQ_end,hPend_loc⟩:=data.hP_end_loc
  have hPend_le_Q₀:data.P_end.1≤Q₀.1:=by
   rw[hPend_loc]
   rintro y ⟨a,s,hs,rfl⟩
   have hs_not_mQ:(⟨s.1,hB_le_Q₀ s.2⟩:Q₀.1)∉maximalIdeal Q₀.1:=fun hsm=>by
    apply hs
    have hq0:(blowupChartQuotHom S_prev P_prev data.hmax_prev s).eval 0=0:=by
     rw[←hQ₀_ev s];exact(ProjModel.ClosedPt.ev_eq_zero_iff Q₀ _).mpr hsm
    have hdvdX:Polynomial.X∣blowupChartQuotHom S_prev P_prev data.hmax_prev s:=by
     rw[←sub_zero Polynomial.X, ←Polynomial.C_0,Polynomial.dvd_iff_isRoot];exact hq0
    obtain⟨q,hq⟩:=hdvdX
    obtain⟨b,hb⟩:=blowupChartQuotHom_surjective S_prev P_prev data.hmax_prev q
    have hker:s-wB*b∈RingHom.ker (blowupChartQuotHom S_prev P_prev data.hmax_prev):=by
     rw[RingHom.mem_ker,map_sub,map_mul,blowupChartQuotHom_tB S_prev P_prev data.hmax_prev,hb,hq,sub_self]
    rw[blowupChartQuotHom_ker S_prev P_prev data.hmax_prev,Ideal.mem_span_singleton] at hker
    obtain⟨c,hc⟩:=hker
    have hs_rew:s=xB*c+wB*b:=eq_add_of_sub_eq hc
    rw[hs_rew]
    exact(Ideal.span ({xB,wB}:Set B)).add_mem
     ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
     ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
   rw[div_eq_mul_inv]
   exact Q₀.1.mul_mem (hB_le_Q₀ a.2)
    (inv_mem_of_notMem_maximalIdeal_pt (x:=(⟨s.1,hB_le_Q₀ s.2⟩:Q₀.1)) hs_not_mQ)
  have hEq:data.P_end=Q₀:=mapClosedPt_unique hPend_le_Q₀ le_rfl
  exact data.hP_end_not_D (hEq ▸ hQ₀_D)

 have hx_prev0:data.x_prev≠0:=
  (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1
 have hx01:x0.1≠0:=fun h=>hx_prev0 (Subtype.ext (data.hx_prev.trans h))
 let xQ₀:Q₀.1:=⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩
 have hxQ₀_ne0:xQ₀≠0:=fun h=>hx01 (data.hx_prev.symm.trans (congr_arg Subtype.val h))
 have hE_eq_Q₀:(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom =
   Ideal.span ({xQ₀}:Set Q₀.1):=by
  have hht:=primeDiv_comap_height_one S_end Q₀ E_end hQ₀_E
  have hx_in:xQ₀∈(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom:=by
   have hord:0<S_end.ordVal E_end data.x_prev.1:=by
    rw[ordVal_excDiv_eq_multAt S_prev P_prev hx_prev0,(param_left_multAt_one data.hmax_prev).2];omega
   exact((dvrOrd_pos_iff E_end.1 (data.hx_prev.symm ▸ hx01)).mp hord).2
  have hle:Ideal.span ({xQ₀}:Set Q₀.1)≤(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hx_in
  have hprime:Prime xQ₀:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxQ₀).2.1
  have hsp_prime:(Ideal.span ({xQ₀}:Set Q₀.1)).IsPrime:=(Ideal.span_singleton_prime hxQ₀_ne0).mpr hprime
  have hsp_ne_bot:Ideal.span ({xQ₀}:Set Q₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hxQ₀_ne0
  have:=hht.1
  exact(LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 have hlen_xQ₀:LocalSurface2D7000.localInterLength Q₀.1 xQ₀ (localEq S_end Q₀ D_end)=1:=by
  have hassE:Associated (localEq S_end Q₀ E_end) xQ₀:=
   Ideal.span_singleton_eq_span_singleton.mp ((localEq_span_of_onDiv S_end Q₀ E_end hQ₀_E).symm.trans hE_eq_Q₀)
  have h1:localInter S_end Q₀ E_end D_end=LocalSurface2D7000.localInterLength Q₀.1 xQ₀ (localEq S_end Q₀ D_end):=by
   unfold localInter;exact localInterLength_of_associated _ hassE
  exact h1.symm.trans hQ₀_inter1
 have hmQ₀:multAt Q₀.1 (localEq S_end Q₀ D_end)=1:=by
  have hge1:1≤ multAt Q₀.1 (localEq S_end Q₀ D_end):=
   (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_end Q₀ D_end)).mpr
    (IsLocalRing.le_maximalIdeal
     (localEq_span_of_onDiv S_end Q₀ D_end hQ₀_D ▸ (primeDiv_comap_height_one S_end Q₀ D_end hQ₀_D).1).ne_top
     (Ideal.subset_span rfl))
  have hmultE:multAt Q₀.1 (localEq S_end Q₀ E_end)=1:=
   (strictTransform_param_meets_excDiv_unique S_end Q₀ hmaxQ₀ E_end hQ₀_E hE_eq_Q₀).1
  have hdrop:=sum_localInter_strictTransform_over_pt S_end Q₀
   (strictTransform_ne_excDiv S_prev P_prev D_prev).symm
  dsimp only[S_end,E_end,D_end,hdom_step,S_prev,P_prev,D_prev,D0] at hdrop hmultE hQ₀_inter1 hge1 ⊢
  rw[hmultE,one_mul] at hdrop;omega
 have hnoZ_end:NoBasePt S_end (zk C K):=noBasePt_of_dominates hdom_end0 hnoZ0
 obtain⟨v₀,_,hv₀_ord⟩:=place_of_smooth_pt_dominating hdom_endS D_j hnoZ_end Q₀
  (hDend_trS ▸ hQ₀_D) (by rwa[←hDend_trS])
 have hDend_val:D_end.1=D_j.1:=by rw[hDend_trS];exact strictTransform_val S_end S hdom_endS D_j
 have hx0_ordD:S_end.ordVal D_end xQ₀.1=0:=by
  rw[ordVal_congr_subalg hDend_val]
  change S.ordVal D_j data.x_prev.1=0
  rw[data.hx_prev]
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · rw[hc];exact hDj_Xhoriz.2 c
  · rw[hinv,ordVal_inv S D_j Xk_ne_zero,hDj_Xhoriz.1,neg_zero]
 let ΦQ₀:Q₀.1:=⟨data.Φ_r.1,hB_le_Q₀ data.Φ_r.2⟩
 have hΦQ₀_ne0:ΦQ₀≠0:=fun h=>
  zk_sub_const_ne_zero z_i (by rw[data.hΦ_val,show data.Φ_r.1=0 from congr_arg Subtype.val h,mul_zero])
 have hΦQ₀_ordD:S_end.ordVal D_end ΦQ₀.1=0:=by
  rw[ordVal_congr_subalg hDend_val]
  have h1:=hDj_zhoriz z_i
  rw[data.hΦ_val,ordVal_mul S D_j (pow_ne_zero data.n_r hx01) (fun h=>hΦQ₀_ne0 (Subtype.ext h)),
   ordVal_pow S D_j hx01] at h1
  have hxD:S.ordVal D_j x0.1=0:=by
   have:=hx0_ordD;rw[ordVal_congr_subalg hDend_val] at this;exact data.hx_prev ▸ this
  rw[hxD,mul_zero,zero_add] at h1;exact h1
 have hφ_w₀:φ.eval w₀=0:=by
  rw[←hQ₀_ev data.Φ_r,ProjModel.ClosedPt.ev_eq_zero_iff]

  by_contra hnot_m
  have hΦ_unit:IsUnit ΦQ₀:=by by_contra hnu;exact hnot_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hlen_Φ0:LocalSurface2D7000.localInterLength Q₀.1 ΦQ₀ (localEq S_end Q₀ D_end)=0:=
   LocalSurface2D7000.localInterLength_unit_left Q₀.1 hΦ_unit _
  have hloc_Dend:localEq S_end Q₀ (strictTransform S_end S hdom_endS D_j)=localEq S_end Q₀ D_end:=by
   rw[hDend_trS]
  have hord_x:CurveRR7000.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩)=1:=by
   have h:=hv₀_ord xQ₀ hxQ₀_ne0 (by rwa[←hDend_trS])
   rw[hloc_Dend] at h;rw[h,hlen_xQ₀];rfl
  have hord_Φ:CurveRR7000.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩)=0:=by
   have h:=hv₀_ord ΦQ₀ hΦQ₀_ne0 (by rwa[←hDend_trS])
   rw[hloc_Dend] at h;rw[h,hlen_Φ0];rfl
  have hres_x0:IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.ordVal D_j xQ₀.1:=
    (dvrOrd_pos_iff D_j.1 (data.hx_prev.symm ▸ hx01)).mpr ⟨_,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   rw[ordVal_congr_subalg hDend_val] at hx0_ordD;omega
  have hres_Φ0:IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.ordVal D_j ΦQ₀.1:=
    (dvrOrd_pos_iff D_j.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mpr ⟨_,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   rw[ordVal_congr_subalg hDend_val] at hΦQ₀_ordD;omega

  obtain⟨c₀,hc₀⟩:∃c₀:C,c₀^p=z_i:=by
   have hdeg:(Polynomial.X^p-Polynomial.C z_i:C[X]).degree≠0:=by
    rw[Polynomial.degree_X_pow_sub_C hp.pos z_i];exact Nat.cast_ne_zero.mpr hp.ne_zero
   obtain⟨r,hr⟩:=IsAlgClosed.exists_root _ hdeg
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,sub_eq_zero] at hr
   exact⟨r,hr⟩
  have:Fact p.Prime:=⟨hp⟩
  have:CharP L p:=charP_of_injective_algebraMap (algebraMap C L).injective p
  have hzk_in:zk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
  have hres_z_pow:IsLocalRing.residue D_j.1 ⟨zk C K-algebraMap C K z_i,
    D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem z_i)⟩=(y_z-algebraMap C L c₀)^p:=by
   rw[sub_pow_char y_z (algebraMap C L c₀),hy_z, ←map_pow,hc₀]
   change IsLocalRing.residue D_j.1 (⟨zk C K,hzk_in⟩-algebraMap C D_j.1 z_i)=_
   rw[map_sub];rfl
  have hres_z_prod:IsLocalRing.residue D_j.1 ⟨zk C K-algebraMap C K z_i,
    D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem z_i)⟩ =
    (IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩)^data.n_r *
    IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩:=by
   rw[←map_pow, ←map_mul];congr 1;apply Subtype.ext
   change zk C K-algebraMap C K z_i=data.x_prev.1^data.n_r*data.Φ_r.1
   rw[data.hx_prev];exact data.hΦ_val
  have hyc_ne0:y_z-algebraMap C L c₀≠0:=fun h0=>by
   have h1:(y_z-algebraMap C L c₀)^p=0:=by rw[h0,zero_pow hp.ne_zero]
   rw[←hres_z_pow,hres_z_prod] at h1
   exact mul_ne_zero (pow_ne_zero data.n_r hres_x0) hres_Φ0 h1
  have hord_pow:∀(a:L),a≠0→ ∀n:ℕ,
    CurveRR7000.Place.ord C L v₀ (a^n)=(n:ℤ)*CurveRR7000.Place.ord C L v₀ a:=fun a ha0 n=>by
   induction n with
   | zero=>simp[CurveRR7000.Place.ord_one]
   | succ n ih=>
    rw[pow_succ,CurveRR7000.Place.ord_mul C L v₀ (pow_ne_zero n ha0) ha0,ih,Nat.cast_succ];ring
  have hord_lhs:CurveRR7000.Place.ord C L v₀ ((y_z-algebraMap C L c₀)^p) =
    (p:ℤ)*CurveRR7000.Place.ord C L v₀ (y_z-algebraMap C L c₀):=
   hord_pow _ hyc_ne0 p
  have hord_rhs:CurveRR7000.Place.ord C L v₀ ((IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩)^data.n_r *
    IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩)=(data.n_r:ℤ):=by
   rw[CurveRR7000.Place.ord_mul C L v₀ (pow_ne_zero data.n_r hres_x0) hres_Φ0,
    hord_pow _ hres_x0 data.n_r,hord_x,hord_Φ,mul_one,add_zero]
  have heq_ord:(p:ℤ)*CurveRR7000.Place.ord C L v₀ (y_z-algebraMap C L c₀)=(data.n_r:ℤ):=by
   rw[←hord_lhs, ←hres_z_pow,hres_z_prod,hord_rhs]
  have hdvd:(p:ℤ)∣(data.n_r:ℤ):=⟨_,heq_ord.symm⟩
  have hdvd_nat:p∣data.n_r:=Int.ofNat_dvd.mp hdvd
  exact Nat.not_dvd_of_pos_of_lt data.hn_r_pos hn_r_lt_p hdvd_nat

 obtain⟨w₁,hφ_w₁_ne0,hφ'_w₁_eq0⟩:=
  poly_exists_deriv_root_not_root hp data.hφ_ne0 (data.hφ_deg.trans_lt hn_r_lt_p) hw₀_ne0 data.hφ_zero hφ_w₀

 obtain⟨hQ₁_max,Q₁,hQ₁_loc,hP_le_Q₁⟩:=blowupChart_closedPt_exists S_prev P_prev data.hmax_prev w₁
 have hB_le_Q₁:B≤Q₁.1:=
  hQ₁_loc.symm ▸ @le_locSubalgebra C K _ _ _ B _ hQ₁_max.isPrime
 have hQ₁_E:Q₁.onDiv E_end:=by
  change Q₁.1≤E_end.1
  rw[excDiv_val_eq_excDVR S_prev P_prev data.hmax_prev,hQ₁_loc]
  rintro y ⟨a,s,hs,rfl⟩
  refine⟨a,s,fun hmem=>hs ?_,rfl⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
 have hmaxQ₁:maximalIdeal Q₁.1 =
   Ideal.span ({(⟨data.x_prev.1,hP_le_Q₁ data.x_prev.2⟩:Q₁.1),
    ⟨data.u_prev.1/data.x_prev.1,hB_le_Q₁ wB.2⟩-algebraMap C Q₁.1 w₁}:Set Q₁.1):=by
  have:(Ideal.span ({xB,wB-algebraMap C B w₁}:Set B)).IsPrime:=hQ₁_max.isPrime
  apply le_antisymm
  · intro f hf
    have hf_loc:f.1∈ @locSubalgebra C K _ _ _ B _ hQ₁_max.isPrime:=
     (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) f.1).mp f.2
    obtain⟨a,s,hs,hf_eq⟩:=hf_loc
    have ha_in:a∈Ideal.span ({xB,wB-algebraMap C B w₁}:Set B):=by
     by_contra ha_not
     have hinv_mem:f.1⁻¹∈Q₁.1:=
      (Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) f.1⁻¹).mpr (by rw[hf_eq,inv_div];exact⟨s,a,ha_not,rfl⟩)
     have hunit:IsUnit f:=isUnit_iff_exists_inv.mpr ⟨⟨f.1⁻¹,hinv_mem⟩,Subtype.ext (by
      change f.1*f.1⁻¹=1;rw[hf_eq]
      have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact Ideal.zero_mem _)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact Ideal.zero_mem _)
      exact mul_inv_cancel₀ (div_ne_zero ha0 hs0))⟩
     exact((IsLocalRing.mem_maximalIdeal _).mp hf) hunit
    rw[Ideal.mem_span_pair] at ha_in
    obtain⟨c₁,c₂,hc⟩:=ha_in
    have hc1:c₁.1/s.1∈Q₁.1:=(Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) _).mpr ⟨c₁,s,hs,rfl⟩
    have hc2:c₂.1/s.1∈Q₁.1:=(Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) _).mpr ⟨c₂,s,hs,rfl⟩
    rw[Ideal.mem_span_pair]
    refine⟨⟨c₁.1/s.1,hc1⟩,⟨c₂.1/s.1,hc2⟩,Subtype.ext ?_⟩
    have hcoe:=congr_arg Subtype.val hc
    rw[Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_mul,Subalgebra.coe_sub] at hcoe
    change c₁.1*data.x_prev.1+c₂.1*(data.u_prev.1/data.x_prev.1-algebraMap C K w₁)=a.1 at hcoe
    change (c₁.1/s.1)*data.x_prev.1+(c₂.1/s.1)*(data.u_prev.1/data.x_prev.1-algebraMap C K w₁)=f.1
    rw[hf_eq, ←hcoe];ring
  · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    have hnot_u:∀b:B,b∈Ideal.span ({xB,wB-algebraMap C B w₁}:Set B) →
      (⟨b.1,hB_le_Q₁ b.2⟩:Q₁.1)∈maximalIdeal Q₁.1:=fun b hb=>by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
     obtain⟨inv,hinv⟩:=hu.exists_right_inv
     have hinv_loc:=(Set.ext_iff.mp (congr_arg SetLike.coe hQ₁_loc) inv.1).mp inv.2
     obtain⟨a,s,hs,hinv_eq⟩:=hinv_loc
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact Ideal.zero_mem _)
     have h1:b.1*(a.1/s.1)=1:=by
      have:=congr_arg Subtype.val hinv;rwa[Subalgebra.coe_mul,hinv_eq] at this
     have hs_eq:s=b*a:=Subtype.ext (by rw[Subalgebra.coe_mul];field_simp [hs0] at h1;exact h1.symm)
     exact hs (hs_eq ▸ Ideal.mul_mem_right a _ hb)
    exact⟨hnot_u xB (Ideal.subset_span (Set.mem_insert _ _)),
     hnot_u (wB-algebraMap C B w₁) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
 obtain⟨hB_le_Q₁',hQ₁_ev⟩:=blowupChart_ev_eq_eval data.hmax_prev Q₁ w₁ hP_le_Q₁ (hB_le_Q₁ wB.2) hmaxQ₁

 let ΦQ₁:Q₁.1:=⟨data.Φ_r.1,hB_le_Q₁' data.Φ_r.2⟩
 let ΨB:B:=⟨x0.1^data.r*(derZ C K u0.1)⁻¹/x0.1^data.n_r,data.hDw_Φ_mem⟩
 let ΨQ₁:Q₁.1:=⟨ΨB.1,hB_le_Q₁' ΨB.2⟩
 have hΦQ₁_not_m:ΦQ₁∉maximalIdeal Q₁.1:=fun hm=>
  hφ_w₁_ne0 ((hQ₁_ev data.Φ_r).symm.trans ((ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ΦQ₁).mpr hm))
 have hΨQ₁_m:ΨQ₁∈maximalIdeal Q₁.1:=
  (ProjModel.ClosedPt.ev_eq_zero_iff Q₁ ΨQ₁).mp ((hQ₁_ev ΨB).trans (by rw[data.hDw_Φ_quot];exact hφ'_w₁_eq0))
 have hΨQ₁_ne0:ΨQ₁≠0:=fun h0=>by
  have h1:x0.1^data.r*(derZ C K u0.1)⁻¹/x0.1^data.n_r=0:=congr_arg Subtype.val h0
  exact div_ne_zero (mul_ne_zero (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0))
   (pow_ne_zero data.n_r hx01) h1

 have hφ_der_ne0:φ.derivative≠0:=by
  have hφ_ne0':φ≠0:=data.hφ_ne0
  have hdeg_pos:0<φ.natDegree:=by
   by_contra h0;push Not at h0
   have hdeg0:φ.natDegree=0:=Nat.eq_zero_of_le_zero h0
   have hconst:φ=Polynomial.C (φ.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero hdeg0
   have hc0:φ.coeff 0=0:=by rw[Polynomial.coeff_zero_eq_eval_zero];exact data.hφ_zero
   exact hφ_ne0' (by rw[hconst,hc0,map_zero])
  have hdeg_lt:φ.natDegree<p:=data.hφ_deg.trans_lt hn_r_lt_p
  intro hder0
  have hcoef:=congr_arg (fun q:C[X]=>q.coeff (φ.natDegree-1)) hder0
  rw[Polynomial.coeff_zero,Polynomial.coeff_derivative,Nat.sub_add_cancel hdeg_pos,
   Polynomial.coeff_natDegree] at hcoef
  have hcast:((φ.natDegree-1:ℕ):C)+1=(φ.natDegree:C):=by
   rw[←Nat.cast_add_one,Nat.sub_add_cancel hdeg_pos]
  rw[hcast] at hcoef
  have hnat_ne0:(φ.natDegree:C)≠0:=by
   rw[ne_eq,CharP.cast_eq_zero_iff C p φ.natDegree]
   exact Nat.not_dvd_of_pos_of_lt hdeg_pos hdeg_lt
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hφ_ne0') hnat_ne0 hcoef
 have hΨ_ord_E:S_end.ordVal E_end ΨQ₁.1=0:=by
  have hnn:0≤S_end.ordVal E_end ΨQ₁.1:=
   (dvrOrd_nonneg_iff E_end.1 (fun h=>hΨQ₁_ne0 (Subtype.ext h))).mpr (hQ₁_E ΨQ₁.2)
  by_contra hne0
  have hpos:0<S_end.ordVal E_end ΨQ₁.1:=by omega
  have hΨ_mE:=((dvrOrd_pos_iff E_end.1 (fun h=>hΨQ₁_ne0 (Subtype.ext h))).mp hpos).2
  have hΨ_in_span:ΨB∈Ideal.span ({xB}:Set B):=by
   by_contra hnot
   have hinv_E:ΨB.1⁻¹∈E_end.1:=by
    rw[excDiv_val_eq_excDVR S_prev P_prev data.hmax_prev]
    refine⟨1,ΨB,hnot,by simp[one_div]⟩
   have hu:IsUnit (⟨ΨQ₁.1,hQ₁_E ΨQ₁.2⟩:E_end.1):=
    isUnit_iff_exists_inv.mpr ⟨⟨ΨB.1⁻¹,hinv_E⟩,Subtype.ext (mul_inv_cancel₀ fun h=>hΨQ₁_ne0 (Subtype.ext h))⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hΨ_mE hu
  have h0:blowupChartQuotHom S_prev P_prev data.hmax_prev ΨB=0:=
   RingHom.mem_ker.mp ((blowupChartQuotHom_ker S_prev P_prev data.hmax_prev).symm ▸ hΨ_in_span)
  rw[data.hDw_Φ_quot] at h0;exact hφ_der_ne0 h0

 obtain⟨uΨ,huΨ⟩:=eq_unit_mul_prod_localEq S_end Q₁ hΨQ₁_ne0
 have hex_W:∃W:S_end.toProjModel.PrimeDiv,Q₁.onDiv W∧1≤S_end.ordVal W ΨQ₁.1:=by
  by_contra hnone;push Not at hnone
  rw[show(∏D∈_,localEq S_end Q₁ D^(S_end.ordVal D ΨQ₁.1).toNat)=1 from
   Finset.prod_eq_one fun W hW=>by
    have hQW:=(Finset.mem_filter.mp hW).2
    have hle0:=hnone W hQW
    have htoNat0:(S_end.ordVal W ΨQ₁.1).toNat=0:=by omega
    rw[htoNat0,pow_zero],mul_one] at huΨ
  exact(IsLocalRing.mem_maximalIdeal _).mp hΨQ₁_m (huΨ ▸ uΨ.isUnit)
 obtain⟨W,hQ₁W,hW_Ψ_pos⟩:=hex_W
 have hW_ne_E:W≠E_end:=fun hEq=>by subst hEq;omega

 let xQ₁:Q₁.1:=⟨data.x_prev.1,hP_le_Q₁ data.x_prev.2⟩
 have hxQ₁_ne0:xQ₁≠0:=fun h=>hx01 (data.hx_prev.symm.trans (congr_arg Subtype.val h))
 have hW_x0:S_end.ordVal W x0.1=0:=by
  rw[←data.hx_prev]
  have hnn:0≤S_end.ordVal W xQ₁.1:=(dvrOrd_nonneg_iff W.1 (data.hx_prev.symm ▸ hx01)).mpr (hQ₁W xQ₁.2)
  by_contra hne0
  have hpos:0<S_end.ordVal W xQ₁.1:=by dsimp only[xQ₁] at hnn ⊢;omega
  have hx_in_W:xQ₁∈(maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom:=
   ((dvrOrd_pos_iff W.1 (data.hx_prev.symm ▸ hx01)).mp hpos).2
  have hhtW:=primeDiv_comap_height_one S_end Q₁ W hQ₁W
  have hhtE:=primeDiv_comap_height_one S_end Q₁ E_end hQ₁_E
  have hprime:Prime xQ₁:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmaxQ₁).2.1
  have hsp_prime:(Ideal.span ({xQ₁}:Set Q₁.1)).IsPrime:=(Ideal.span_singleton_prime hxQ₁_ne0).mpr hprime
  have hsp_ne_bot:Ideal.span ({xQ₁}:Set Q₁.1)≠ ⊥ := by rw[ne_eq,Ideal.span_singleton_eq_bot];exact hxQ₁_ne0
  have:=hhtW.1;have:=hhtE.1
  have hW_eq:=LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtW.1.ne_top) hhtW.2.2.1)
   ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_W)
  have hx_in_E:xQ₁∈(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom:=by
   have hord:0<S_end.ordVal E_end data.x_prev.1:=by
    rw[ordVal_excDiv_eq_multAt S_prev P_prev hx_prev0,(param_left_multAt_one data.hmax_prev).2];omega
   exact((dvrOrd_pos_iff E_end.1 (data.hx_prev.symm ▸ hx01)).mp hord).2
  have hE_eq:=LocalSurface2D7000.IsSmoothLocal2D.eq_of_prime_lt_prime hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtE.1.ne_top) hhtE.2.2.1)
   ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_E)
  have hq_eq:(maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom =
    (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom:=hW_eq.symm.trans hE_eq
  have hWE_val:W.1=E_end.1:=by rw[hhtW.2.2.2,hhtE.2.2.2];congr 1
  exact hW_ne_E (Subtype.ext hWE_val)

 have hQ₁_map0:mapClosedPt hdom_end0 Q₁=P0:=by
  rw[mapClosedPt_trans hdom_step data.hdom_prev Q₁,
   mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q₁ hQ₁_E,data.hP_prev_map]
 have hP0_le_W:P0.1≤W.1:=(hQ₁_map0 ▸ mapClosedPt_le hdom_end0 Q₁).trans hQ₁W
 have hP_le_W:P.1≤W.1:=hP0_eq ▸ hP0_le_W
 have hx0_mP0:x0∈maximalIdeal P0.1:=hmax0.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
 have hx0_not_mW:(⟨x0.1,hP0_le_W x0.2⟩:W.1)∉maximalIdeal W.1:=fun hm=>by
  have hpos:0<S_end.ordVal W x0.1:=(dvrOrd_pos_iff W.1 hx01).mpr ⟨hP0_le_W x0.2,hm⟩
  omega
 obtain⟨W0,hW0_val⟩:=exists_primeDiv_eq_of_closedPt_le_dvr S0 P0 W.1 hP0_le_W hx0_mP0 hx0_not_mW
 have hP_x_m:(⟨x0.1,hP0_eq ▸ x0.2⟩:P.1)∈maximalIdeal P.1:=by
  have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq:R₁=R₂)
    (a:K)(ha1:a∈R₁)(ha2:a∈R₂),(⟨a,ha1⟩:R₁)∈maximalIdeal R₁ →
    (⟨a,ha2⟩:R₂)∈maximalIdeal R₂:=by rintro R _ _ _ rfl _ _ _ h;exact h
  exact hgen P0.1 P.1 hP0_eq x0.1 x0.2 (hP0_eq ▸ x0.2) hx0_mP0
 obtain⟨W_S,hWS_val⟩:=exists_primeDiv_eq_of_closedPt_le_dvr S P W.1 hP_le_W hP_x_m hx0_not_mW
 have hP_WS:P.onDiv W_S:=by change P.1≤W_S.1;rw[hWS_val];exact hP_le_W

 have hQ₁_ne_Q₀:Q₁≠Q₀:=fun hEq=>by
  have hΦQ₀_m:ΦQ₀∈maximalIdeal Q₀.1:=(ProjModel.ClosedPt.ev_eq_zero_iff Q₀ ΦQ₀).mp ((hQ₀_ev data.Φ_r).trans hφ_w₀)
  have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq:R₁=R₂)
    (a:K)(ha1:a∈R₁)(ha2:a∈R₂),(⟨a,ha1⟩:R₁)∈maximalIdeal R₁ →
    (⟨a,ha2⟩:R₂)∈maximalIdeal R₂:=by rintro R _ _ _ rfl _ _ _ h;exact h
  exact hΦQ₁_not_m (hgen Q₀.1 Q₁.1 (congr_arg Subtype.val hEq.symm) data.Φ_r.1 ΦQ₀.2 ΦQ₁.2 hΦQ₀_m)
 have hWS_ne_Dj:W_S≠D_j:=fun hEq=>by
  have hQ₁_D:Q₁.onDiv D_end:=by
   change Q₁.1≤D_end.1;rw[hDend_val, ←hEq,hWS_val];exact hQ₁W
  exact hQ₁_ne_Q₀ (hQ₀_uniq_D Q₁ hQ₁_E hQ₁_D)

 have hWS_R_pos:1≤differentDiv S W_S:=by
  rw[←hord_R W_S hP_WS,ordVal_congr_subalg hWS_val]
  have h1:=hW_Ψ_pos
  change 1≤S_end.ordVal W (x0.1^data.r*(derZ C K u0.1)⁻¹/x0.1^data.n_r) at h1
  rw[ordVal_div S_end W (mul_ne_zero (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0)) (pow_ne_zero data.n_r hx01),
   ordVal_mul S_end W (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0),
   ordVal_pow S_end W hx01,ordVal_pow S_end W hx01,hW_x0] at h1
  omega
 have hWS_z_zi:S.ordVal W_S (zk C K-algebraMap C K z_i)=0:=by
  rw[ordVal_congr_subalg hWS_val,data.hΦ_val,
   ordVal_mul S_end W (pow_ne_zero data.n_r hx01) (fun h=>hΦQ₀_ne0 (Subtype.ext h)),
   ordVal_pow S_end W hx01,hW_x0,mul_zero,zero_add]
  have hΦQ₁_unit:IsUnit ΦQ₁:=by by_contra hnu;exact hΦQ₁_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hW_unit:IsUnit (⟨ΦQ₁.1,hQ₁W ΦQ₁.2⟩:W.1):=hΦQ₁_unit.map (Subalgebra.inclusion hQ₁W).toRingHom
  have hnn:0≤S_end.ordVal W ΦQ₁.1:=(dvrOrd_nonneg_iff W.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mpr (hQ₁W ΦQ₁.2)
  by_contra hne0
  have hpos:0<S_end.ordVal W ΦQ₁.1:=by dsimp only[ΦQ₁,ΦQ₀] at hnn hne0 ⊢;omega
  exact(IsLocalRing.mem_maximalIdeal _).mp ((dvrOrd_pos_iff W.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mp hpos).2 hW_unit
 have hWS_B_pos:0< inter S (poleDivZ S) (Finsupp.single W_S 1):=by
  have hnn:0≤ inter S (poleDivZ S) (Finsupp.single W_S 1):=by
   rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W_S
  by_contra hle;push Not at hle
  have hB0:inter S (poleDiv S (zk C K)) (Finsupp.single W_S 1)=0:=by rw[poleDiv_z0_eq S];omega
  have hzk_mP0:(⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1)∈maximalIdeal P0.1:=by
   have hu_m:u0∈maximalIdeal P0.1:=hmax0.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   have heq:(⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1)=u0*g0:=Subtype.ext hzk_eq
   rw[heq];exact(maximalIdeal P0.1).mul_mem_right g0 hu_m
  rcases (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ W_S).mpr hB0 with hneg | ⟨c,hc_pos⟩
  ·
   have hzk_in:zk C K∈W_S.1:=by
    have h1:zk C K=(zk C K-algebraMap C K z_i)+algebraMap C K z_i:=by ring
    rw[h1];exact W_S.1.add_mem (hWS_val.symm ▸ hP0_le_W (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2)) (W_S.1.algebraMap_mem z_i)
   have hzk_nn:0≤S.ordVal W_S (zk C K):=(dvrOrd_nonneg_iff W_S.1 zk_ne_zero).mpr hzk_in
   omega
  · by_cases hcz:c=z_i
    · subst hcz;omega
    ·
     have hzc_u:IsUnit (algebraMap C P0.1 (z_i-c)):=(IsUnit.mk0 _ (sub_ne_zero.mpr (Ne.symm hcz))).map _
     have hnot_m:(⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1) +
       algebraMap C P0.1 (z_i-c)∉maximalIdeal P0.1:=fun hm=>by
      have h1:=(maximalIdeal P0.1).sub_mem hm hzk_mP0
      rw[add_sub_cancel_left] at h1
      exact(IsLocalRing.mem_maximalIdeal _).mp h1 hzc_u
     have huP0:IsUnit ((⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1) +
       algebraMap C P0.1 (z_i-c)):=by
      by_contra hnu;exact hnot_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
     have hmem_P0:zk C K-algebraMap C K c∈P0.1:=by
      have heq:zk C K-algebraMap C K c=(zk C K-algebraMap C K z_i)+algebraMap C K (z_i-c):=by
       rw[map_sub];ring
      rw[heq]
      exact P0.1.add_mem (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2) (P0.1.algebraMap_mem (z_i-c))
     have huWS:IsUnit (⟨zk C K-algebraMap C K c,(hWS_val.symm ▸ hP0_le_W) hmem_P0⟩:W_S.1):=by
      have h:=huP0.map (Subalgebra.inclusion (hWS_val.symm ▸ hP0_le_W)).toRingHom
      convert h using 1;apply Subtype.ext
      change zk C K-algebraMap C K c=(zk C K-algebraMap C K z_i)+algebraMap C K (z_i-c)
      rw[map_sub];ring
     exact(IsLocalRing.mem_maximalIdeal _).mp
      ((dvrOrd_pos_iff W_S.1 (zk_sub_const_ne_zero c)).mp hc_pos).2 huWS
 have hWS_mem:W_S∈(horizDifferent S).support.erase D_j:=
  Finset.mem_erase.mpr ⟨hWS_ne_Dj,Finsupp.mem_support_iff.mpr (by
   rw[horizDifferent_apply,ite_eq_left hWS_B_pos];omega)⟩

 have hW0_ne_D0:W0≠D0:=fun hEq=>hWS_ne_Dj (Subtype.ext (by
  rw[hWS_val, ←hW0_val,hEq];exact strictTransform_val S0 S hdom0 D_j))
 have hW_tr:strictTransform S_end S0 hdom_end0 W0=W:=
  Subtype.ext ((strictTransform_val S_end S0 hdom_end0 W0).trans hW0_val)
 have hge:=data.hW_inter_ge W0 hW0_ne_D0 ⟨Q₁,hQ₁_E,hW_tr.symm ▸ hQ₁W⟩
 refine⟨W_S,hWS_mem, ?_⟩
 have hL:localInter S0 P0 D0 C0=localInter S P D_j C_i:=
  localInter_congr_subalg hP0_eq (strictTransform_val S0 S hdom0 D_j) (strictTransform_val S0 S hdom0 C_i)
 have hR:localInter S0 P0 W0 D0=localInter S P W_S D_j:=
  localInter_congr_subalg hP0_eq (hW0_val.trans hWS_val.symm) (strictTransform_val S0 S hdom0 D_j)
 dsimp only[D0,C0] at hL hR;omega
lemma insep_case2a_tang_place{S S0:SmoothProjSurface C K}
  (hdom0:Dominates S0.toProjModel S.toProjModel)
  (hnoZ0:NoBasePt S0 (zk C K))
  {D_j C_i:S.toProjModel.PrimeDiv}
  (hDj_Xhoriz:S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
   have:=hDj_Xhoriz.1;unfold SmoothProjSurface.ordVal at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
  {P:S.toProjModel.ClosedPt}{P0:S0.toProjModel.ClosedPt}
  (hP0_map:mapClosedPt hdom0 P0=P)
  {z_i:C}{x0 u0 g0:P0.1}
  (hx0_form:(∃c:C,x0.1=Xk C K-algebraMap C K c)∨x0.1=(Xk C K)⁻¹)
  (data:BlowupChainData S0 (strictTransform S0 S hdom0 D_j) (strictTransform S0 S hdom0 C_i) P0 z_i x0 u0 g0)
  (hm1:multAt data.P_prev.1 (localEq data.S_prev data.P_prev
   (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j)))=1)
  (Q₀:(blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt)
  (hQ₀_E:Q₀.onDiv (excDiv data.S_prev data.P_prev))
  (hQ₀_D:Q₀.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
   (blowupPoint_dominates data.S_prev data.P_prev)
   (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))))
  (hQ₀_uniq_D:∀Q:(blowupPoint data.S_prev data.P_prev).toProjModel.ClosedPt,
   Q.onDiv (excDiv data.S_prev data.P_prev) →
   Q.onDiv (strictTransform (blowupPoint data.S_prev data.P_prev) data.S_prev
    (blowupPoint_dominates data.S_prev data.P_prev)
    (strictTransform data.S_prev S0 data.hdom_prev (strictTransform S0 S hdom0 D_j))) →
   Q=Q₀)
  (hPQ₀:data.P_prev.1≤Q₀.1)(htQ₀:data.x_prev.1/data.u_prev.1∈Q₀.1)
  (hmaxQ₀:maximalIdeal Q₀.1 =
   Ideal.span ({(⟨data.u_prev.1,hPQ₀ data.u_prev.2⟩:Q₀.1),
    ⟨data.x_prev.1/data.u_prev.1,htQ₀⟩}:Set Q₀.1)):
  let D0:=strictTransform S0 S hdom0 D_j
  let D_prev:=strictTransform data.S_prev S0 data.hdom_prev D0
  letI:Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1):=(ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
  letI:IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hXbar_nc).commutes c).symm
  letI:Algebra C[X] (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  letI:IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
   rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  letI:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
   rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
    ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin_X
  letI:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep_X
  2≤LocalSurface2D7000.localInterLength data.P_prev.1 data.x_prev (localEq data.S_prev data.P_prev D_prev) ∧
  ∃(hPD:P.onDiv D_j) (v:CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1)),
   DominatesClosedPt D_j P hPD v ∧
   1≤CurveRR7000.diffDiv C (IsLocalRing.ResidueField D_j.1) v:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 let D0:=strictTransform S0 S hdom0 D_j
 let S_prev:=data.S_prev
 let P_prev:=data.P_prev
 let S_end:=blowupPoint S_prev P_prev
 let hdom_step:=blowupPoint_dominates S_prev P_prev
 let hdom_prevS:Dominates S_prev.toProjModel S.toProjModel:=data.hdom_prev.trans hdom0
 let D_prev:=strictTransform S_prev S0 data.hdom_prev D0
 let D_end:=strictTransform S_end S_prev hdom_step D_prev
 let E_end:=excDiv S_prev P_prev
 have hDprev_trS:D_prev=strictTransform S_prev S hdom_prevS D_j:=
  strictTransform_trans S_prev S0 S data.hdom_prev hdom0 D_j
 have hDprev_val:D_prev.1=D_j.1:=(strictTransform_val S_prev S0 data.hdom_prev D0).trans (strictTransform_val S0 S hdom0 D_j)
 have hx_ne0:data.x_prev≠0:=(IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1
 have hx1:data.x_prev.1≠0:=fun h=>hx_ne0 (Subtype.ext h)
 have hu_ne0:data.u_prev≠0:=
  (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rw[data.hmax_prev,Set.pair_comm])).1
 have hu1:data.u_prev.1≠0:=fun h=>hu_ne0 (Subtype.ext h)
 have hx_ordD:S_prev.ordVal D_prev data.x_prev.1=0:=by
  rw[ordVal_congr_subalg hDprev_val,data.hx_prev]
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · rw[hc];exact hDj_Xhoriz.2 c
  · rw[hinv,ordVal_inv S D_j Xk_ne_zero,hDj_Xhoriz.1,neg_zero]

 have htang:2≤LocalSurface2D7000.localInterLength P_prev.1 data.x_prev (localEq S_prev P_prev D_prev):=by
  have hblow:=sum_localInterLength_blowupPoint S_prev P_prev D_prev data.hP_prev_D hx_ne0 hx_ordD
  dsimp only at hblow
  let overD:=(finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).toFinset
  have hQ₀_mem:Q₀∈overD:=
   (finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mpr ⟨hQ₀_D,hQ₀_E⟩
  have hsum_one: ∑Q∈overD.attach,
    (LocalSurface2D7000.localInterLength Q.1.1
     ⟨data.x_prev.1,(mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q.1
      ((finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mp Q.2).2 ▸
       mapClosedPt_le hdom_step Q.1) data.x_prev.2⟩
     (localEq S_end Q.1 D_end):ℤ) =
    (LocalSurface2D7000.localInterLength Q₀.1 ⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩
     (localEq S_end Q₀ D_end):ℤ):=by
   rw[Finset.sum_eq_single ⟨Q₀,hQ₀_mem⟩]
   · intro Q _ hQne
     exfalso;apply hQne;apply Subtype.ext
     have hmem:=(finite_common_closedPt S_end (strictTransform_ne_excDiv S_prev P_prev D_prev)).mem_toFinset.mp Q.2
     exact hQ₀_uniq_D Q.1 hmem.2 hmem.1
   · intro hnot;exact absurd (Finset.mem_attach overD ⟨Q₀,hQ₀_mem⟩) hnot
  rw[hsum_one] at hblow
  let uQ₀:Q₀.1:=⟨data.u_prev.1,hPQ₀ data.u_prev.2⟩
  let tQ₀:Q₀.1:=⟨data.x_prev.1/data.u_prev.1,htQ₀⟩
  have hmul:(⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩:Q₀.1)=uQ₀*tQ₀:=
   Subtype.ext (by change data.x_prev.1=data.u_prev.1*(data.x_prev.1/data.u_prev.1);rw[mul_div_cancel₀ _ hu1])
  have huQ₀_ne0:uQ₀≠0:=fun h=>hu1 (congr_arg Subtype.val h)
  have htQ₀_ne0:tQ₀≠0:=fun h=>div_ne_zero hx1 hu1 (congr_arg Subtype.val h)
  have hord_x_end:S_end.ordVal D_end data.x_prev.1=0:=by
   rw[ordVal_congr_subalg (strictTransform_val S_end S_prev hdom_step D_prev)];exact hx_ordD
  have hord_sum:S_end.ordVal D_end uQ₀.1+S_end.ordVal D_end tQ₀.1=0:=by
   rw[←ordVal_mul S_end D_end hu1 (div_ne_zero hx1 hu1),mul_div_cancel₀ _ hu1];exact hord_x_end
  have hord_u_nn:0≤S_end.ordVal D_end uQ₀.1:=(dvrOrd_nonneg_iff D_end.1 hu1).mpr (hQ₀_D uQ₀.2)
  have hord_t_nn:0≤S_end.ordVal D_end tQ₀.1:=(dvrOrd_nonneg_iff D_end.1 (div_ne_zero hx1 hu1)).mpr (hQ₀_D tQ₀.2)
  have hord_u0:S_end.ordVal D_end uQ₀.1=0:=by omega
  have hord_t0:S_end.ordVal D_end tQ₀.1=0:=by omega
  have hcop_u:=coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D huQ₀_ne0 hord_u0
  have hcop_t:=coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D htQ₀_ne0 hord_t0
  have hlen_pos:∀a:Q₀.1,a≠0→a∈maximalIdeal Q₀.1→ S_end.ordVal D_end a.1=0 →
    1≤LocalSurface2D7000.localInterLength Q₀.1 a (localEq S_end Q₀ D_end):=fun a ha0 ham haord=>by
   have hcop:=coprime_localEq_of_ordVal_zero S_end D_end hQ₀_D ha0 haord
   have hI_le:Ideal.span ({a,localEq S_end Q₀ D_end}:Set Q₀.1)≤ maximalIdeal Q₀.1:=by
    rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact⟨ham,IsLocalRing.le_maximalIdeal
     (localEq_span_of_onDiv S_end Q₀ D_end hQ₀_D ▸ (primeDiv_comap_height_one S_end Q₀ D_end hQ₀_D).1).ne_top
     (Ideal.subset_span rfl)⟩
   have hne_top:Ideal.span ({a,localEq S_end Q₀ D_end}:Set Q₀.1)≠ ⊤ := fun htop=>
    (IsLocalRing.maximalIdeal.isMaximal Q₀.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
   have hlen_ne:=LocalSurface2D7000.length_quotient_span_pair_ne_top ha0 hcop
   have hne0:Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a,localEq S_end Q₀ D_end}:Set Q₀.1))≠0:=
    ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
   have htoNat:(Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a,localEq S_end Q₀ D_end}:Set Q₀.1))).toNat≠0:=
    fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
   unfold LocalSurface2D7000.localInterLength;omega
  have hu_pos:=hlen_pos uQ₀ huQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) hord_u0
  have ht_pos:=hlen_pos tQ₀ htQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hord_t0
  have hmul_len:LocalSurface2D7000.localInterLength Q₀.1 ⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩ (localEq S_end Q₀ D_end) =
    LocalSurface2D7000.localInterLength Q₀.1 uQ₀ (localEq S_end Q₀ D_end) +
    LocalSurface2D7000.localInterLength Q₀.1 tQ₀ (localEq S_end Q₀ D_end):=by
   rw[hmul]
   exact LocalSurface2D7000.localInterLength_mul_left huQ₀_ne0 htQ₀_ne0 (localEq_ne_zero S_end Q₀ D_end) hcop_u hcop_t
  rw[hmul_len] at hblow;omega

 have hnoZ_prev:NoBasePt S_prev (zk C K):=noBasePt_of_dominates data.hdom_prev hnoZ0
 obtain⟨v,hv_dom,hv_ord⟩:=place_of_smooth_pt_dominating hdom_prevS D_j hnoZ_prev P_prev
  (hDprev_trS ▸ data.hP_prev_D) (by rwa[←hDprev_trS])
 have hmapP:mapClosedPt hdom_prevS P_prev=P:=by
  rw[mapClosedPt_trans data.hdom_prev hdom0 P_prev,data.hP_prev_map,hP0_map]
 have hPD:P.onDiv D_j:=hmapP ▸ ((mapClosedPt_le hdom_prevS P_prev).trans (hDprev_val ▸ data.hP_prev_D))
 have hv_dom_P:DominatesClosedPt D_j P hPD v:=by cases hmapP;exact hv_dom
 have hord_x_ge2:(2:ℤ)≤CurveRR7000.Place.ord C L v
   (IsLocalRing.residue D_j.1 ⟨data.x_prev.1,hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩):=by
  have hloc_Dprev:localEq S_prev P_prev (strictTransform S_prev S hdom_prevS D_j)=localEq S_prev P_prev D_prev:=by
   rw[hDprev_trS]
  have h:=hv_ord data.x_prev hx_ne0 (by rwa[←hDprev_trS])
  rw[hloc_Dprev] at h;rw[h];exact_mod_cast htang
 have hX_in:Xk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
  have:=hDj_Xhoriz.1;unfold SmoothProjSurface.ordVal at this;omega)
 have hdiff_ge1:1≤CurveRR7000.diffDiv C L v:=by
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · have hres_eq:IsLocalRing.residue D_j.1 ⟨data.x_prev.1,hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩ =
      algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c:=by
     have h1:algebraMap (RatFunc C) L RatFunc.X=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩:=
      ratFuncHomOfTrans_X hXbar_nc
     rw[h1]
     change IsLocalRing.residue D_j.1 ⟨data.x_prev.1,_⟩=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩ -
      IsLocalRing.residue D_j.1 (algebraMap C D_j.1 c)
     rw[←map_sub];congr 1;apply Subtype.ext;exact data.hx_prev.trans hc
    rw[hres_eq] at hord_x_ge2
    have h1:=(diffDiv_ge_ord_sub_one (C:=C) (L:=L) v).1 c (by omega)
    omega
  · have hres_eq:IsLocalRing.residue D_j.1 ⟨data.x_prev.1,hDprev_val ▸ data.hP_prev_D data.x_prev.2⟩ =
      algebraMap (RatFunc C) L RatFunc.X⁻¹:=by
     rw[map_inv₀]
     have h1:algebraMap (RatFunc C) L RatFunc.X=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩:=
      ratFuncHomOfTrans_X hXbar_nc
     rw[h1]
     apply eq_inv_of_mul_eq_one_left
     rw[←map_mul];trans IsLocalRing.residue D_j.1 1
     · congr 1;apply Subtype.ext;change data.x_prev.1*Xk C K=1
       rw[data.hx_prev,hinv,inv_mul_cancel₀ Xk_ne_zero]
     · exact map_one _
    rw[hres_eq] at hord_x_ge2
    have h1:=(diffDiv_ge_ord_sub_one (C:=C) (L:=L) v).2 (by omega)
    omega
 exact⟨htang,hPD,v,hv_dom_P,hdiff_ge1⟩
private lemma insep_step_at_pt{S S0:SmoothProjSurface C K}
  (hdom0:Dominates S0.toProjModel S.toProjModel)
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (hnoZ0:NoBasePt S0 (zk C K))
  {D_j:S.toProjModel.PrimeDiv}
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
   have:=hDj_Xhoriz.1;unfold SmoothProjSurface.ordVal at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩)
  {z_i:C}{C_i:S.toProjModel.PrimeDiv}(hDC:D_j≠C_i)
  (hG:IsRatLiftGraph S z_i C_i)(hunr:IsUnramifiedShift S z_i)
  (hnonexc:inter S (redHorizDifferent S) (Finsupp.single C_i 1) +
   inter S (differentDiv S) (Finsupp.single C_i 1)<(p:ℤ))
  (hDj_supp:D_j∈(horizDifferent S).support)
  {P:S.toProjModel.ClosedPt}(hPD:P.onDiv D_j)(hPC:P.onDiv C_i)
  {P0:S0.toProjModel.ClosedPt}(hP0_eq:P0.1=P.1)(hP0_map:mapClosedPt hdom0 P0=P):
  letI:Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1):=(ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
  letI:IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hXbar_nc).commutes c).symm
  letI:Algebra C[X] (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  letI:IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
   rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
  letI:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
   rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
    ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin_X
  letI:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep_X
  ∃(S1:SmoothProjSurface C K) (hdom10:Dominates S1.toProjModel S0.toProjModel),
   let D0:=strictTransform S0 S hdom0 D_j
   let D1:=strictTransform S1 S0 hdom10 D0
   (∀Q:S0.toProjModel.ClosedPt,Q≠P0 →
    ∃Q1:S1.toProjModel.ClosedPt,Q1.1=Q.1∧mapClosedPt hdom10 Q1=Q) ∧
   (inter S1 (canonicalDiv S1+Finsupp.single D1 1) (Finsupp.single D1 1) ≤
    inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1)) ∧
   (((localInter S P D_j C_i:ℤ) ≤
     inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
     inter S1 (canonicalDiv S1+Finsupp.single D1 1) (Finsupp.single D1 1) +
     ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ)) ∨
    ∃v:CurveRR7000.Place C (IsLocalRing.ResidueField D_j.1),
     DominatesClosedPt D_j P hPD v ∧
     (localInter S P D_j C_i:ℤ) ≤
      inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S1 (canonicalDiv S1+Finsupp.single D1 1) (Finsupp.single D1 1) +
      CurveRR7000.diffDiv C (IsLocalRing.ResidueField D_j.1) v):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 let D0:=strictTransform S0 S hdom0 D_j
 let C0:=strictTransform S0 S hdom0 C_i
 have hDC0:D0≠C0:=fun h=>hDC (strictTransform_injective S0 S hdom0 h)
 have hP0D:P0.onDiv D0:=by change P0.1≤D0.1;rw[hP0_eq,strictTransform_val S0 S hdom0 D_j];exact hPD
 have hP0C:P0.onDiv C0:=by change P0.1≤C0.1;rw[hP0_eq,strictTransform_val S0 S hdom0 C_i];exact hPC

 obtain⟨xS,hxS_form,hmaxS⟩:=ratLiftGraph_local_x_param hnoX hG P hPC
 have hRC0:differentDiv S C_i=0:=isUnramifiedShift_differentDiv_zero hG hunr
 obtain⟨_,hderZ_u_ne0,_,hord_R,gS,hzkS,_,_,hlen_g_le⟩:=
  ratLiftGraph_unramified_local_eq hnoZ hG hRC0 P hPC hxS_form hmaxS
 let uS:P.1:=localEq S P C_i
 have hderZ_x:derZ C K xS.1=0:=by
  rcases hxS_form with ⟨c,hc⟩ | hinv
  · rw[hc,map_sub,derZ_X0,Derivation.map_algebraMap,sub_self]
  · rw[hinv,Derivation.leibniz_inv,derZ_X0,smul_zero]
 have hjac_S:=jac_params_ne_zero_and_div_mem S P hmaxS
 have hderX_x_ne0:derX C K xS.1≠0:=fun h0=>by
  have h1:jac (C:=C) uS.1 xS.1=0:=by unfold jac;rw[hderZ_x,h0];ring
  exact hjac_S.1 h1
 have hDuS_mem:∀a:P.1,derZ C K a.1/derZ C K uS.1∈P.1:=fun a=>by
  have heq:derZ C K a.1/derZ C K uS.1=jac (C:=C) a.1 xS.1/jac (C:=C) uS.1 xS.1:=by
   unfold jac;rw[hderZ_x];simp only[mul_zero,zero_sub]
   field_simp [hderZ_u_ne0,hderX_x_ne0]
  rw[heq];exact hjac_S.2 a xS
 let x0:P0.1:=⟨xS.1,hP0_eq.symm ▸ xS.2⟩
 let u0:P0.1:=⟨uS.1,hP0_eq.symm ▸ uS.2⟩
 let g0:P0.1:=⟨gS.1,hP0_eq.symm ▸ gS.2⟩
 have hmax0:maximalIdeal P0.1=Ideal.span ({x0,u0}:Set P0.1):=by
  have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq:R₁=R₂)
    (a b:K)(ha1:a∈R₁)(hb1:b∈R₁)(ha2:a∈R₂)(hb2:b∈R₂),
    maximalIdeal R₁=Ideal.span ({(⟨b,hb1⟩:R₁),⟨a,ha1⟩}:Set R₁) →
    maximalIdeal R₂=Ideal.span ({(⟨a,ha2⟩:R₂),⟨b,hb2⟩}:Set R₂):=by
   rintro R _ _ _ rfl _ _ _ _ _ _ h;rwa[Set.pair_comm] at h
  exact hgen P.1 P0.1 hP0_eq.symm xS.1 uS.1 xS.2 uS.2 x0.2 u0.2 hmaxS
 have hC0_eq:(maximalIdeal C0.1).comap (Subalgebra.inclusion hP0C).toRingHom=Ideal.span ({u0}:Set P0.1):=by
  have h1:=localEq_span_of_onDiv S P C_i hPC
  have hgen:∀(R₁ R₂ D₁ D₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] [IsLocalRing D₁] [IsLocalRing D₂]
    (hR:R₁=R₂)(hD:D₁=D₂)(h1:R₁≤D₁)(h2:R₂≤D₂)(u:K)(hu1:u∈R₁)(hu2:u∈R₂),
    (maximalIdeal D₁).comap (Subalgebra.inclusion h1).toRingHom=Ideal.span ({(⟨u,hu1⟩:R₁)}:Set R₁) →
    (maximalIdeal D₂).comap (Subalgebra.inclusion h2).toRingHom=Ideal.span ({(⟨u,hu2⟩:R₂)}:Set R₂):=by
   rintro R _ D _ _ _ _ _ rfl rfl _ _ _ _ _ h;exact h
  exact hgen P.1 P0.1 C_i.1 C0.1 hP0_eq.symm (strictTransform_val S0 S hdom0 C_i).symm hPC hP0C uS.1 uS.2 u0.2 h1
 have hg0_ord:S0.ordVal C0 g0.1=0:=by
  rw[ordVal_congr_subalg (strictTransform_val S0 S hdom0 C_i)]
  have hord_z1:S.ordVal C_i (zk C K-algebraMap C K z_i)=1:=
   (ratLiftGraph_unramified_local_eq hnoZ hG hRC0 P hPC hxS_form hmaxS).1
  have hord_u1:S.ordVal C_i uS.1=1:=ordVal_localEq_self S P C_i hPC
  have hu1:uS.1≠0:=fun h=>localEq_ne_zero S P C_i (Subtype.ext h)
  have hg1:gS.1≠0:=fun h=>zk_sub_const_ne_zero z_i (by rw[hzkS,h,mul_zero])
  have hmul:=ordVal_mul S C_i hu1 hg1
  rw[←hzkS,hord_z1,hord_u1] at hmul;change S.ordVal C_i gS.1=0;omega
 have hDu0_mem:∀a:P0.1,derZ C K a.1/derZ C K u0.1∈P0.1:=fun a=>
  (Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) _).mpr
   (hDuS_mem ⟨a.1,(Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) a.1).mp a.2⟩)

 obtain⟨data⟩:=exists_blowup_chain_along_ratLiftGraph S0 hDC0 P0 hP0D hP0C hmax0 hC0_eq hzkS hg0_ord
  hderZ_x hderZ_u_ne0 hDu0_mem
 let S_prev:=data.S_prev
 let P_prev:=data.P_prev
 let S_end:=blowupPoint S_prev P_prev
 let hdom_step:=blowupPoint_dominates S_prev P_prev
 let hdom_end0:Dominates S_end.toProjModel S0.toProjModel:=hdom_step.trans data.hdom_prev
 let D_prev:=strictTransform S_prev S0 data.hdom_prev D0
 let D_end:=strictTransform S_end S_prev hdom_step D_prev
 let E_end:=excDiv S_prev P_prev
 have hDend_tr0:D_end=strictTransform S_end S0 hdom_end0 D0:=
  strictTransform_trans S_end S_prev S0 hdom_step data.hdom_prev D0
 have hloc_P_eq:localInter S0 P0 D0 C0=localInter S P D_j C_i:=
  localInter_congr_subalg hP0_eq (strictTransform_val S0 S hdom0 D_j) (strictTransform_val S0 S hdom0 C_i)

 have hn_r_lt_p:data.n_r<p:=by
  have hlen_g0:LocalSurface2D7000.localInterLength P0.1 g0 u0=LocalSurface2D7000.localInterLength P.1 gS uS:=by
   have hgen:∀(R₁ R₂:Subalgebra C K) (hEq:R₁=R₂) (a b:K) (ha1:a∈R₁) (hb1:b∈R₁)
     (ha2:a∈R₂)(hb2:b∈R₂),
     LocalSurface2D7000.localInterLength R₁ ⟨a,ha1⟩ ⟨b,hb1⟩ =
     LocalSurface2D7000.localInterLength R₂ ⟨a,ha2⟩ ⟨b,hb2⟩:=by rintro R _ rfl _ _ _ _ _ _;rfl
   exact hgen P0.1 P.1 hP0_eq gS.1 uS.1 g0.2 u0.2 gS.2 uS.2
  have hDC_le_D:(localInter S P D_j C_i:ℤ)≤ inter S (redHorizDifferent S) (Finsupp.single C_i 1):=by
   have hloc_le:(localInter S P D_j C_i:ℤ)≤ inter S (Finsupp.single D_j 1) (Finsupp.single C_i 1):=by
    rw[inter_single_single,one_mul,one_mul,primeInter_of_ne S hDC]
    unfold primeInterDistinct;rw[dite_eq_right hDC,Nat.cast_sum]
    exact_mod_cast Finset.single_le_sum (f:=fun Q=>localInter S Q D_j C_i)
     (fun _ _=>Nat.zero_le _) ((finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD,hPC⟩)
   have hrem_nn:0≤redHorizDifferent S-Finsupp.single D_j 1:=fun W=>by
    rw[Finsupp.zero_apply,Finsupp.sub_apply,redHorizDifferent_apply]
    by_cases hW:W=D_j
    · subst hW;rw[ite_eq_left hDj_supp,Finsupp.single_eq_same];omega
    · rw[Finsupp.single_eq_of_ne hW];split_ifs<;>omega
   have hdisj:Disjoint (redHorizDifferent S-Finsupp.single D_j 1).support (Finsupp.single C_i (1:ℤ)).support:=by
    rw[Finset.disjoint_right];intro W hW hmem
    have hW_eq:W=C_i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
    subst hW_eq
    have hne:=Finsupp.mem_support_iff.mp hmem
    rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hDC.symm,sub_zero,redHorizDifferent_apply,
     ite_eq_right] at hne
    · exact hne rfl
    · intro hC_supp
      have hneC:=Finsupp.mem_support_iff.mp hC_supp
      rw[horizDifferent_apply,ratLiftGraph_inter_B_eq_zero hnoZ hG,ite_eq_right (by omega)] at hneC
      exact hneC rfl
   have hrem_inter:=inter_nonneg_of_effective_disjoint hrem_nn (Finsupp.single_nonneg.mpr (by omega)) hdisj
   rw[map_sub,LinearMap.sub_apply] at hrem_inter;omega
  have hnr_le:=data.hn_r_le
  dsimp only[uS] at hlen_g0
  omega

 let m_prev:=multAt P_prev.1 (localEq S_prev P_prev D_prev)
 have hm_pos:1≤ m_prev:=
  (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S_prev P_prev D_prev)).mpr
   (IsLocalRing.le_maximalIdeal
    (localEq_span_of_onDiv S_prev P_prev D_prev data.hP_prev_D ▸
     (primeDiv_comap_height_one S_prev P_prev D_prev data.hP_prev_D).1).ne_top
    (Ideal.subset_span rfl))
 by_cases hm2:2≤ m_prev
 ·
  have hdrop:=data.hdrop_ge_all_of_m2 hm2
  have hsum_nn:(0:ℤ)≤ ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ):=
   Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
  refine⟨S_end,hdom_end0,data.hiso_off_P0, ?_,Or.inl ?_⟩
  · rw[←hDend_tr0];dsimp only[D0,D_prev,D_end,S_end,S_prev,P_prev,hdom_step] at hdrop ⊢;omega
  · rw[←hDend_tr0];dsimp only[D0,D_prev,D_end,S_end,S_prev,P_prev,hdom_step] at hdrop hloc_P_eq ⊢;omega
 ·
  have hm1:m_prev=1:=by omega
  have hED_inter:inter S_end (Finsupp.single E_end 1) (Finsupp.single D_end 1)=1:=by
   have hpb:=blowupPoint_pullback_prime S_prev P_prev D_prev
   have hDeq:Finsupp.single D_end 1=pullbackDiv S_end S_prev (Finsupp.single D_prev 1) -
     (m_prev:ℤ)•Finsupp.single E_end 1:=by rw[hpb];abel
   rw[hDeq,map_sub,map_smul,inter_comm S_end (Finsupp.single E_end 1),
    inter_pullback_excDiv S_prev P_prev,inter_excDiv_self S_prev P_prev,hm1]
   simp
  have hED_ne:E_end≠D_end:=(strictTransform_ne_excDiv S_prev P_prev D_prev).symm
  let comm:=(finite_common_closedPt S_end hED_ne).toFinset
  have hsum_comm:(∑Q∈comm,localInter S_end Q E_end D_end:ℤ)=1:=by
   have h1:=hED_inter
   rw[inter_single_single,one_mul,one_mul,primeInter_of_ne S_end hED_ne] at h1
   unfold primeInterDistinct at h1;rw[dite_eq_right hED_ne,Nat.cast_sum] at h1;exact h1
  have hcomm_pos:∀Q∈comm,(1:ℤ)≤(localInter S_end Q E_end D_end:ℤ):=fun Q hQ=>by
   have h:=(localInter_pos_iff S_end Q hED_ne).mpr ((finite_common_closedPt S_end hED_ne).mem_toFinset.mp hQ)
   omega
  have hcomm_card:comm.card=1:=by
   have hle:(comm.card:ℤ)≤1:=by
    calc (comm.card:ℤ)= ∑_∈comm,(1:ℤ):=by simp
     _≤ ∑Q∈comm,(localInter S_end Q E_end D_end:ℤ):=Finset.sum_le_sum hcomm_pos
     _=1:=hsum_comm
   have hne:comm.Nonempty:=by
    by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.sum_empty] at hsum_comm
    exact zero_ne_one hsum_comm
   have hge:=Finset.one_le_card.mpr hne;omega
  obtain⟨Q₀,hcomm_eq⟩:=Finset.card_eq_one.mp hcomm_card
  have hQ₀_mem:Q₀∈comm:=hcomm_eq.symm ▸ Finset.mem_singleton_self Q₀
  obtain⟨hQ₀_E,hQ₀_D⟩:=(finite_common_closedPt S_end hED_ne).mem_toFinset.mp hQ₀_mem
  have hQ₀_uniq:∀Q:S_end.toProjModel.ClosedPt,Q.onDiv E_end→Q.onDiv D_end→Q=Q₀:=fun Q hQE hQD=>
   Finset.mem_singleton.mp (hcomm_eq ▸ (finite_common_closedPt S_end hED_ne).mem_toFinset.mpr ⟨hQE,hQD⟩)
  have hQ₀_inter1:localInter S_end Q₀ E_end D_end=1:=by
   rw[hcomm_eq,Finset.sum_singleton] at hsum_comm;omega

  have hQ₀_map:mapClosedPt hdom_step Q₀=P_prev:=mapClosedPt_eq_of_onDiv_excDiv S_prev P_prev Q₀ hQ₀_E
  rcases blowupPoint_closedPt_over_params S_prev P_prev data.hmax_prev Q₀ hQ₀_map with
   ⟨w₀,hPQ₀,htQ₀,hmaxQ₀⟩ | ⟨c,hPQ₀,htQ₀,hmaxQ₀⟩
  ·
   obtain⟨W_S,hWS_mem,hWS_ge⟩:=
    insep_case2b_other_branch hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
     hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
     hPQ₀ htQ₀ hmaxQ₀
   have hdom_r:=Dominates.refl S0.toProjModel
   have hD0_st:strictTransform S0 S0 hdom_r D0=D0:=Subtype.ext (strictTransform_val S0 S0 hdom_r D0)
   refine⟨S0,hdom_r,fun Q _=>⟨Q,rfl,mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
    by rw[hD0_st],Or.inl ?_⟩
   rw[hD0_st,sub_self,zero_add]
   have hle_sum:(localInter S P W_S D_j:ℤ) ≤
     ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ):=
    Finset.single_le_sum (f:=fun W=>(localInter S P W D_j:ℤ)) (fun _ _=>Nat.cast_nonneg _) hWS_mem
   omega
  ·
   by_cases hc0:c=0
   ·
    subst hc0
    rw[map_zero,sub_zero] at hmaxQ₀
    obtain⟨htang,_,v,hv_dom,hdiff_ge1⟩:=
     insep_case2a_tang_place hdom0 hnoZ0 hDj_Xhoriz hXbar_nc hfin_X hsep_X hP0_map hxS_form
      data hm1 Q₀ hQ₀_E hQ₀_D hQ₀_uniq hPQ₀ htQ₀ hmaxQ₀
    have hdrop:=data.hdrop_ge_sub_one_of_tang hm1 htang
    have hadj_le:inter S_end (canonicalDiv S_end+Finsupp.single D_end 1) (Finsupp.single D_end 1) ≤
      inter S0 (canonicalDiv S0+Finsupp.single D0 1) (Finsupp.single D0 1):=by
     have h1:1≤localInter S0 P0 D0 C0:=(localInter_pos_iff S0 P0 hDC0).mpr ⟨hP0D,hP0C⟩
     dsimp only[D0,C0,D_prev,D_end,S_end,S_prev,P_prev,hdom_step] at hdrop h1 ⊢;omega
    refine⟨S_end,hdom_end0,data.hiso_off_P0,by rwa[←hDend_tr0],Or.inr ⟨v,hv_dom, ?_⟩⟩
    rw[←hDend_tr0]
    dsimp only[D0,C0,D_prev,D_end,S_end,S_prev,P_prev,hdom_step] at hdrop hloc_P_eq ⊢
    omega
   ·
    let uQ:Q₀.1:=⟨data.u_prev.1,hPQ₀ data.u_prev.2⟩
    let sQ:Q₀.1:=⟨data.x_prev.1/data.u_prev.1,htQ₀⟩
    have hsQ_not_m:sQ∉maximalIdeal Q₀.1:=fun hm=>by
     have hsub:sQ-algebraMap C Q₀.1 c∈maximalIdeal Q₀.1:=
      hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
     have hc_m:algebraMap C Q₀.1 c∈maximalIdeal Q₀.1:=by
      have:=(maximalIdeal Q₀.1).sub_mem hm hsub;rwa[sub_sub_cancel] at this
     exact(IsLocalRing.mem_maximalIdeal _).mp hc_m ((IsUnit.mk0 c hc0).map _)
    have hw_mem:data.u_prev.1/data.x_prev.1∈Q₀.1:=by
     have hinv:=inv_mem_of_notMem_maximalIdeal_pt (x:=sQ) hsQ_not_m
     rwa[inv_div] at hinv
    let xQ:Q₀.1:=⟨data.x_prev.1,hPQ₀ data.x_prev.2⟩
    let wQ:Q₀.1:=⟨data.u_prev.1/data.x_prev.1,hw_mem⟩
    have hx1:data.x_prev.1≠0:=fun h=>
     (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair data.hmax_prev).1 (Subtype.ext h)
    have hu1:data.u_prev.1≠0:=fun h=>
     (IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (by rw[data.hmax_prev,Set.pair_comm])).1 (Subtype.ext h)
    have hmaxQ₀':maximalIdeal Q₀.1=Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1):=by
     rw[hmaxQ₀];apply le_antisymm
     · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       refine⟨?_, ?_⟩
       · have heq:uQ=wQ*xQ:=Subtype.ext (by
          change data.u_prev.1=(data.u_prev.1/data.x_prev.1)*data.x_prev.1;rw[div_mul_cancel₀ _ hx1])
         change uQ∈Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left wQ (Ideal.subset_span (Set.mem_insert _ _))
       · have heq:sQ-algebraMap C Q₀.1 c=(- algebraMap C Q₀.1 c*sQ)*(wQ-algebraMap C Q₀.1 c⁻¹):=
          Subtype.ext (by
           change data.x_prev.1/data.u_prev.1-algebraMap C K c =
            (-(algebraMap C K c)*(data.x_prev.1/data.u_prev.1)) *
            (data.u_prev.1/data.x_prev.1-algebraMap C K c⁻¹)
           rw[map_inv₀];field_simp [hx1,hu1,(map_ne_zero (algebraMap C K)).mpr hc0];ring)
         change sQ-algebraMap C Q₀.1 c∈Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
     · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       refine⟨?_, ?_⟩
       · have heq:xQ=sQ*uQ:=Subtype.ext (by
          change data.x_prev.1=(data.x_prev.1/data.u_prev.1)*data.u_prev.1;rw[div_mul_cancel₀ _ hu1])
         change xQ∈Ideal.span ({uQ,sQ-algebraMap C Q₀.1 c}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left sQ (Ideal.subset_span (Set.mem_insert _ _))
       · have heq:wQ-algebraMap C Q₀.1 c⁻¹=(- algebraMap C Q₀.1 c⁻¹*wQ)*(sQ-algebraMap C Q₀.1 c):=
          Subtype.ext (by
           change data.u_prev.1/data.x_prev.1-algebraMap C K c⁻¹ =
            (-(algebraMap C K c⁻¹)*(data.u_prev.1/data.x_prev.1)) *
            (data.x_prev.1/data.u_prev.1-algebraMap C K c)
           rw[map_inv₀];field_simp [hx1,hu1,(map_ne_zero (algebraMap C K)).mpr hc0];ring)
         change wQ-algebraMap C Q₀.1 c⁻¹∈Ideal.span ({uQ,sQ-algebraMap C Q₀.1 c}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    obtain⟨W_S,hWS_mem,hWS_ge⟩:=
     insep_case2b_other_branch hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
      hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
      hPQ₀ hw_mem hmaxQ₀'
    have hdom_r:=Dominates.refl S0.toProjModel
    have hD0_st:strictTransform S0 S0 hdom_r D0=D0:=Subtype.ext (strictTransform_val S0 S0 hdom_r D0)
    refine⟨S0,hdom_r,fun Q _=>⟨Q,rfl,mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
     by rw[hD0_st],Or.inl ?_⟩
    rw[hD0_st,sub_self,zero_add]
    have hle_sum:(localInter S P W_S D_j:ℤ) ≤
      ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ):=
     Finset.single_le_sum (f:=fun W=>(localInter S P W D_j:ℤ)) (fun _ _=>Nat.cast_nonneg _) hWS_mem
    omega
end InsepCases
section UnifiedBound
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
theorem inseparable_horizontal_contact{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  {D_j:S.toProjModel.PrimeDiv}(hDj_supp:D_j∈(horizDifferent S).support)
  (hDj_z0:S.ordVal D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.ordVal D_j (Xk C K)=0∧ ∀c:C,S.ordVal D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
   have:=hDj_Xhoriz.1;unfold SmoothProjSurface.ordVal at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (LxOf hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (LxOf hXbar_nc))
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)⟩)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hunr:∀i∈I,IsUnramifiedShift S (z i))
  (hnonexc:∀i∈I,
   inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
   inter S (differentDiv S) (Finsupp.single (C_i i) 1)<(p:ℤ)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (differentDiv S+redHorizDifferent S):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(ratFuncHomOfTrans hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((ratFuncHomOfTrans hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 have hDj_ne_C:∀i∈I,D_j≠C_i i:=fun i hi hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[horizDifferent_apply] at hne
  rw[ratLiftGraph_inter_B_eq_zero hnoZ (hG i hi),ite_eq_right (by omega)] at hne;exact hne rfl

 let ptsOf:{i // i∈I}→Finset S.toProjModel.ClosedPt:=fun i=>
  (finite_common_closedPt S (hDj_ne_C i.1 i.2)).toFinset
 have hdisj_pts:(I.attach:Set {i // i∈I}).PairwiseDisjoint ptsOf:=by
  intro i _ j _ hne
  rw[Function.onFun,Finset.disjoint_left];intro P hPi hPj
  have hPCi:=((finite_common_closedPt S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi).2
  have hPCj:=((finite_common_closedPt S (hDj_ne_C j.1 j.2)).mem_toFinset.mp hPj).2
  have hz_ne:z i.1≠z j.1:=fun h=>hne (Subtype.ext (hz_inj i.2 j.2 h))
  have hCi_pos:0<S.ordVal (C_i i.1) (zk C K-algebraMap C K (z i.1)):=(hG i.1 i.2).1
  have hCj_pos:0<S.ordVal (C_i j.1) (zk C K-algebraMap C K (z j.1)):=(hG j.1 j.2).1
  have hdisj:=disjoint_of_distinct_fiber BranchContactCore7000.zk_notMem_range hnoZ hz_ne hCi_pos hCj_pos
  exact hdisj.2.1 P ⟨hPCi,hPCj⟩
 let S_pts:Finset S.toProjModel.ClosedPt:=I.attach.biUnion ptsOf
 have hS_pts_spec:∀P∈S_pts, ∃i∈I,P.onDiv D_j∧P.onDiv (C_i i):=fun P hP=>by
  obtain⟨i,_,hPi⟩:=Finset.mem_biUnion.mp hP
  obtain⟨hPD,hPC⟩:=(finite_common_closedPt S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi
  exact⟨i.1,i.2,hPD,hPC⟩

 let idx:S.toProjModel.ClosedPt→Option ι:=fun P=>
  if h:P∈S_pts then some (hS_pts_spec P h).choose else none
 let localCost:S.toProjModel.ClosedPt→ℤ:=fun P=>
  if h:P∈S_pts then (localInter S P D_j (C_i (hS_pts_spec P h).choose):ℤ) else 0

 have hind:∀T:Finset S.toProjModel.ClosedPt,T⊆S_pts →
   ∃(S_T:SmoothProjSurface C K) (hdom_T:Dominates S_T.toProjModel S.toProjModel)
    (V_T:Finset (CurveRR7000.Place C L)),
    (∀Q∈S_pts \ T, ∃Q_T:S_T.toProjModel.ClosedPt,Q_T.1=Q.1∧mapClosedPt hdom_T Q_T=Q) ∧
    (∀v∈V_T, ∃P∈T, ∃hPD:P.onDiv D_j,DominatesClosedPt D_j P hPD v) ∧
    ∑P∈T,localCost P ≤
     (inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) -
      inter S_T (canonicalDiv S_T+Finsupp.single (strictTransform S_T S hdom_T D_j) 1)
       (Finsupp.single (strictTransform S_T S hdom_T D_j) 1)) +
     ∑v∈V_T,CurveRR7000.diffDiv C L v +
     ∑P∈T, ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ):=by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty=>
   intro _
   have hdom_r:=Dominates.refl S.toProjModel
   have hD_st:strictTransform S S hdom_r D_j=D_j:=Subtype.ext (strictTransform_val S S hdom_r D_j)
   refine⟨S,hdom_r, ∅,fun Q _=>⟨Q,rfl,mapClosedPt_unique (mapClosedPt_le hdom_r Q) le_rfl⟩,
    fun _ hv=>(Finset.notMem_empty _ hv).elim, ?_⟩
   rw[hD_st];simp
  | insert P T hPT ih=>
   intro hsub
   have hP_S:P∈S_pts:=hsub (Finset.mem_insert_self P T)
   have hT_sub:T⊆S_pts:=Finset.Subset.trans (Finset.subset_insert P T) hsub
   obtain⟨S_T,hdom_T,V_T,hiso_T,hVT_dom,hbound_T⟩:=ih hT_sub
   obtain⟨P_T,hPT_eq,hPT_map⟩:=hiso_T P (Finset.mem_sdiff.mpr ⟨hP_S,hPT⟩)
   set i:=(hS_pts_spec P hP_S).choose
   have hi_mem:i∈I:=(hS_pts_spec P hP_S).choose_spec.1
   have hPD:P.onDiv D_j:=(hS_pts_spec P hP_S).choose_spec.2.1
   have hPC:P.onDiv (C_i i):=(hS_pts_spec P hP_S).choose_spec.2.2
   have hnoZ_T:NoBasePt S_T (zk C K):=noBasePt_of_dominates hdom_T hnoZ
   obtain⟨S_next,hdom_step,hiso_step,_,hstep_bound⟩:=
    insep_step_at_pt hdom_T hnoX hnoZ hnoZ_T hDj_z0 hDj_zhoriz hDj_Xhoriz hXbar_nc hfin_X hsep_X
     hp hy_z (hDj_ne_C i hi_mem) (hG i hi_mem) (hunr i hi_mem) (hnonexc i hi_mem) hDj_supp
     hPD hPC hPT_eq hPT_map
   let hdom_next:Dominates S_next.toProjModel S.toProjModel:=hdom_step.trans hdom_T
   have hD_tr:strictTransform S_next S_T hdom_step (strictTransform S_T S hdom_T D_j) =
     strictTransform S_next S hdom_next D_j:=
    strictTransform_trans S_next S_T S hdom_step hdom_T D_j
   have hiso_next:∀Q∈S_pts \ insert P T,
     ∃Q_n:S_next.toProjModel.ClosedPt,Q_n.1=Q.1∧mapClosedPt hdom_next Q_n=Q:=by
    intro Q hQ
    obtain⟨hQS,hQnot⟩:=Finset.mem_sdiff.mp hQ
    have hQneP:Q≠P:=fun h=>hQnot (h ▸ Finset.mem_insert_self P T)
    have hQnotT:Q∉T:=fun h=>hQnot (Finset.mem_insert_of_mem h)
    obtain⟨Q_T,hQT_eq,hQT_map⟩:=hiso_T Q (Finset.mem_sdiff.mpr ⟨hQS,hQnotT⟩)
    have hQT_ne:Q_T≠P_T:=fun h=>hQneP (hQT_map.symm.trans (h ▸ hPT_map))
    obtain⟨Q_n,hQn_eq,hQn_map⟩:=hiso_step Q_T hQT_ne
    exact⟨Q_n,hQn_eq.trans hQT_eq,(mapClosedPt_trans hdom_step hdom_T Q_n).trans (by rw[hQn_map,hQT_map])⟩
   have hcost_P:localCost P=(localInter S P D_j (C_i i):ℤ):=by
    dsimp only[localCost];rw[dite_eq_left hP_S]
   rcases hstep_bound with hcase_other | ⟨v,hv_dom,hv_bound⟩
   · refine⟨S_next,hdom_next,V_T,hiso_next,
      fun v hv=>let⟨P',hP'T,hP'D,hdom⟩:=hVT_dom v hv;⟨P',Finset.mem_insert_of_mem hP'T,hP'D,hdom⟩, ?_⟩
     rw[Finset.sum_insert hPT,Finset.sum_insert hPT,hcost_P]
     rw[hD_tr] at hcase_other;linarith
   · have hv_not_VT:v∉V_T:=fun hv_in=>by
      obtain⟨P',hP'T,hP'D,hdom'⟩:=hVT_dom v hv_in
      exact hPT ((closedPt_eq_of_dominated_by_place D_j hv_dom hdom') ▸ hP'T)
     have hW_nn:(0:ℤ)≤ ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ):=
      Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
     refine⟨S_next,hdom_next,insert v V_T,hiso_next,fun w hw=> ?_, ?_⟩
     · rcases Finset.mem_insert.mp hw with rfl | hwT
       · exact⟨P,Finset.mem_insert_self P T,hPD,hv_dom⟩
       · obtain⟨P',hP'T,hP'D,hdom'⟩:=hVT_dom w hwT
         exact⟨P',Finset.mem_insert_of_mem hP'T,hP'D,hdom'⟩
     · rw[Finset.sum_insert hPT,Finset.sum_insert hv_not_VT,Finset.sum_insert hPT,hcost_P]
       rw[hD_tr] at hv_bound;linarith

 obtain⟨S_fin,hdom_fin,V_fin,_,_,hbound_fin⟩:=hind S_pts (Finset.Subset.refl _)

 have hLHS: ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1)= ∑P∈S_pts,localCost P:=by
  rw[show S_pts=I.attach.biUnion ptsOf from rfl,Finset.sum_biUnion hdisj_pts, ←Finset.sum_attach I]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[inter_single_single,one_mul,one_mul,primeInter_of_ne S (hDj_ne_C i.1 i.2)]
  unfold primeInterDistinct;rw[dite_eq_right (hDj_ne_C i.1 i.2),Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP=> ?_
  have hPS:P∈S_pts:=Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach I i,hP⟩
  dsimp only[localCost];rw[dite_eq_left hPS]
  have hi_eq:(hS_pts_spec P hPS).choose=i.1:=by
   by_contra hne
   let j:{x // x∈I}:=⟨(hS_pts_spec P hPS).choose,(hS_pts_spec P hPS).choose_spec.1⟩
   have hPj:P∈ptsOf j:=
    (finite_common_closedPt S (hDj_ne_C j.1 j.2)).mem_toFinset.mpr (hS_pts_spec P hPS).choose_spec.2
   exact Finset.disjoint_left.mp (hdisj_pts (Finset.mem_attach I j) (Finset.mem_attach I i)
    (fun h=>hne (congr_arg Subtype.val h))) hPj hP
  rw[hi_eq]

 let D_fin:=strictTransform S_fin S hdom_fin D_j
 have hDfin_val:D_fin.1=D_j.1:=strictTransform_val S_fin S hdom_fin D_j
 let D_eq:S_fin.toProjModel.PrimeDiv:=⟨D_j.1,hDfin_val ▸ D_fin.2⟩
 have hDfin_eq:D_fin=D_eq:=Subtype.ext hDfin_val
 have hadj_fin_ge:2*(CurveRR7000.genus C L:ℤ)-2 ≤
   inter S_fin (canonicalDiv S_fin+Finsupp.single D_fin 1) (Finsupp.single D_fin 1):=by
  rw[hDfin_eq]
  have hdef:=adjunctionDefect_nonneg S_fin D_eq
  unfold adjunctionDefect at hdef
  have hge_eq:CurveRR7000.genus C (IsLocalRing.ResidueField D_eq.1)=CurveRR7000.genus C L:=rfl
  rw[hge_eq] at hdef
  omega

 have hAD_eq:inter S (poleDivX S) (Finsupp.single D_j 1)=(Module.finrank (RatFunc C) L:ℤ):=by
  obtain⟨_,_,hdeg_x⟩:=inter_poleDiv_single_horiz_eq_finrank S (BranchContactCore7000.Xk_notMem_range (C:=C) (K:=K))
   hnoX hDj_Xhoriz.1 hDj_Xhoriz.2
  rwa[poleDiv_X0_eq S] at hdeg_x
 have hV_le_diff: ∑v∈V_fin,CurveRR7000.diffDiv C L v ≤
   2*(CurveRR7000.genus C L:ℤ)-2+2*inter S (poleDivX S) (Finsupp.single D_j 1):=by
  rw[hAD_eq, ←CurveRR7000.riemannHurwitz_different C L]
  calc ∑v∈V_fin,CurveRR7000.diffDiv C L v
    ≤ ∑v∈V_fin ∪ (CurveRR7000.diffDiv C L).support,CurveRR7000.diffDiv C L v:=
     Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _=>CurveRR7000.diffDiv_nonneg C L v)
   _=CurveRR7000.Divisor.deg C L (CurveRR7000.diffDiv C L):=by
     unfold CurveRR7000.Divisor.deg;rw[Finsupp.sum]
     rw[←Finset.sum_subset Finset.subset_union_right (fun v _ hnot=>by
      rw[Finsupp.notMem_support_iff.mp hnot])]
     refine Finset.sum_congr rfl fun v _=>by
      rw[CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v,Nat.cast_one,mul_one]

 have hW_sum_le: ∑P∈S_pts, ∑W∈(horizDifferent S).support.erase D_j,(localInter S P W D_j:ℤ) ≤
   inter S (Finsupp.single D_j 1) (redHorizDifferent S-Finsupp.single D_j 1):=by
  rw[Finset.sum_comm]
  have hDsub_eq:redHorizDifferent S-Finsupp.single D_j 1 =
    ∑W∈(horizDifferent S).support.erase D_j,Finsupp.single W (1:ℤ):=by
   ext W
   rw[Finsupp.sub_apply,redHorizDifferent_apply,div_finset_sum_apply]
   by_cases hW:W=D_j
   · subst hW
     rw[ite_eq_left hDj_supp,Finsupp.single_eq_same,sub_self,
      Finset.sum_eq_zero fun U hU=>Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hU).symm]
   · rw[Finsupp.single_eq_of_ne hW,sub_zero]
     by_cases hWs:W∈(horizDifferent S).support
     · rw[ite_eq_left hWs,Finset.sum_eq_single W (fun _ _ hne=>Finsupp.single_eq_of_ne hne.symm)
        (fun hnot=>absurd (Finset.mem_erase.mpr ⟨hW,hWs⟩) hnot),Finsupp.single_eq_same]
     · rw[ite_eq_right hWs]
       symm
       exact Finset.sum_eq_zero fun U hU=>
        Finsupp.single_eq_of_ne (fun hWU:W=U=>hWs (hWU.symm ▸ Finset.mem_of_mem_erase hU))
  rw[hDsub_eq,map_sum]
  refine Finset.sum_le_sum fun W hW=> ?_
  have hWD:W≠D_j:=Finset.ne_of_mem_erase hW
  rw[inter_comm,inter_single_single,one_mul,one_mul,primeInter_of_ne S hWD]
  unfold primeInterDistinct;rw[dite_eq_right hWD,Nat.cast_sum]
  let commW:=(finite_common_closedPt S hWD).toFinset
  calc ∑P∈S_pts,(localInter S P W D_j:ℤ)
    ≤ ∑P∈S_pts ∪ commW,(localInter S P W D_j:ℤ):=
     Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>Nat.cast_nonneg _)
   _= ∑P∈commW,(localInter S P W D_j:ℤ):=by
     rw[←Finset.sum_subset Finset.subset_union_right]
     intro P _ hnot
     have hnot_and:¬ (P.onDiv W∧P.onDiv D_j):=fun h=>
      hnot ((finite_common_closedPt S hWD).mem_toFinset.mpr h)
     by_cases hPW:P.onDiv W
     · rw[localInter_eq_zero_of_not_onDiv_right S P W (fun hPD=>hnot_and ⟨hPW,hPD⟩)];rfl
     · rw[localInter_eq_zero_of_not_onDiv_left S P hPW D_j];rfl

 have hBD_nn:0≤ inter S (poleDivZ S) (Finsupp.single D_j 1):=by
  rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range D_j
 have hRHS_eq:inter S (Finsupp.single D_j 1) (differentDiv S+redHorizDifferent S) =
   inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1) +
   2*inter S (poleDivZ S) (Finsupp.single D_j 1) +
   2*inter S (poleDivX S) (Finsupp.single D_j 1) +
   inter S (Finsupp.single D_j 1) (redHorizDifferent S-Finsupp.single D_j 1):=by
  unfold differentDiv
  simp only[map_add,map_sub,map_zsmul,LinearMap.add_apply,smul_eq_mul,
   inter_comm S (Finsupp.single D_j 1) (canonicalDiv S),
   inter_comm S (Finsupp.single D_j 1) (poleDivX S),
   inter_comm S (Finsupp.single D_j 1) (poleDivZ S)]
  ring
 rw[hLHS,hRHS_eq];linarith
theorem horizontal_contact_bound{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  {D_j:S.toProjModel.PrimeDiv}(hDj_supp:D_j∈(horizDifferent S).support)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hunr:∀i∈I,IsUnramifiedShift S (z i))
  (hnonexc:∀i∈I,ringChar C=0 ∨
   inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
   inter S (differentDiv S) (Finsupp.single (C_i i) 1)<(ringChar C:ℤ)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (differentDiv S+redHorizDifferent S):=by

 have hDj_B_pos:0< inter S (poleDivZ S) (Finsupp.single D_j 1):=by
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[horizDifferent_apply] at hne
  by_contra hle;rw[ite_eq_right hle] at hne;exact hne rfl
 have hDj_z0:S.ordVal D_j (zk C K)=0:=by
  have hnot_vert:=mt (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ D_j).mp
   (by rw[poleDiv_z0_eq S];omega)
  push Not at hnot_vert
  have hnn:0≤S.ordVal D_j (zk C K):=hnot_vert.1
  have hle0:S.ordVal D_j (zk C K)≤0:=by
   have h0:=hnot_vert.2 0;rwa[map_zero,sub_zero] at h0
  omega
 have hDj_zhoriz:∀c:C,S.ordVal D_j (zk C K-algebraMap C K c)=0:=fun c=>by
  have hnot_vert:=mt (vertical_iff_inter_poleDiv_eq_zero S BranchContactCore7000.zk_notMem_range hnoZ D_j).mp
   (by rw[poleDiv_z0_eq S];omega)
  push Not at hnot_vert
  have hzk_in:zk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
  have hnn:0≤S.ordVal D_j (zk C K-algebraMap C K c):=
   (dvrOrd_nonneg_iff D_j.1 (zk_sub_const_ne_zero c)).mpr (D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem c))
  have hle0:=hnot_vert.2 c;omega
 have hz_in:zk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 zk_ne_zero).mp (by unfold SmoothProjSurface.ordVal at hDj_z0;omega)
 let L:=IsLocalRing.ResidueField D_j.1
 let zbar:L:=IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩
 have hzbar_nc:zbar∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hm:(⟨zk C K-algebraMap C K c,D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩:D_j.1)∈maximalIdeal D_j.1:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change zbar-algebraMap C L c=0;rw[hc,sub_self]
  have hpos:0<S.ordVal D_j (zk C K-algebraMap C K c):=
   (dvrOrd_pos_iff D_j.1 (zk_sub_const_ne_zero c)).mpr ⟨_,hm⟩
  have:=hDj_zhoriz c;omega

 obtain⟨ψ,hfin_ψ,hsep_ψ⟩:=SmoothAdjunction7000.exists_separating_curve_basis S D_j
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
 have:FiniteDimensional (RatFunc C) L:=hfin_ψ
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_ψ

 by_cases hDz:extDerivation (L:=L) (derRatFuncX C) zbar=0
 ·
  obtain⟨⟨p,hp,hCharP,y_z,hy_z⟩,hX_horiz,hDx_ne0⟩:=
   inseparable_implies_X_separable hnoX hnoZ htame hDj_z0 hDj_zhoriz hDz
  have hX_in:Xk C K∈D_j.1:=(dvrOrd_nonneg_iff D_j.1 Xk_ne_zero).mp (by
   have:=hX_horiz.1;unfold SmoothProjSurface.ordVal at this;omega)
  let Xbar:L:=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩
  have hXbar_nc:Xbar∉Set.range (algebraMap C L):=by
   rintro ⟨c,hc⟩
   have hm:(⟨Xk C K-algebraMap C K c,D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩:D_j.1)∈maximalIdeal D_j.1:=by
    rw[←Ideal.Quotient.eq_zero_iff_mem];change Xbar-algebraMap C L c=0;rw[hc,sub_self]
   have hpos:0<S.ordVal D_j (Xk C K-algebraMap C K c):=
    (dvrOrd_pos_iff D_j.1 (Xk_sub_const_ne_zero c)).mpr ⟨_,hm⟩
   have:=hX_horiz.2 c;omega
  obtain⟨hfin_X,hsep_X⟩:=curve_finite_and_separable_of_der_ne_zero hXbar_nc (hDx_ne0 hX_in)
  have hringChar:ringChar C=p:=ringChar.eq C p
  have hnonexc_p:∀i∈I,
    inter S (redHorizDifferent S) (Finsupp.single (C_i i) 1) +
    inter S (differentDiv S) (Finsupp.single (C_i i) 1)<(p:ℤ):=fun i hi=>by
   rcases hnonexc i hi with h0 | hlt
   · rw[hringChar] at h0;exact absurd h0 hp.ne_zero
   · rwa[hringChar] at hlt
  exact inseparable_horizontal_contact hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hX_horiz hXbar_nc
   hfin_X hsep_X hp hy_z I z C_i hz_inj hG hunr hnonexc_p
 ·
  obtain⟨hfin_z,hsep_z⟩:=curve_finite_and_separable_of_der_ne_zero hzbar_nc hDz
  exact separable_horizontal_contact hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hzbar_nc hfin_z hsep_z
   I z C_i hz_inj hG hunr
end UnifiedBound
end
end BranchContact7000

import ProximityPrize.SubmissionLower.LegacyPart040
import ProximityPrize.SubmissionLower.LegacyPart051
set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace P2CechHodge7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000 P2CechSerre7000
open SurfaceAsympRR7000
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
lemma effective_inter_hyperplane_nonneg{S:SmoothProjSurface C K}(π:P2Projection S)
  {E:S.Div}(hE:∀D',0≤E D'):
  0≤ inter S E (π.hyperplaneDiv 0):=by
 have hexp:inter S E (π.hyperplaneDiv 0) =
   ∑D'∈E.support,E D'*inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1):=by
  rw[inter_comm]
  conv_lhs=>arg 2;rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun D' _=> ?_
  rw[show Finsupp.single D' (E D')=E D'•Finsupp.single D' (1:ℤ) from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,smul_eq_mul]
 rw[hexp]
 exact Finset.sum_nonneg fun D' _=>
  mul_nonneg (hE D') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D'))
lemma effective_eq_zero_of_inter_hyperplane_zero{S:SmoothProjSurface C K}(π:P2Projection S)
  {E:S.Div}(hE:∀D',0≤E D')(h0:inter S E (π.hyperplaneDiv 0)=0):
  E=0:=by
 ext D'
 by_contra hne
 have hne':E D'≠0:=by simpa using hne
 have hmem:D'∈E.support:=Finsupp.mem_support_iff.mpr hne'
 have hpos_coeff:1≤E D':=by have:=hE D';omega
 have hpos_int:1≤ inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1):=
  Int.add_one_le_iff.mpr (π.inter_hyperplaneDiv_primeDiv_pos D')
 have hexp:inter S E (π.hyperplaneDiv 0) =
   ∑D''∈E.support,E D''*inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1):=by
  rw[inter_comm]
  conv_lhs=>arg 2;rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl fun D'' _=> ?_
  rw[show Finsupp.single D'' (E D'')=E D''•Finsupp.single D'' (1:ℤ) from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,smul_eq_mul]
 have hnonneg:∀D''∈E.support,
   0≤E D''*inter S (π.hyperplaneDiv 0) (Finsupp.single D'' 1):=fun D'' _=>
  mul_nonneg (hE D'') (le_of_lt (π.inter_hyperplaneDiv_primeDiv_pos D''))
 have hterm:1≤E D'*inter S (π.hyperplaneDiv 0) (Finsupp.single D' 1):=
  one_le_mul_of_one_le_of_one_le hpos_coeff hpos_int
 have hsum:=Finset.single_le_sum hnonneg hmem
 linarith
lemma finrank_H0_eq_zero_of_inter_hyperplane_zero{S:SmoothProjSurface C K}(π:P2Projection S)
  {D:S.Div}(hDH:inter S D (π.hyperplaneDiv 0)=0)(hDD:inter S D D≠0)
  {k:ℤ}(hk:k≠0):
  Module.finrank C (P2Coh.H0 (OSheaf π (k•D)))=0:=by
 rw[finrank_H0_OSheaf π (k•D)]
 have hbot:divSpace S (k•D)= ⊥ := by
  rw[Submodule.eq_bot_iff]
  intro f hf
  by_contra hf0
  have hE_eff:∀D',0≤(k•D+S.principalDiv f) D':=fun D'=>by
   have hord:=(mem_divSpace_iff.mp hf).resolve_left hf0 D'
   rw[Finsupp.add_apply,S.principalDiv_apply hf0]
   omega
  have hE_int:inter S (k•D+S.principalDiv f) (π.hyperplaneDiv 0)=0:=by
   rw[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
    hDH,mul_zero,zero_add,inter_principalDiv_left S f]
  have hE_zero:k•D+S.principalDiv f=0:=
   effective_eq_zero_of_inter_hyperplane_zero π hE_eff hE_int
  have hkD:k•D= -S.principalDiv f:=eq_neg_of_add_eq_zero_left hE_zero
  have hsq:inter S (k•D) (k•D)=0:=by
   rw[hkD,map_neg,inter_principalDiv_right S _ f,neg_zero]
  rw[map_zsmul,map_zsmul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hsq
  have hk2:k*k≠0:=mul_ne_zero hk hk
  exact hDD (mul_left_cancel₀ hk2 (by linarith))
 rw[hbot,finrank_bot]
lemma finrank_divSpace_le_of_nonzero_section{S:SmoothProjSurface C K}(π:P2Projection S)
  {E₁ E₂:S.Div}{g:K}(hg0:g≠0)(hg:g∈divSpace S E₁):
  Module.finrank C (divSpace S E₂)≤Module.finrank C (divSpace S (E₁+E₂)):=by
 have:FiniteDimensional C (divSpace S (E₁+E₂)):=finiteDimensional_divSpace π (E₁+E₂)
 let φ:divSpace S E₂ →ₗ[C] divSpace S (E₁+E₂):=
  { toFun:=fun x=>⟨g*x.1,by
     by_cases hx0:x.1=0
     · exact Or.inl (by rw[hx0,mul_zero])
     · right;intro D'
       rw[ordVal_mul S D' hg0 hx0,Finsupp.add_apply]
       have h1:=(mem_divSpace_iff.mp hg).resolve_left hg0 D'
       have h2:=(mem_divSpace_iff.mp x.2).resolve_left hx0 D'
       omega⟩
    map_add':=fun _ _=>Subtype.ext (mul_add _ _ _)
    map_smul':=fun c x=>Subtype.ext (by
     change g*(c•x).1=(c•(⟨g*x.1,_⟩:divSpace S (E₁+E₂))).1
     rw[Submodule.coe_smul,Submodule.coe_smul,Algebra.smul_def,Algebra.smul_def];ring) }
 have hφ_inj:Function.Injective φ:=fun x y h=>
  Subtype.ext (mul_left_cancel₀ hg0 (congr_arg Subtype.val h))
 exact LinearMap.finrank_le_finrank_of_injective hφ_inj
theorem inter_self_nonpos_of_inter_hyperplane_zero{S:SmoothProjSurface C K}(π:P2Projection S)
  (D:S.Div)(hDH:inter S D (π.hyperplaneDiv 0)=0):
  inter S D D≤0:=by
 by_contra hgt
 push Not at hgt
 have hDD_ne:inter S D D≠0:=ne_of_gt hgt
 obtain⟨M,hM⟩:=exists_dual_bound_H2 π
 let c₀:ℤ:=P2Coh.chi (OSheaf π 0)
 let c₁:ℤ:=P2Coh.chi (OSheaf π D)-c₀
 let c₂:ℤ:=P2Coh.chi (OSheaf π (-D))-c₀
 let q:ℤ:=inter S D D
 let B:ℕ:=Module.finrank C (divSpace S (M+M))
 let A:ℕ:=(|c₁| + |c₂| + |c₀| + q+(B:ℤ)+2).toNat
 let n:ℕ:=2*A+3
 have hn_pos:(n:ℤ)≠0:=by positivity
 have hA_ge: |c₁| + |c₂| + |c₀| + q+(B:ℤ)+2≤(A:ℤ):=Int.self_le_toNat _
 have hn_ge:2 * |c₁| + 2 * |c₂| + 2 * |c₀| + 2*q+2*(B:ℤ)+7≤(n:ℤ):=by
  have:(n:ℤ)=2*(A:ℤ)+3:=by push_cast [n];ring
  linarith
 have hc1_abs: -|c₁| ≤ c₁∧c₁≤ |c₁| := ⟨neg_abs_le c₁,le_abs_self c₁⟩
 have hc2_abs: -|c₂| ≤ c₂∧c₂≤ |c₂| := ⟨neg_abs_le c₂,le_abs_self c₂⟩
 have hc0_abs: -|c₀| ≤ c₀∧c₀≤ |c₀| := ⟨neg_abs_le c₀,le_abs_self c₀⟩
 have hH0_pos:Module.finrank C (P2Coh.H0 (OSheaf π (n•D)))=0:=by
  have hsmul:n•D=(n:ℤ)•D:=(natCast_zsmul D n).symm
  rw[hsmul]
  exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne hn_pos
 have hH0_neg:Module.finrank C (P2Coh.H0 (OSheaf π (n•(-D))))=0:=by
  have hsmul:n•(-D)=(-(n:ℤ))•D:=by rw[←natCast_zsmul,smul_neg,neg_smul]
  rw[hsmul]
  exact finrank_H0_eq_zero_of_inter_hyperplane_zero π hDH hDD_ne (neg_ne_zero.mpr hn_pos)
 have hrr_pos:2*P2Coh.chi (OSheaf π (n•D))=q*(n:ℤ)^2+(2*c₁-q)*(n:ℤ)+2*c₀:=by
  have h:=chi_OSheaf_nsmul π D n
  dsimp only[q,c₁,c₀];linarith
 have hrr_neg:2*P2Coh.chi (OSheaf π (n•(-D)))=q*(n:ℤ)^2+(2*c₂-q)*(n:ℤ)+2*c₀:=by
  have h:=chi_OSheaf_neg_nsmul π D n
  dsimp only[q,c₂,c₀];linarith
 have hchi_pos_gt:0<P2Coh.chi (OSheaf π (n•D)):=by
  have h1:2 * |c₀| + 2≤q*(n:ℤ)+2*c₁-q:=by
   have hqn:(n:ℤ)≤q*(n:ℤ):=by nlinarith
   linarith [abs_nonneg c₂,abs_nonneg c₁,abs_nonneg c₀,Nat.cast_nonneg (α:=ℤ) B]
  have h2:0<(n:ℤ)*(q*(n:ℤ)+2*c₁-q)+2*c₀:=by nlinarith [abs_nonneg c₀]
  linarith
 have hchi_neg_gt:(B:ℤ)<P2Coh.chi (OSheaf π (n•(-D))):=by
  have h1:2 * |c₀| + 2*(B:ℤ)+2≤q*(n:ℤ)+2*c₂-q:=by
   have hqn:(n:ℤ)≤q*(n:ℤ):=by nlinarith
   linarith [abs_nonneg c₂,abs_nonneg c₁,abs_nonneg c₀,Nat.cast_nonneg (α:=ℤ) B]
  have h2:2*(B:ℤ)<(n:ℤ)*(q*(n:ℤ)+2*c₂-q)+2*c₀:=by
   nlinarith [abs_nonneg c₀,Nat.cast_nonneg (α:=ℤ) B]
  linarith
 have hchi_le_dual:∀E:S.Div,Module.finrank C (P2Coh.H0 (OSheaf π E))=0 →
   P2Coh.chi (OSheaf π E)≤(Module.finrank C (divSpace S (M-E)):ℤ):=fun E h0=>by
  have hd:(Module.finrank C (P2Coh.H2 (OSheaf π E)):ℤ)≤(Module.finrank C (divSpace S (M-E)):ℤ):=
   Int.ofNat_le.mpr (hM E)
  unfold P2Coh.chi
  rw[h0]
  omega
 have hpos_dual:0<Module.finrank C (divSpace S (M-n•D)):=by
  have h1:=hchi_le_dual (n•D) hH0_pos
  omega
 have hneg_dual:B<Module.finrank C (divSpace S (M-n•(-D))):=by
  have h1:=hchi_le_dual (n•(-D)) hH0_neg
  omega
 have hne_bot:divSpace S (M-n•D)≠ ⊥ := fun hbot=>by
  rw[hbot,finrank_bot] at hpos_dual;exact Nat.lt_irrefl 0 hpos_dual
 obtain⟨g,hg_mem,hg0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
 have hle_B:Module.finrank C (divSpace S (M-n•(-D)))≤B:=by
  have hsum_eq:(M-n•D)+(M-n•(-D))=M+M:=by
   rw[smul_neg,sub_neg_eq_add];abel
  have hle:=finrank_divSpace_le_of_nonzero_section π (E₁:=M-n•D) (E₂:=M-n•(-D)) hg0 hg_mem
  rwa[hsum_eq] at hle
 omega
theorem hodge_index
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K][FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(H D:S.Div)
  (hH:0< inter S H H)(hDH:inter S D H=0):
  inter S D D≤0:=by
 obtain⟨π,_⟩:=exists_p2Projection S ∅
 let H₀:S.Div:=π.hyperplaneDiv 0
 let a:ℤ:=inter S D H₀
 let b:ℤ:=inter S H H₀
 have hb_ne:b≠0:=fun hb0=>by
  have hle:=inter_self_nonpos_of_inter_hyperplane_zero π H hb0
  omega
 let E:S.Div:=b•D-a•H
 have hEH₀:inter S E H₀=0:=by
  dsimp only[E,a,b]
  rw[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,
   map_zsmul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring
 have hEE_le:inter S E E≤0:=inter_self_nonpos_of_inter_hyperplane_zero π E hEH₀
 have hEE_eq:inter S E E=b*b*inter S D D+a*a*inter S H H:=by
  have hHD:inter S H D=0:=by rw[inter_comm];exact hDH
  dsimp only[E]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hDH,hHD]
  ring
 have hb2_pos:0<b*b:=mul_self_pos.mpr hb_ne
 have ha2H_nonneg:0≤a*a*inter S H H:=mul_nonneg (mul_self_nonneg a) (le_of_lt hH)
 nlinarith
theorem inter_self_nonpos_of_perp_AB
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K][FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(A B D:S.Div)
  (hAA:inter S A A=0)(hBB:inter S B B=0)(hAB:0< inter S A B)
  (hDA:inter S D A=0)(hDB:inter S D B=0):
  inter S D D≤0:=by
 have hH:0< inter S (A+B) (A+B):=by
  have hBA:inter S B A=inter S A B:=inter_comm S B A
  simp only[map_add,LinearMap.add_apply,hAA,hBB,hBA]
  linarith
 have hDH:inter S D (A+B)=0:=by
  simp only[map_add,hDA,hDB,add_zero]
 exact hodge_index S (A+B) D hH hDH
theorem inter_self_le_two_mul_AB_div
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K][FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(A B D:S.Div)
  (hAA:inter S A A=0)(hBB:inter S B B=0)(hAB:0< inter S A B):
  (inter S D D:ℚ)≤2*(inter S D A:ℚ)*(inter S D B:ℚ)/(inter S A B:ℚ):=by
 let d:ℤ:=inter S A B
 let E:S.Div:=d•D-(inter S D B)•A-(inter S D A)•B
 have hBA:inter S B A=d:=inter_comm S B A
 have hAD:inter S A D=inter S D A:=inter_comm S A D
 have hBD:inter S B D=inter S D B:=inter_comm S B D
 have hEA:inter S E A=0:=by
  dsimp only[E,d]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hAA,hBA]
  ring
 have hEB:inter S E B=0:=by
  dsimp only[E,d]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hBB]
  change d*inter S D B-inter S D B*d-inter S D A*0=0
  ring
 have hEE:inter S E E≤0:=inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
 have hEE_eq:inter S E E=d*d*inter S D D-2*d*inter S D A*inter S D B:=by
  dsimp only[E]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   hAA,hBB,hBA,hAD,hBD]
  have hd:inter S A B=d:=rfl
  rw[hd];ring
 have hd_pos_q:(0:ℚ)<(d:ℚ):=Int.cast_pos.mpr hAB
 have hq:(d:ℚ)*(d:ℚ)*(inter S D D:ℚ) -
   2*(d:ℚ)*(inter S D A:ℚ)*(inter S D B:ℚ)≤0:=by
  have:(inter S E E:ℚ)≤0:=Int.cast_nonpos.mpr hEE
  rw[hEE_eq] at this;push_cast at this;exact this
 rw[le_div_iff₀ hd_pos_q]
 nlinarith
theorem hodge_perp_AB_form_nonpos
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K][FiniteDimensional (K0Field C) K]
  (S:SmoothProjSurface C K)(A B:S.Div)
  (hAA:inter S A A=0)(hBB:inter S B B=0)(hAB:0< inter S A B)
  {ι:Type*} [Fintype ι](c:ι→ℚ)(D:ι→ S.Div)
  (hA: ∑i:ι,c i*(inter S (D i) A:ℚ)=0)
  (hB: ∑i:ι,c i*(inter S (D i) B:ℚ)=0):
  ∑i:ι, ∑j:ι,c i*c j*(inter S (D i) (D j):ℚ)≤0:=by
 let N:ℕ:= ∏i:ι,(c i).den
 have hN_pos:0<N:=Finset.prod_pos fun i _=>(c i).den_pos
 have hN_pos_q:(0:ℚ)<(N:ℚ):=Nat.cast_pos.mpr hN_pos
 let n:ι→ℤ:=fun i=>(c i).num*((N/(c i).den:ℕ):ℤ)
 have hn_eq:∀i:ι,(n i:ℚ)=(N:ℚ)*c i:=fun i=>by
  have hdvd:(c i).den∣N:=Finset.dvd_prod_of_mem (fun j:ι=>(c j).den) (Finset.mem_univ i)
  have hdiv:((N/(c i).den:ℕ):ℚ)*((c i).den:ℚ)=(N:ℚ):=by
   exact_mod_cast Nat.div_mul_cancel hdvd
  have hden0:((c i).den:ℚ)≠0:=Nat.cast_ne_zero.mpr (c i).den_nz
  calc (n i:ℚ)=((c i).num:ℚ)*((N/(c i).den:ℕ):ℚ):=by push_cast [n];rfl
   _=((c i).num:ℚ)/((c i).den:ℚ)*(((N/(c i).den:ℕ):ℚ)*((c i).den:ℚ)):=by
      field_simp [hden0]
   _=c i*(N:ℚ):=by rw[Rat.num_div_den,hdiv]
   _=(N:ℚ)*c i:=mul_comm _ _
 let E:S.Div:= ∑i:ι,n i•D i
 have hEA_q:(inter S E A:ℚ)=0:=by
  dsimp only[E]
  rw[map_sum,LinearMap.sum_apply,Int.cast_sum]
  have hterm:∀i:ι,(inter S (n i•D i) A:ℚ)=(N:ℚ)*(c i*(inter S (D i) A:ℚ)):=fun i=>by
   rw[map_zsmul,LinearMap.smul_apply,smul_eq_mul,Int.cast_mul,hn_eq i];ring
  simp_rw [hterm, ←Finset.mul_sum,hA,mul_zero]
 have hEB_q:(inter S E B:ℚ)=0:=by
  dsimp only[E]
  rw[map_sum,LinearMap.sum_apply,Int.cast_sum]
  have hterm:∀i:ι,(inter S (n i•D i) B:ℚ)=(N:ℚ)*(c i*(inter S (D i) B:ℚ)):=fun i=>by
   rw[map_zsmul,LinearMap.smul_apply,smul_eq_mul,Int.cast_mul,hn_eq i];ring
  simp_rw [hterm, ←Finset.mul_sum,hB,mul_zero]
 have hEA:inter S E A=0:=Int.cast_eq_zero.mp hEA_q
 have hEB:inter S E B=0:=Int.cast_eq_zero.mp hEB_q
 have hEE:inter S E E≤0:=inter_self_nonpos_of_perp_AB S A B E hAA hBB hAB hEA hEB
 have hEE_q:(inter S E E:ℚ) =
   (N:ℚ)^2 * ∑i:ι, ∑j:ι,c i*c j*(inter S (D i) (D j):ℚ):=by
  have houter:inter S E E= ∑i:ι,inter S (n i•D i) E:=by
   have h1:inter S (∑i:ι,n i•D i) E= ∑i:ι,inter S (n i•D i) E:=by
    rw[map_sum (inter S),LinearMap.sum_apply]
   exact h1
  rw[houter,Int.cast_sum]
  have h1:∀i:ι,(inter S (n i•D i) E:ℚ) =
    (N:ℚ)^2 * ∑j:ι,c i*c j*(inter S (D i) (D j):ℚ):=fun i=>by
   dsimp only[E]
   rw[map_zsmul,LinearMap.smul_apply,map_sum,smul_eq_mul,Int.cast_mul,Int.cast_sum,hn_eq i]
   rw[Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[map_zsmul,smul_eq_mul,Int.cast_mul,hn_eq j];ring
  simp_rw [h1, ←Finset.mul_sum]
 have hle:(N:ℚ)^2 * ∑i:ι, ∑j:ι,c i*c j*(inter S (D i) (D j):ℚ)≤0:=by
  rw[←hEE_q];exact Int.cast_nonpos.mpr hEE
 have hN2:(0:ℚ)<(N:ℚ)^2:=sq_pos_of_pos hN_pos_q
 nlinarith
end
end P2CechHodge7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace SerreVanish7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 ProjNoetherP27000
open P2CechCore7000 P2CechSerre7000 SurfaceAsympRR7000 P2CechHodge7000
section P2CohTwist
universe u v₁ v₂ v₃ v₄
variable{C:Type u} [Field C]
structure P2CohIso(F:P2Coh.{u,v₁} C) (G:P2Coh.{u,v₂} C) where
 hom:P2Coh.Hom F G
 inv:P2Coh.Hom G F
 left0:∀x,inv.f0 (hom.f0 x)=x
 left1:∀x,inv.f1 (hom.f1 x)=x
 left2:∀x,inv.f2 (hom.f2 x)=x
 left01:∀x,inv.f01 (hom.f01 x)=x
 left02:∀x,inv.f02 (hom.f02 x)=x
 left12:∀x,inv.f12 (hom.f12 x)=x
 left012:∀x,inv.f012 (hom.f012 x)=x
 right0:∀y,hom.f0 (inv.f0 y)=y
 right1:∀y,hom.f1 (inv.f1 y)=y
 right2:∀y,hom.f2 (inv.f2 y)=y
 right01:∀y,hom.f01 (inv.f01 y)=y
 right02:∀y,hom.f02 (inv.f02 y)=y
 right12:∀y,hom.f12 (inv.f12 y)=y
 right012:∀y,hom.f012 (inv.f012 y)=y
namespace P2CohIso
def H0_equiv{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}(e:P2CohIso F G):
  P2Coh.H0 F ≃ₗ[C] P2Coh.H0 G:=
 LinearEquiv.ofLinearMap (P2Coh.H0_map e.hom) (P2Coh.H0_map e.inv)
  (LinearMap.ext fun _=>Subtype.ext (Prod.ext (e.right0 _) (Prod.ext (e.right1 _) (e.right2 _))))
  (LinearMap.ext fun _=>Subtype.ext (Prod.ext (e.left0 _) (Prod.ext (e.left1 _) (e.left2 _))))
def H1_equiv{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}(e:P2CohIso F G):
  P2Coh.H1 F ≃ₗ[C] P2Coh.H1 G:=
 LinearEquiv.ofLinearMap (P2Coh.H1_map e.hom) (P2Coh.H1_map e.inv)
  (LinearMap.ext fun q=>by
   obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk (P2Coh.Z1_map e.hom (P2Coh.Z1_map e.inv y))=Submodule.Quotient.mk y
   congr 1;exact Subtype.ext (Prod.ext (e.right01 _) (Prod.ext (e.right02 _) (e.right12 _))))
  (LinearMap.ext fun q=>by
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk (P2Coh.Z1_map e.inv (P2Coh.Z1_map e.hom x))=Submodule.Quotient.mk x
   congr 1;exact Subtype.ext (Prod.ext (e.left01 _) (Prod.ext (e.left02 _) (e.left12 _))))
def H2_equiv{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}(e:P2CohIso F G):
  P2Coh.H2 F ≃ₗ[C] P2Coh.H2 G:=
 LinearEquiv.ofLinearMap (P2Coh.H2_map e.hom) (P2Coh.H2_map e.inv)
  (LinearMap.ext fun q=>by
   obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk (e.hom.f012 (e.inv.f012 y))=Submodule.Quotient.mk y
   rw[e.right012])
  (LinearMap.ext fun q=>by
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk (e.inv.f012 (e.hom.f012 x))=Submodule.Quotient.mk x
   rw[e.left012])
end P2CohIso
private lemma isAwayLoc_smul_unit{R S:Type*} [CommRing R][CommRing S]
  {M N:Type*} [AddCommGroup M][AddCommGroup N][Module R M][Module S N]
  {i:R →+* S}{s:R}{r:M→N}(h:IsAwayLoc i s r)(w:Sˣ):
  IsAwayLoc i s (fun x=>(w:S)•r x) where
 map_smul a x:=by rw[h.map_smul,smul_smul,smul_smul,mul_comm]
 surj y:=by
  obtain⟨n,x,hx⟩:=h.surj ((w⁻¹:Sˣ)•y)
  refine⟨n,x, ?_⟩
  rw[hx,smul_smul,mul_comm (w:S),mul_smul]
  congr 1;rw[Units.smul_def,smul_smul,Units.mul_inv,one_smul]
 ker x hx:=by
  have h0:r x=0:=by
   calc r x=((w⁻¹:Sˣ):S)•((w:S)•r x):=by rw[smul_smul,Units.inv_mul,one_smul]
    _=0:=by rw[hx,smul_zero]
  exact h.ker x h0
private lemma nbA5 (m : ℤ) : ((nam4 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((nam4 (C := C) ^ k : (A01 C)ˣ).1 : Laur2 C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((nam4 (C := C) ^ n : (A01 C)ˣ).1 : Laur2 C) = mon C (n : ℤ) 0
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((nam4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((nam4 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : Laur2 C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((nam4 (C := C) ^ (n + 1) : (A01 C)ˣ).1 : Laur2 C) *
        (((nam4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((nam4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((nam4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((nam4 (C := C) ^ (n + 1))⁻¹ : (A01 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]
private lemma nbA6 (m : ℤ) : ((nam5 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) = mon C 0 m := by
  have hnat : ∀ k : ℕ, ((nam5 (C := C) ^ k : (A02 C)ˣ).1 : Laur2 C) = (mon C 0 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((nam5 (C := C) ^ n : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (n : ℤ)
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((nam5 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (-(n + 1 : ℤ))
    have hpos : ((nam5 (C := C) ^ (n + 1) : (A02 C)ˣ).1 : Laur2 C) = mon C 0 (n + 1 : ℤ) := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((nam5 (C := C) ^ (n + 1) : (A02 C)ˣ).1 : Laur2 C) *
        (((nam5 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((nam5 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C)
        = (mon C 0 (-(n + 1 : ℤ)) * mon C 0 (n + 1 : ℤ)) *
            (((nam5 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C 0 (-(n + 1 : ℤ)) * (mon C 0 (n + 1 : ℤ) *
            (((nam5 (C := C) ^ (n + 1))⁻¹ : (A02 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C 0 (-(n + 1 : ℤ)) := by rw [hprod, mul_one]
private lemma nbA7 (m : ℤ) : ((nam7 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) = mon C (-m) m := by
  have hnat : ∀ k : ℕ, ((nam7 (C := C) ^ k : (A12 C)ˣ).1 : Laur2 C) = (mon C (-1) 1) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((nam7 (C := C) ^ n : (A12 C)ˣ).1 : Laur2 C) = mon C (-(n : ℤ)) (n : ℤ)
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((nam7 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) = mon C (n + 1 : ℤ) (-(n + 1 : ℤ))
    have hpos : ((nam7 (C := C) ^ (n + 1) : (A12 C)ˣ).1 : Laur2 C) = mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((nam7 (C := C) ^ (n + 1) : (A12 C)ˣ).1 : Laur2 C) *
        (((nam7 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) = 1 := by
      rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((nam7 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C)
        = (mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * mon C (-(n + 1 : ℤ)) (n + 1 : ℤ)) *
            (((nam7 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) * (mon C (-(n + 1 : ℤ)) (n + 1 : ℤ) *
            (((nam7 (C := C) ^ (n + 1))⁻¹ : (A12 C)ˣ).1 : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (n + 1 : ℤ) (-(n + 1 : ℤ)) := by rw [hprod, mul_one]
private lemma nbe9 (m : ℤ) : ((naC6 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) = mon C m 0 := by
  have hnat : ∀ k : ℕ, ((naC6 (C := C) ^ k : (Laur2 C)ˣ) : Laur2 C) = (mon C 1 0) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, ih]; rfl
  cases m with
  | ofNat n =>
    change ((naC6 (C := C) ^ n : (Laur2 C)ˣ) : Laur2 C) = mon C (n : ℤ) 0
    rw [hnat n, mon_pow]; simp
  | negSucc n =>
    change (((naC6 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) = mon C (-(n + 1 : ℤ)) 0
    have hpos : ((naC6 (C := C) ^ (n + 1) : (Laur2 C)ˣ) : Laur2 C) = mon C (n + 1 : ℤ) 0 := by
      rw [hnat (n + 1), mon_pow]; simp
    have hprod : ((naC6 (C := C) ^ (n + 1) : (Laur2 C)ˣ) : Laur2 C) *
        (((naC6 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [hpos] at hprod
    calc (((naC6 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C)
        = (mon C (-(n + 1 : ℤ)) 0 * mon C (n + 1 : ℤ) 0) *
            (((naC6 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C) := by
          rw [mon_mul]; simp [mon_zero_zero]
      _ = mon C (-(n + 1 : ℤ)) 0 * (mon C (n + 1 : ℤ) 0 *
            (((naC6 (C := C) ^ (n + 1))⁻¹ : (Laur2 C)ˣ) : Laur2 C)) := mul_assoc _ _ _
      _ = mon C (-(n + 1 : ℤ)) 0 := by rw [hprod, mul_one]
def twistCoh(F:P2Coh.{u,v₁} C)(m:ℤ):P2Coh.{u,v₁} C where
 M0:=F.M0
 M1:=F.M1
 M2:=F.M2
 M01:=F.M01
 M02:=F.M02
 M12:=F.M12
 M012:=F.M012
 fin0:=F.fin0
 fin1:=F.fin1
 fin2:=F.fin2
 r0_01:=F.r0_01
 r1_01:=
  { toFun:=fun x=>((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•F.r1_01 x
    map_add':=fun x y=>by rw[map_add,smul_add]
    map_smul':=fun c x=>by
     change _•F.r1_01 (c•x)=c•(_•F.r1_01 x)
     rw[map_smul,smul_comm] }
 r0_02:=F.r0_02
 r2_02:=
  { toFun:=fun x=>((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•F.r2_02 x
    map_add':=fun x y=>by rw[map_add,smul_add]
    map_smul':=fun c x=>by
     change _•F.r2_02 (c•x)=c•(_•F.r2_02 x)
     rw[map_smul,smul_comm] }
 r1_12:=F.r1_12
 r2_12:=
  { toFun:=fun x=>((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•F.r2_12 x
    map_add':=fun x y=>by rw[map_add,smul_add]
    map_smul':=fun c x=>by
     change _•F.r2_12 (c•x)=c•(_•F.r2_12 x)
     rw[map_smul,smul_comm] }
 r01_012:=F.r01_012
 r02_012:=F.r02_012
 r12_012:=
  { toFun:=fun x=>((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•F.r12_012 x
    map_add':=fun x y=>by rw[map_add,smul_add]
    map_smul':=fun c x=>by
     change _•F.r12_012 (c•x)=c•(_•F.r12_012 x)
     rw[map_smul,smul_comm] }
 loc0_01:=F.loc0_01
 loc1_01:=isAwayLoc_smul_unit F.loc1_01 (nam4 (C:=C)^m)
 loc0_02:=F.loc0_02
 loc2_02:=isAwayLoc_smul_unit F.loc2_02 (nam5 (C:=C)^m)
 loc1_12:=F.loc1_12
 loc2_12:=isAwayLoc_smul_unit F.loc2_12 (nam7 (C:=C)^m)
 loc01_012:=F.loc01_012
 loc02_012:=F.loc02_012
 loc12_012:=isAwayLoc_smul_unit F.loc12_012 (naC6 (C:=C)^m)
 comm0:=F.comm0
 comm1:=fun x=>by
  change F.r01_012 (((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•F.r1_01 x) =
   ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•F.r12_012 (F.r1_12 x)
  rw[F.loc01_012.map_smul,F.comm1]
  congr 1
  change ((nam4 (C:=C)^m:(A01 C)ˣ).1:Laur2 C)=((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)
  rw[nbA5,nbe9]
 comm2:=fun x=>by
  change F.r02_012 (((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•F.r2_02 x) =
   ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C) •
    F.r12_012 (((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•F.r2_12 x)
  rw[F.loc02_012.map_smul,F.loc12_012.map_smul,F.comm2,smul_smul]
  congr 1
  change ((nam5 (C:=C)^m:(A02 C)ˣ).1:Laur2 C) =
   ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)*((nam7 (C:=C)^m:(A12 C)ˣ).1:Laur2 C)
  rw[nbA6,nbe9,nbA7,mon_mul]
  simp
def twistHom{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}(φ:P2Coh.Hom F G)(m:ℤ):
  P2Coh.Hom (twistCoh F m) (twistCoh G m) where
 f0:=φ.f0
 f1:=φ.f1
 f2:=φ.f2
 f01:=φ.f01
 f02:=φ.f02
 f12:=φ.f12
 f012:=φ.f012
 comm0_01:=φ.comm0_01
 comm1_01:=fun x=>by
  change φ.f01 (((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•F.r1_01 (x:F.M1)) =
   ((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•G.r1_01 (φ.f1 (x:F.M1))
  rw[map_smul];exact congr_arg _ (φ.comm1_01 (x:F.M1))
 comm0_02:=φ.comm0_02
 comm2_02:=fun x=>by
  change φ.f02 (((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•F.r2_02 (x:F.M2)) =
   ((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•G.r2_02 (φ.f2 (x:F.M2))
  rw[map_smul];exact congr_arg _ (φ.comm2_02 (x:F.M2))
 comm1_12:=φ.comm1_12
 comm2_12:=fun x=>by
  change φ.f12 (((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•F.r2_12 (x:F.M2)) =
   ((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•G.r2_12 (φ.f2 (x:F.M2))
  rw[map_smul];exact congr_arg _ (φ.comm2_12 (x:F.M2))
 comm01_012:=φ.comm01_012
 comm02_012:=φ.comm02_012
 comm12_012:=fun x=>by
  change φ.f012 (((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•F.r12_012 (x:F.M12)) =
   ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•G.r12_012 (φ.f12 (x:F.M12))
  rw[map_smul];exact congr_arg _ (φ.comm12_012 (x:F.M12))
def twistSES{A:P2Coh.{u,v₁} C}{B:P2Coh.{u,v₂} C}{D:P2Coh.{u,v₃} C}
  (E:P2Coh.SES A B D)(m:ℤ):
  P2Coh.SES (twistCoh A m) (twistCoh B m) (twistCoh D m) where
 ι:=twistHom E.ι m
 π:=twistHom E.π m
 inj0:=E.inj0;inj1:=E.inj1;inj2:=E.inj2
 inj01:=E.inj01;inj02:=E.inj02;inj12:=E.inj12;inj012:=E.inj012
 surj0:=E.surj0;surj1:=E.surj1;surj2:=E.surj2
 surj01:=E.surj01;surj02:=E.surj02;surj12:=E.surj12;surj012:=E.surj012
 exact0:=E.exact0;exact1:=E.exact1;exact2:=E.exact2
 exact01:=E.exact01;exact02:=E.exact02;exact12:=E.exact12;exact012:=E.exact012
def twistCoh_O_P2_iso (k m : ℤ) : P2CohIso (twistCoh (O_P2 C k) m) (O_P2 C (k + m)) := by
  have hm1 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M1),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.2 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm2 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M2),
      ∀ p ∈ (mon C 0 m' * x.1).coeff.support, p.1 + p.2 ≤ k' + m' ∧ 0 ≤ p.1 := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; exact ⟨by omega, by omega⟩
  have hm12 : ∀ (k' m' : ℤ) (x : (O_P2 C k').M12),
      ∀ p ∈ (mon C m' 0 * x.1).coeff.support, p.1 + p.2 ≤ k' + m' := fun k' m' x p hp => by
    have h1 := Finsupp.mem_support_iff.mp hp
    rw [mul_mon_coeff] at h1
    have h2 := x.2 _ (Finsupp.mem_support_iff.mpr h1)
    dsimp at h2; omega
  have hmk1_back : ∀ x : (O_P2 C (k + m)).M1,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.2 := fun x p hp => by
    have h := hm1 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk2_back : ∀ x : (O_P2 C (k + m)).M2,
      ∀ p ∈ (mon C 0 (-m) * x.1).coeff.support, p.1 + p.2 ≤ k ∧ 0 ≤ p.1 := fun x p hp => by
    have h := hm2 (k + m) (-m) x p hp; exact ⟨by omega, h.2⟩
  have hmk12_back : ∀ x : (O_P2 C (k + m)).M12,
      ∀ p ∈ (mon C (-m) 0 * x.1).coeff.support, p.1 + p.2 ≤ k := fun x p hp => by
    have h := hm12 (k + m) (-m) x p hp; omega
  refine
    { hom :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C m 0 * x.1, hm1 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 m * x.1, hm2 k m x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 m * (r.1 * x.1) = r.1 * (mon C 0 m * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C m 0 * x.1, hm12 k m x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C m 0 * (r.1 * x.1) = r.1 * (mon C m 0 * x.1); ring) }
          f012 := LinearMap.id
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (by
            change ((nam4 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [nbA5])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change ((nam5 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * x.1 = mon C 0 m * x.1
            rw [nbA6])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C m 0 * (((nam7 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * x.1) = mon C 0 m * x.1
            rw [nbA7, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change ((naC6 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [nbe9] }
      inv :=
        { f0 := LinearMap.id
          f1 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk1_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          f2 := { toFun := fun x => ⟨mon C 0 (-m) * x.1, hmk2_back x⟩
                  map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                  map_smul' := fun r x => Subtype.ext (by
                    change mon C 0 (-m) * (r.1 * x.1) = r.1 * (mon C 0 (-m) * x.1); ring) }
          f01 := LinearMap.id
          f02 := LinearMap.id
          f12 := { toFun := fun x => ⟨mon C (-m) 0 * x.1, hmk12_back x⟩
                   map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
                   map_smul' := fun r x => Subtype.ext (by
                     change mon C (-m) 0 * (r.1 * x.1) = r.1 * (mon C (-m) 0 * x.1); ring) }
          f012 := LinearMap.id
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (by
            change x.1 = ((nam4 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [nbA5, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change x.1 = ((nam5 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [nbA6, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C (-m) 0 * x.1 = ((nam7 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [nbA7, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change x.1 = ((naC6 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [nbe9, ← mul_assoc, mon_mul]; simp [mon_zero_zero] }
      left0 := fun _ => rfl
      left1 := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left2 := fun x => Subtype.ext (by
        change mon C 0 (-m) * (mon C 0 m * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left01 := fun _ => rfl
      left02 := fun _ => rfl
      left12 := fun x => Subtype.ext (by
        change mon C (-m) 0 * (mon C m 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      left012 := fun _ => rfl
      right0 := fun _ => rfl
      right1 := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right2 := fun x => Subtype.ext (by
        change mon C 0 m * (mon C 0 (-m) * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right01 := fun _ => rfl
      right02 := fun _ => rfl
      right12 := fun x => Subtype.ext (by
        change mon C m 0 * (mon C (-m) 0 * x.1) = x.1; rw [← mul_assoc, mon_mul]; simp [mon_zero_zero])
      right012 := fun _ => rfl }
def twistCoh_finSumO_iso (n : ℕ) (k m : ℤ) :
    P2CohIso (twistCoh (finSumO C n k) m) (finSumO C n (k + m)) :=
  let e := twistCoh_O_P2_iso (C := C) k m
  { hom :=
      { f0 := { toFun := fun x i => e.hom.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.hom.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.hom.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.hom.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.hom.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.hom.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.hom.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.hom.f12.map_smul r (x i) }
        f012 := { toFun := fun x i => e.hom.f012 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        comm0_01 := fun _ => funext fun _ => e.hom.comm0_01 _
        comm1_01 := fun _ => funext fun _ => e.hom.comm1_01 _
        comm0_02 := fun _ => funext fun _ => e.hom.comm0_02 _
        comm2_02 := fun _ => funext fun _ => e.hom.comm2_02 _
        comm1_12 := fun _ => funext fun _ => e.hom.comm1_12 _
        comm2_12 := fun _ => funext fun _ => e.hom.comm2_12 _
        comm01_012 := fun _ => funext fun _ => e.hom.comm01_012 _
        comm02_012 := fun _ => funext fun _ => e.hom.comm02_012 _
        comm12_012 := fun _ => funext fun _ => e.hom.comm12_012 _ }
    inv :=
      { f0 := { toFun := fun x i => e.inv.f0 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f1 := { toFun := fun x i => e.inv.f1 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f1.map_smul r (x i) }
        f2 := { toFun := fun x i => e.inv.f2 (x i),
                map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                map_smul' := fun r x => funext fun i => e.inv.f2.map_smul r (x i) }
        f01 := { toFun := fun x i => e.inv.f01 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f02 := { toFun := fun x i => e.inv.f02 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        f12 := { toFun := fun x i => e.inv.f12 (x i),
                 map_add' := fun _ _ => funext fun _ => map_add _ _ _,
                 map_smul' := fun r x => funext fun i => e.inv.f12.map_smul r (x i) }
        f012 := { toFun := fun x i => e.inv.f012 (x i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        comm0_01 := fun _ => funext fun _ => e.inv.comm0_01 _
        comm1_01 := fun _ => funext fun _ => e.inv.comm1_01 _
        comm0_02 := fun _ => funext fun _ => e.inv.comm0_02 _
        comm2_02 := fun _ => funext fun _ => e.inv.comm2_02 _
        comm1_12 := fun _ => funext fun _ => e.inv.comm1_12 _
        comm2_12 := fun _ => funext fun _ => e.inv.comm2_12 _
        comm01_012 := fun _ => funext fun _ => e.inv.comm01_012 _
        comm02_012 := fun _ => funext fun _ => e.inv.comm02_012 _
        comm12_012 := fun _ => funext fun _ => e.inv.comm12_012 _ }
    left0 := fun _ => funext fun _ => e.left0 _
    left1 := fun _ => funext fun _ => e.left1 _
    left2 := fun _ => funext fun _ => e.left2 _
    left01 := fun _ => funext fun _ => e.left01 _
    left02 := fun _ => funext fun _ => e.left02 _
    left12 := fun _ => funext fun _ => e.left12 _
    left012 := fun _ => funext fun _ => e.left012 _
    right0 := fun _ => funext fun _ => e.right0 _
    right1 := fun _ => funext fun _ => e.right1 _
    right2 := fun _ => funext fun _ => e.right2 _
    right01 := fun _ => funext fun _ => e.right01 _
    right02 := fun _ => funext fun _ => e.right02 _
    right12 := fun _ => funext fun _ => e.right12 _
    right012 := fun _ => funext fun _ => e.right012 _ }
theorem nCy6(m:ℤ)(hm: -2≤ m):Subsingleton (P2Coh.H2 (O_P2 C m)):=by
 refine⟨fun q₁ q₂=> ?_⟩
 suffices h0:∀q:P2Coh.H2 (O_P2 C m),q=0 by rw[h0 q₁,h0 q₂]
 intro q
 obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
 rw[Submodule.Quotient.mk_eq_zero]
 let z':Laur2 C:=z
 let y01:(O_P2 C m).M01:=⟨laurFilter (fun p=>0≤p.2) z',fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
  split_ifs at h with hc;exact hc;exact absurd rfl h⟩
 let y02:(O_P2 C m).M02:=⟨-(laurFilter (fun p=>p.2<0∧0≤p.1) z'),fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp
  rw[AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,neg_ne_zero,laurFilter_coeff] at h
  split_ifs at h with hc;exact hc.2;exact absurd rfl h⟩
 let y12:(O_P2 C m).M12:=⟨laurFilter (fun p=>p.2<0∧p.1<0∧p.1+p.2≤ m) z',fun p hp=>by
  have h:=Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
  split_ifs at h with hc;exact hc.2.2;exact absurd rfl h⟩
 refine⟨(y01,y02,y12), ?_⟩
 change (y12.1-y02.1+y01.1:Laur2 C)=z'
 apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
 change y12.1.coeff p-y02.1.coeff p+y01.1.coeff p=z'.coeff p
 simp only[y01,y02,y12,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,laurFilter_coeff]
 by_cases h2:0≤p.2
 · have h2':¬ (p.2<0):=by omega
   simp only[h2,h2',false_and, ↓reduceIte,neg_zero,sub_zero,zero_add]
 · have h2':p.2<0:=by omega
   by_cases h1:0≤p.1
   · have h1':¬ (p.1<0):=by omega
     simp only[h2,h2',h1,h1',and_self,false_and,and_false, ↓reduceIte,sub_neg_eq_add,zero_add,add_zero]
   · have h1':p.1<0:=by omega
     have h3:p.1+p.2≤ m:=by omega
     simp only[h2,h2',h1,h1',h3,and_self,and_false, ↓reduceIte,neg_zero,sub_zero,add_zero]
lemma subsingleton_H1_finSumO(n:ℕ)(m:ℤ):Subsingleton (P2Coh.H1 (finSumO C n m)):=
 ⟨fun q₁ q₂=>by
  suffices h0:∀q:P2Coh.H1 (finSumO C n m),q=0 by rw[h0 q₁,h0 q₂]
  intro q;obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  rw[Submodule.Quotient.mk_eq_zero]
  let y01:Fin n→(O_P2 C m).M01:=y.1.1
  let y02:Fin n→(O_P2 C m).M02:=y.1.2.1
  let y12:Fin n→(O_P2 C m).M12:=y.1.2.2
  have hcoord:∀i:Fin n, ∃x:P2Coh.C0 (O_P2 C m),P2Coh.d0 (O_P2 C m) x=(y01 i,y02 i,y12 i):=fun i=>by
   have hyi:P2Coh.d1 (O_P2 C m) (y01 i,y02 i,y12 i)=0:=
    congr_fun (LinearMap.mem_ker.mp y.2:(fun j=>P2Coh.d1 (O_P2 C m) (y01 j,y02 j,y12 j))=0) i
   have h0:=(neq1 (C:=C) m).elim
    (Submodule.Quotient.mk (p:=P2Coh.B1 (O_P2 C m)) ⟨(y01 i,y02 i,y12 i),hyi⟩) 0
   exact(Submodule.Quotient.mk_eq_zero _).mp h0
  choose xi hxi using hcoord
  refine⟨((fun i=>(xi i).1:(finSumO C n m).M0),(fun i=>(xi i).2.1:(finSumO C n m).M1),
   (fun i=>(xi i).2.2:(finSumO C n m).M2)), ?_⟩
  exact Prod.ext (funext fun i=>congr_arg Prod.fst (hxi i))
   (Prod.ext (funext fun i=>congr_arg (fun p=>p.2.1) (hxi i))
    (funext fun i=>congr_arg (fun p=>p.2.2) (hxi i)))⟩
lemma subsingleton_H2_finSumO(n:ℕ)(m:ℤ)(hm: -2≤ m):
  Subsingleton (P2Coh.H2 (finSumO C n m)):=
 ⟨fun q₁ q₂=>by
  suffices h0:∀q:P2Coh.H2 (finSumO C n m),q=0 by rw[h0 q₁,h0 q₂]
  intro q;obtain⟨z,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  rw[Submodule.Quotient.mk_eq_zero]
  let get2:(finSumO C n m).C2→(Fin n→(O_P2 C m).C2):=id
  have hcoord:∀i:Fin n, ∃y:P2Coh.C1 (O_P2 C m),P2Coh.d1 (O_P2 C m) y=get2 z i:=fun i=>
   (Submodule.Quotient.mk_eq_zero _).mp ((nCy6 (C:=C) m hm).elim
    (Submodule.Quotient.mk (get2 z i)) 0)
  choose yi hyi using hcoord
  exact⟨((fun i=>(yi i).1:(finSumO C n m).M01),(fun i=>(yi i).2.1:(finSumO C n m).M02),
   (fun i=>(yi i).2.2:(finSumO C n m).M12)),funext hyi⟩⟩
theorem exists_serre_vanishing_H2(F:P2Coh C):
  ∃m₀:ℤ, ∀m:ℤ,m₀≤ m→ Subsingleton (P2Coh.H2 (twistCoh F m)):=by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 let E:=P2Coh.sesOfSurj φ hφ
 refine⟨(k:ℤ)-2,fun m hm=>⟨fun q₁ q₂=> ?_⟩⟩
 let Em:=twistSES E m
 have hsubO:Subsingleton (P2Coh.H2 (twistCoh (finSumO C n (-(k:ℤ))) m)):=
  (twistCoh_finSumO_iso (C:=C) n (-(k:ℤ)) m).H2_equiv.toEquiv.subsingleton_congr.mpr
   (subsingleton_H2_finSumO n (-(k:ℤ)+m) (by omega))
 obtain⟨a₁,rfl⟩:=P2Coh.H2_π_surj Em q₁
 obtain⟨a₂,rfl⟩:=P2Coh.H2_π_surj Em q₂
 rw[hsubO.elim a₁ a₂]
theorem exists_serre_vanishing_H1(F:P2Coh C):
  ∃m₀:ℤ, ∀m:ℤ,m₀≤ m→ Subsingleton (P2Coh.H1 (twistCoh F m)):=by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 let E:=P2Coh.sesOfSurj φ hφ
 obtain⟨m₁,hm₁⟩:=exists_serre_vanishing_H2 (P2Coh.kerCoh φ)
 refine⟨m₁,fun m hm=>⟨fun q₁ q₂=> ?_⟩⟩
 suffices h0:∀q:P2Coh.H1 (twistCoh F m),q=0 by rw[h0 q₁,h0 q₂]
 intro q
 let Em:=twistSES E m
 have hsub2:Subsingleton (P2Coh.H2 (twistCoh (P2Coh.kerCoh φ) m)):=hm₁ m hm
 have hker:q∈LinearMap.ker (P2Coh.delta1 Em):=by
  rw[LinearMap.mem_ker];exact hsub2.elim _ 0
 rw[P2Coh.exact_H1D Em] at hker
 obtain⟨b,rfl⟩:=hker
 have hsub1:Subsingleton (P2Coh.H1 (twistCoh (finSumO C n (-(k:ℤ))) m)):=
  (twistCoh_finSumO_iso (C:=C) n (-(k:ℤ)) m).H1_equiv.toEquiv.subsingleton_congr.mpr
   (subsingleton_H1_finSumO n (-(k:ℤ)+m))
 rw[hsub1.elim b 0,map_zero]
theorem exists_global_gen_charts(F:P2Coh C):
  ∃k₀:ℕ, ∀m:ℕ,k₀≤ m →
   ∃(N:ℕ) (s:Fin N→ P2Coh.H0 (twistCoh F (m:ℤ))),
    Submodule.span (A0 C) (Set.range fun i=>(s i).1.1)= ⊤ ∧
    Submodule.span (A1 C) (Set.range fun i=>(s i).1.2.1)= ⊤ ∧
    Submodule.span (A2 C) (Set.range fun i=>(s i).1.2.2)= ⊤ := by
 obtain⟨n,k,φ,hφ⟩:=exists_surj_from_finSumO F
 refine⟨k,fun m hm=> ?_⟩
 let d:ℤ:= -(k:ℤ)+(m:ℤ)
 have hd_nn:0≤d:=by dsimp only[d];omega
 let eIso:=twistCoh_finSumO_iso (C:=C) n (-(k:ℤ)) (m:ℤ)
 let φm:=twistHom φ (m:ℤ)
 let g0:P2Coh.H0 (O_P2 C d):=
  ⟨(⟨mon C 0 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨le_rfl,le_rfl⟩⟩,
   ⟨mon C 0 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,le_rfl⟩⟩,
   ⟨mon C 0 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,le_rfl⟩⟩),
   LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
 let g1:P2Coh.H0 (O_P2 C d):=
  ⟨(⟨mon C d 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨hd_nn,le_rfl⟩⟩,
   ⟨mon C d 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,le_rfl⟩⟩,
   ⟨mon C d 0,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,hd_nn⟩⟩),
   LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
 let g2:P2Coh.H0 (O_P2 C d):=
  ⟨(⟨mon C 0 d,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨le_rfl,hd_nn⟩⟩,
   ⟨mon C 0 d,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,hd_nn⟩⟩,
   ⟨mon C 0 d,fun p hp=>by
    have h:=Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega,le_rfl⟩⟩),
   LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
 let singleH0:Fin n→ P2Coh.H0 (O_P2 C d)→ P2Coh.H0 (finSumO C n d):=fun i g=>
  ⟨((fun j=>if j=i then g.1.1 else 0),
   (fun j=>if j=i then g.1.2.1 else 0),
   (fun j=>if j=i then g.1.2.2 else 0)),
   LinearMap.mem_ker.mpr (Prod.ext
    (funext fun j=>by
     change (O_P2 C d).r1_01 (if j=i then g.1.2.1 else 0) -
      (O_P2 C d).r0_01 (if j=i then g.1.1 else 0)=0
     split_ifs
     · exact congr_arg Prod.fst (LinearMap.mem_ker.mp g.2)
     · simp)
    (Prod.ext
     (funext fun j=>by
      change (O_P2 C d).r2_02 (if j=i then g.1.2.2 else 0) -
       (O_P2 C d).r0_02 (if j=i then g.1.1 else 0)=0
      split_ifs
      · exact congr_arg (fun p=>p.2.1) (LinearMap.mem_ker.mp g.2)
      · simp)
     (funext fun j=>by
      change (O_P2 C d).r2_12 (if j=i then g.1.2.2 else 0) -
       (O_P2 C d).r1_12 (if j=i then g.1.2.1 else 0)=0
      split_ifs
      · exact congr_arg (fun p=>p.2.2) (LinearMap.mem_ker.mp g.2)
      · simp)))⟩
 let pushSec:P2Coh.H0 (finSumO C n d)→ P2Coh.H0 (twistCoh F (m:ℤ)):=fun g=>
  P2Coh.H0_map φm (P2Coh.H0_map eIso.inv g)
 let s:Fin (n+n+n)→ P2Coh.H0 (twistCoh F (m:ℤ)):=
  Fin.addCases (Fin.addCases (fun i=>pushSec (singleH0 i g0)) (fun i=>pushSec (singleH0 i g1)))
   (fun i=>pushSec (singleH0 i g2))
 refine⟨n+n+n,s, ?_, ?_, ?_⟩
 · rw[eq_top_iff];intro y _
   obtain⟨x,rfl⟩:=hφ.s0 y
   let x':=eIso.hom.f0 x
   have hx_eq:x=eIso.inv.f0 x':=(eIso.left0 x).symm
   rw[hx_eq]
   have hx'_sum:x'= ∑i:Fin n,(⟨(x' i).1,(x' i).2⟩:A0 C)•(singleH0 i g0).1.1:=by
    have hT:∀(T:Finset (Fin n)) (j:Fin n),
      ((∑i∈T,(⟨(x' i).1,(x' i).2⟩:A0 C)•(singleH0 i g0).1.1:(finSumO C n d).M0) j) =
       if j∈T then x' j else 0:=fun T=>by
     induction T using Finset.induction_on with
     | empty=>intro j;simp;rfl
     | insert a s ha ih=>
      intro j
      rw[Finset.sum_insert ha]
      change ((⟨(x' a).1,(x' a).2⟩:A0 C)•(singleH0 a g0).1.1) j +
       (∑i∈s,(⟨(x' i).1,(x' i).2⟩:A0 C)•(singleH0 i g0).1.1:(finSumO C n d).M0) j=_
      rw[ih j]
      by_cases hja:j=a
      · subst hja
        have hnot:j∉s:=ha
        simp only[Finset.mem_insert_self, ↓reduceIte,hnot,add_zero]
        change (⟨(x' j).1,(x' j).2⟩:A0 C)•(if j=j then g0.1.1 else 0)=x' j
        simp only[↓reduceIte]
        apply Subtype.ext;change (x' j).1*mon C 0 0=(x' j).1;rw[mon_zero_zero,mul_one]
      · have h0:((⟨(x' a).1,(x' a).2⟩:A0 C)•(singleH0 a g0).1.1) j=0:=by
         change (⟨(x' a).1,(x' a).2⟩:A0 C)•(if j=a then g0.1.1 else 0)=0
         simp only[hja, ↓reduceIte,smul_zero]
        rw[h0,zero_add];by_cases hjs:j∈s<;>simp[hja,hjs]
    funext j;simpa using (hT Finset.univ j).symm
   change φm.f0 (eIso.inv.f0 x')∈_
   rw[hx'_sum,map_sum,map_sum]
   refine Submodule.sum_mem _ fun i _=> ?_
   rw[map_smul,map_smul]
   refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
   exact⟨Fin.castAdd n (Fin.castAdd n i),by
    dsimp only[s];rw[Fin.addCases_left,Fin.addCases_left];rfl⟩
 · rw[eq_top_iff];intro y _
   obtain⟨x,rfl⟩:=hφ.s1 y
   let x':=eIso.hom.f1 x
   have hx_eq:x=eIso.inv.f1 x':=(eIso.left1 x).symm
   rw[hx_eq]
   let c1:Fin n→ A1 C:=fun i=>⟨mon C (-d) 0*(x' i).1,fun p hp=>by
    have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
    have h2:=(x' i).2 _ (Finsupp.mem_support_iff.mpr h1);dsimp at h2;exact⟨by omega,by omega⟩⟩
   have hx'_sum:x'= ∑i:Fin n,c1 i•(singleH0 i g1).1.2.1:=by
    have hT:∀(T:Finset (Fin n)) (j:Fin n),
      ((∑i∈T,c1 i•(singleH0 i g1).1.2.1:(finSumO C n d).M1) j) =
       if j∈T then x' j else 0:=fun T=>by
     induction T using Finset.induction_on with
     | empty=>intro j;simp;rfl
     | insert a s ha ih=>
      intro j
      rw[Finset.sum_insert ha]
      change (c1 a•(singleH0 a g1).1.2.1) j +
       (∑i∈s,c1 i•(singleH0 i g1).1.2.1:(finSumO C n d).M1) j=_
      rw[ih j]
      by_cases hja:j=a
      · subst hja
        have hnot:j∉s:=ha
        simp only[Finset.mem_insert_self, ↓reduceIte,hnot,add_zero]
        change c1 j•(if j=j then g1.1.2.1 else 0)=x' j
        simp only[↓reduceIte]
        apply Subtype.ext;change (mon C (-d) 0*(x' j).1)*mon C d 0=(x' j).1
        rw[mul_comm (mon C (-d) 0),mul_assoc,mon_mul];simp[mon_zero_zero]
      · have h0:(c1 a•(singleH0 a g1).1.2.1) j=0:=by
         change c1 a•(if j=a then g1.1.2.1 else 0)=0
         simp only[hja, ↓reduceIte,smul_zero]
        rw[h0,zero_add];by_cases hjs:j∈s<;>simp[hja,hjs]
    funext j;simpa using (hT Finset.univ j).symm
   change φm.f1 (eIso.inv.f1 x')∈_
   rw[hx'_sum,map_sum,map_sum]
   refine Submodule.sum_mem _ fun i _=> ?_
   rw[map_smul,map_smul]
   refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
   exact⟨Fin.castAdd n (Fin.natAdd n i),by
    dsimp only[s];rw[Fin.addCases_left,Fin.addCases_right];rfl⟩
 · rw[eq_top_iff];intro y _
   obtain⟨x,rfl⟩:=hφ.s2 y
   let x':=eIso.hom.f2 x
   have hx_eq:x=eIso.inv.f2 x':=(eIso.left2 x).symm
   rw[hx_eq]
   let c2:Fin n→ A2 C:=fun i=>⟨mon C 0 (-d)*(x' i).1,fun p hp=>by
    have h1:=Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
    have h2:=(x' i).2 _ (Finsupp.mem_support_iff.mpr h1);dsimp at h2;exact⟨by omega,by omega⟩⟩
   have hx'_sum:x'= ∑i:Fin n,c2 i•(singleH0 i g2).1.2.2:=by
    have hT:∀(T:Finset (Fin n)) (j:Fin n),
      ((∑i∈T,c2 i•(singleH0 i g2).1.2.2:(finSumO C n d).M2) j) =
       if j∈T then x' j else 0:=fun T=>by
     induction T using Finset.induction_on with
     | empty=>intro j;simp;rfl
     | insert a s ha ih=>
      intro j
      rw[Finset.sum_insert ha]
      change (c2 a•(singleH0 a g2).1.2.2) j +
       (∑i∈s,c2 i•(singleH0 i g2).1.2.2:(finSumO C n d).M2) j=_
      rw[ih j]
      by_cases hja:j=a
      · subst hja
        have hnot:j∉s:=ha
        simp only[Finset.mem_insert_self, ↓reduceIte,hnot,add_zero]
        change c2 j•(if j=j then g2.1.2.2 else 0)=x' j
        simp only[↓reduceIte]
        apply Subtype.ext;change (mon C 0 (-d)*(x' j).1)*mon C 0 d=(x' j).1
        rw[mul_comm (mon C 0 (-d)),mul_assoc,mon_mul];simp[mon_zero_zero]
      · have h0:(c2 a•(singleH0 a g2).1.2.2) j=0:=by
         change c2 a•(if j=a then g2.1.2.2 else 0)=0
         simp only[hja, ↓reduceIte,smul_zero]
        rw[h0,zero_add];by_cases hjs:j∈s<;>simp[hja,hjs]
    funext j;simpa using (hT Finset.univ j).symm
   change φm.f2 (eIso.inv.f2 x')∈_
   rw[hx'_sum,map_sum,map_sum]
   refine Submodule.sum_mem _ fun i _=> ?_
   rw[map_smul,map_smul]
   refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
   exact⟨Fin.natAdd (n+n) i,by
    dsimp only[s];rw[Fin.addCases_right];rfl⟩
private def liftQHom(R:Type*)[CommRing R]
  {M₁ M₂ M₃ M₄:Type*} [AddCommGroup M₁][AddCommGroup M₂]
  [AddCommGroup M₃][AddCommGroup M₄][Module R M₁][Module R M₂][Module R M₃][Module R M₄]
  (a:M₁ →ₗ[R] M₂)(b:M₃ →ₗ[R] M₄)(c:M₂ →ₗ[R] M₄)
  (h:∀x, ∃y,c (a x)=b y):(M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b):=
 Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
  rintro _ ⟨x,rfl⟩
  rw[LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain⟨y,hy⟩:=h x;exact⟨y,hy.symm⟩)
private def cokerHomOfHom{F₁:P2Coh.{u,v₁} C}{G₁:P2Coh.{u,v₂} C}
  {F₂:P2Coh.{u,v₃} C}{G₂:P2Coh.{u,v₄} C}
  (i₁:P2Coh.Hom F₁ G₁)(i₂:P2Coh.Hom F₂ G₂)(g:P2Coh.Hom G₁ G₂)
  (h0:∀x, ∃y,g.f0 (i₁.f0 x)=i₂.f0 y)
  (h1:∀x, ∃y,g.f1 (i₁.f1 x)=i₂.f1 y)
  (h2:∀x, ∃y,g.f2 (i₁.f2 x)=i₂.f2 y)
  (h01:∀x, ∃y,g.f01 (i₁.f01 x)=i₂.f01 y)
  (h02:∀x, ∃y,g.f02 (i₁.f02 x)=i₂.f02 y)
  (h12:∀x, ∃y,g.f12 (i₁.f12 x)=i₂.f12 y)
  (h012:∀x, ∃y,g.f012 (i₁.f012 x)=i₂.f012 y):
  P2Coh.Hom (cokerCoh i₁) (cokerCoh i₂) where
 f0:=liftQHom (A0 C) i₁.f0 i₂.f0 g.f0 h0
 f1:=liftQHom (A1 C) i₁.f1 i₂.f1 g.f1 h1
 f2:=liftQHom (A2 C) i₁.f2 i₂.f2 g.f2 h2
 f01:=liftQHom (A01 C) i₁.f01 i₂.f01 g.f01 h01
 f02:=liftQHom (A02 C) i₁.f02 i₂.f02 g.f02 h02
 f12:=liftQHom (A12 C) i₁.f12 i₂.f12 g.f12 h12
 f012:=liftQHom (Laur2 C) i₁.f012 i₂.f012 g.f012 h012
 comm0_01:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f01)) (g.comm0_01 x)
 comm1_01:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f01)) (g.comm1_01 x)
 comm0_02:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f02)) (g.comm0_02 x)
 comm2_02:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f02)) (g.comm2_02 x)
 comm1_12:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f12)) (g.comm1_12 x)
 comm2_12:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f12)) (g.comm2_12 x)
 comm01_012:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f012)) (g.comm01_012 x)
 comm02_012:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f012)) (g.comm02_012 x)
 comm12_012:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f012)) (g.comm12_012 x)
private def cokerIsoOfIso{F₁:P2Coh.{u,v₁} C}{G₁:P2Coh.{u,v₂} C}
  {F₂:P2Coh.{u,v₃} C}{G₂:P2Coh.{u,v₄} C}
  (i₁:P2Coh.Hom F₁ G₁)(i₂:P2Coh.Hom F₂ G₂)(eG:P2CohIso G₁ G₂)
  (hF_fwd0:∀x, ∃y,eG.hom.f0 (i₁.f0 x)=i₂.f0 y)
  (hF_fwd1:∀x, ∃y,eG.hom.f1 (i₁.f1 x)=i₂.f1 y)
  (hF_fwd2:∀x, ∃y,eG.hom.f2 (i₁.f2 x)=i₂.f2 y)
  (hF_fwd01:∀x, ∃y,eG.hom.f01 (i₁.f01 x)=i₂.f01 y)
  (hF_fwd02:∀x, ∃y,eG.hom.f02 (i₁.f02 x)=i₂.f02 y)
  (hF_fwd12:∀x, ∃y,eG.hom.f12 (i₁.f12 x)=i₂.f12 y)
  (hF_fwd012:∀x, ∃y,eG.hom.f012 (i₁.f012 x)=i₂.f012 y)
  (hF_bwd0:∀x, ∃y,eG.inv.f0 (i₂.f0 x)=i₁.f0 y)
  (hF_bwd1:∀x, ∃y,eG.inv.f1 (i₂.f1 x)=i₁.f1 y)
  (hF_bwd2:∀x, ∃y,eG.inv.f2 (i₂.f2 x)=i₁.f2 y)
  (hF_bwd01:∀x, ∃y,eG.inv.f01 (i₂.f01 x)=i₁.f01 y)
  (hF_bwd02:∀x, ∃y,eG.inv.f02 (i₂.f02 x)=i₁.f02 y)
  (hF_bwd12:∀x, ∃y,eG.inv.f12 (i₂.f12 x)=i₁.f12 y)
  (hF_bwd012:∀x, ∃y,eG.inv.f012 (i₂.f012 x)=i₁.f012 y):
  P2CohIso (cokerCoh i₁) (cokerCoh i₂) where
 hom:=cokerHomOfHom i₁ i₂ eG.hom hF_fwd0 hF_fwd1 hF_fwd2 hF_fwd01 hF_fwd02 hF_fwd12 hF_fwd012
 inv:=cokerHomOfHom i₂ i₁ eG.inv hF_bwd0 hF_bwd1 hF_bwd2 hF_bwd01 hF_bwd02 hF_bwd12 hF_bwd012
 left0:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f0)) (eG.left0 x)
 left1:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f1)) (eG.left1 x)
 left2:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f2)) (eG.left2 x)
 left01:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f01)) (eG.left01 x)
 left02:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f02)) (eG.left02 x)
 left12:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f12)) (eG.left12 x)
 left012:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₁.f012)) (eG.left012 x)
 right0:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f0)) (eG.right0 x)
 right1:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f1)) (eG.right1 x)
 right2:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f2)) (eG.right2 x)
 right01:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f01)) (eG.right01 x)
 right02:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f02)) (eG.right02 x)
 right12:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f12)) (eG.right12 x)
 right012:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:=LinearMap.range i₂.f012)) (eG.right012 x)
private def twistCoh_cokerCoh_fwd{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (i:P2Coh.Hom F G)(m:ℤ):
  P2Coh.Hom (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
 f0:=LinearMap.id;f1:=LinearMap.id;f2:=LinearMap.id
 f01:=LinearMap.id;f02:=LinearMap.id;f12:=LinearMap.id;f012:=LinearMap.id
 comm0_01:=fun _=>rfl
 comm1_01:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change ((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•(LinearMap.range i.f01).mkQ (G.r1_01 x) =
   (LinearMap.range i.f01).mkQ (((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•G.r1_01 x)
  rw[map_smul]
 comm0_02:=fun _=>rfl
 comm2_02:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change ((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•(LinearMap.range i.f02).mkQ (G.r2_02 x) =
   (LinearMap.range i.f02).mkQ (((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•G.r2_02 x)
  rw[map_smul]
 comm1_12:=fun _=>rfl
 comm2_12:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change ((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•(LinearMap.range i.f12).mkQ (G.r2_12 x) =
   (LinearMap.range i.f12).mkQ (((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•G.r2_12 x)
  rw[map_smul]
 comm01_012:=fun _=>rfl
 comm02_012:=fun _=>rfl
 comm12_012:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•(LinearMap.range i.f012).mkQ (G.r12_012 x) =
   (LinearMap.range i.f012).mkQ (((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•G.r12_012 x)
  rw[map_smul]
private def twistCoh_cokerCoh_bwd{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (i:P2Coh.Hom F G)(m:ℤ):
  P2Coh.Hom (cokerCoh (twistHom i m)) (twistCoh (cokerCoh i) m) where
 f0:=LinearMap.id;f1:=LinearMap.id;f2:=LinearMap.id
 f01:=LinearMap.id;f02:=LinearMap.id;f12:=LinearMap.id;f012:=LinearMap.id
 comm0_01:=fun _=>rfl
 comm1_01:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change (LinearMap.range i.f01).mkQ (((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•G.r1_01 x) =
   ((nam4 (C:=C)^m:(A01 C)ˣ):A01 C)•(LinearMap.range i.f01).mkQ (G.r1_01 x)
  rw[map_smul]
 comm0_02:=fun _=>rfl
 comm2_02:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change (LinearMap.range i.f02).mkQ (((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•G.r2_02 x) =
   ((nam5 (C:=C)^m:(A02 C)ˣ):A02 C)•(LinearMap.range i.f02).mkQ (G.r2_02 x)
  rw[map_smul]
 comm1_12:=fun _=>rfl
 comm2_12:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change (LinearMap.range i.f12).mkQ (((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•G.r2_12 x) =
   ((nam7 (C:=C)^m:(A12 C)ˣ):A12 C)•(LinearMap.range i.f12).mkQ (G.r2_12 x)
  rw[map_smul]
 comm01_012:=fun _=>rfl
 comm02_012:=fun _=>rfl
 comm12_012:=fun q=>by
  obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  change (LinearMap.range i.f012).mkQ (((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•G.r12_012 x) =
   ((naC6 (C:=C)^m:(Laur2 C)ˣ):Laur2 C)•(LinearMap.range i.f012).mkQ (G.r12_012 x)
  rw[map_smul]
private def twistCoh_cokerCoh_iso{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (i:P2Coh.Hom F G)(m:ℤ):
  P2CohIso (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
 hom:=twistCoh_cokerCoh_fwd i m
 inv:=twistCoh_cokerCoh_bwd i m
 left0:=fun _=>rfl;left1:=fun _=>rfl;left2:=fun _=>rfl
 left01:=fun _=>rfl;left02:=fun _=>rfl;left12:=fun _=>rfl;left012:=fun _=>rfl
 right0:=fun _=>rfl;right1:=fun _=>rfl;right2:=fun _=>rfl
 right01:=fun _=>rfl;right02:=fun _=>rfl;right12:=fun _=>rfl;right012:=fun _=>rfl
def P2CohIso.trans{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}{H:P2Coh.{u,v₃} C}
  (e₁:P2CohIso F G)(e₂:P2CohIso G H):P2CohIso F H where
 hom:=
  { f0:=e₂.hom.f0.comp e₁.hom.f0,f1:=e₂.hom.f1.comp e₁.hom.f1,f2:=e₂.hom.f2.comp e₁.hom.f2
    f01:=e₂.hom.f01.comp e₁.hom.f01,f02:=e₂.hom.f02.comp e₁.hom.f02
    f12:=e₂.hom.f12.comp e₁.hom.f12,f012:=e₂.hom.f012.comp e₁.hom.f012
    comm0_01:=fun x=>by dsimp;rw[e₁.hom.comm0_01,e₂.hom.comm0_01]
    comm1_01:=fun x=>by dsimp;rw[e₁.hom.comm1_01,e₂.hom.comm1_01]
    comm0_02:=fun x=>by dsimp;rw[e₁.hom.comm0_02,e₂.hom.comm0_02]
    comm2_02:=fun x=>by dsimp;rw[e₁.hom.comm2_02,e₂.hom.comm2_02]
    comm1_12:=fun x=>by dsimp;rw[e₁.hom.comm1_12,e₂.hom.comm1_12]
    comm2_12:=fun x=>by dsimp;rw[e₁.hom.comm2_12,e₂.hom.comm2_12]
    comm01_012:=fun x=>by dsimp;rw[e₁.hom.comm01_012,e₂.hom.comm01_012]
    comm02_012:=fun x=>by dsimp;rw[e₁.hom.comm02_012,e₂.hom.comm02_012]
    comm12_012:=fun x=>by dsimp;rw[e₁.hom.comm12_012,e₂.hom.comm12_012] }
 inv:=
  { f0:=e₁.inv.f0.comp e₂.inv.f0,f1:=e₁.inv.f1.comp e₂.inv.f1,f2:=e₁.inv.f2.comp e₂.inv.f2
    f01:=e₁.inv.f01.comp e₂.inv.f01,f02:=e₁.inv.f02.comp e₂.inv.f02
    f12:=e₁.inv.f12.comp e₂.inv.f12,f012:=e₁.inv.f012.comp e₂.inv.f012
    comm0_01:=fun x=>by dsimp;rw[e₂.inv.comm0_01,e₁.inv.comm0_01]
    comm1_01:=fun x=>by dsimp;rw[e₂.inv.comm1_01,e₁.inv.comm1_01]
    comm0_02:=fun x=>by dsimp;rw[e₂.inv.comm0_02,e₁.inv.comm0_02]
    comm2_02:=fun x=>by dsimp;rw[e₂.inv.comm2_02,e₁.inv.comm2_02]
    comm1_12:=fun x=>by dsimp;rw[e₂.inv.comm1_12,e₁.inv.comm1_12]
    comm2_12:=fun x=>by dsimp;rw[e₂.inv.comm2_12,e₁.inv.comm2_12]
    comm01_012:=fun x=>by dsimp;rw[e₂.inv.comm01_012,e₁.inv.comm01_012]
    comm02_012:=fun x=>by dsimp;rw[e₂.inv.comm02_012,e₁.inv.comm02_012]
    comm12_012:=fun x=>by dsimp;rw[e₂.inv.comm12_012,e₁.inv.comm12_012] }
 left0:=fun x=>by dsimp;rw[e₂.left0,e₁.left0]
 left1:=fun x=>by dsimp;rw[e₂.left1,e₁.left1]
 left2:=fun x=>by dsimp;rw[e₂.left2,e₁.left2]
 left01:=fun x=>by dsimp;rw[e₂.left01,e₁.left01]
 left02:=fun x=>by dsimp;rw[e₂.left02,e₁.left02]
 left12:=fun x=>by dsimp;rw[e₂.left12,e₁.left12]
 left012:=fun x=>by dsimp;rw[e₂.left012,e₁.left012]
 right0:=fun y=>by dsimp;rw[e₁.right0,e₂.right0]
 right1:=fun y=>by dsimp;rw[e₁.right1,e₂.right1]
 right2:=fun y=>by dsimp;rw[e₁.right2,e₂.right2]
 right01:=fun y=>by dsimp;rw[e₁.right01,e₂.right01]
 right02:=fun y=>by dsimp;rw[e₁.right02,e₂.right02]
 right12:=fun y=>by dsimp;rw[e₁.right12,e₂.right12]
 right012:=fun y=>by dsimp;rw[e₁.right012,e₂.right012]
end P2CohTwist
section SurfaceSheafTwist
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
private lemma ordVal_zpow_S(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {x:K}(hx:x≠0)(m:ℤ):S.ordVal D (x^m)=m*S.ordVal D x:=by
 cases m with
 | ofNat n=>
  change S.ordVal D (x^(n:ℤ))=(n:ℤ)*S.ordVal D x
  rw[zpow_natCast,ordVal_pow S D hx n]
 | negSucc n=>
  rw[zpow_negSucc,ordVal_inv S D (x^(n+1)),ordVal_pow S D hx (n+1)]
  change -(((n+1:ℕ):ℤ)*S.ordVal D x)= -(↑(n+1):ℤ)*S.ordVal D x;ring
def mulIsoOSheaf {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div)
    {g : K} (hg : g ≠ 0) :
    P2CohIso (OSheaf π (E + S.principalDiv g)) (OSheaf π E) := by
  have hfwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D x) →
      (g * x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D (g * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg] at h1
      rw [ordVal_mul S D hg hx0]; omega
  have hbwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D x) →
      (g⁻¹ * x = 0 ∨ ∀ D, U D → -(E + S.principalDiv g) D ≤ S.ordVal D (g⁻¹ * x)) := fun {U x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D hUD
      have h1 := hx.resolve_left hx0 D hUD
      rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
      omega
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨⟨g * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.principalDiv_apply hg] at h
                        rw [ordVal_mul S D hg hx0]; omega⟩,
                    map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (KOver.ext (by change g * (laurEmbed π r * x.1.val) = laurEmbed π r * (g * x.1.val); ring)) }
          comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
          comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
          comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
      inv :=
        { f0 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f1 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f02 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f12 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (g⁻¹ * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨⟨g⁻¹ * x.1.val⟩, by
                      by_cases hx0 : x.1.val = 0
                      · exact Or.inl (by rw [hx0, mul_zero])
                      · right; intro D h0 h1 h2
                        have h := x.2.resolve_left hx0 D h0 h1 h2
                        rw [Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
                        omega⟩,
                    map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul' := fun r x => Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r * x.1.val) = laurEmbed π r * (g⁻¹ * x.1.val); ring)) }
          comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
          comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
          comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
      left0 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left1 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left2 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left01 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left02 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left12 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left012 := fun _ => Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      right0 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right1 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right2 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right01 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right02 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right12 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right012 := fun _ => Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _)) }
def mulIsoQSheaf{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(E:S.Div){g:K}(hg:g≠0):
  P2CohIso (QSheaf π C₀ (E+S.principalDiv g)) (QSheaf π C₀ E):=by
 have heq_sub:E+S.principalDiv g-Finsupp.single C₀ (1:ℤ) =
   E-Finsupp.single C₀ (1:ℤ)+S.principalDiv g:=by abel
 let eG:=mulIsoOSheaf π E hg
 let eF:=mulIsoOSheaf π (E-Finsupp.single C₀ (1:ℤ)) hg
 have hcast:∀{U:S.toProjModel.PrimeDiv→ Prop} {x:K},
   (x=0∨ ∀D,U D→ -(E+S.principalDiv g-Finsupp.single C₀ (1:ℤ)) D≤S.ordVal D x)↔
   (x=0∨ ∀D,U D→ -(E-Finsupp.single C₀ (1:ℤ)+S.principalDiv g) D≤S.ordVal D x):=by
  rw[heq_sub]
 exact cokerIsoOfIso (incDivHom π (E+S.principalDiv g) C₀) (incDivHom π E C₀) eG
  (fun x=>⟨eF.hom.f0 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f1 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f2 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f01 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f02 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f12 ⟨x.1,hcast.mp x.2⟩,rfl⟩)
  (fun x=>⟨eF.hom.f012 ⟨x.1,by rw[←heq_sub];exact x.2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f0 x).1,hcast.mpr (eF.inv.f0 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f1 x).1,hcast.mpr (eF.inv.f1 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f2 x).1,hcast.mpr (eF.inv.f2 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f01 x).1,hcast.mpr (eF.inv.f01 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f02 x).1,hcast.mpr (eF.inv.f02 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f12 x).1,hcast.mpr (eF.inv.f12 x).2⟩,rfl⟩)
  (fun x=>⟨⟨(eF.inv.f012 x).1,by rw[heq_sub];exact(eF.inv.f012 x).2⟩,rfl⟩)
def twistCoh_OSheaf_iso {S : SmoothProjSurface C K} (π : P2Projection S) (D : S.Div) (m : ℤ) :
    P2CohIso (twistCoh (OSheaf π D) m) (OSheaf π (D + m • π.hyperplaneDiv 0)) := by
  have hH0_0 : ∀ D' : S.toProjModel.PrimeDiv, π.B 0 ≤ D'.1 → π.hyperplaneDiv 0 D' = 0 :=
    fun D' h => (π.hyperplaneDiv_eq_zero_iff 0 D').mpr h
  have hH0_1 : ∀ D' : S.toProjModel.PrimeDiv, π.B 1 ≤ D'.1 → π.hyperplaneDiv 0 D' = -S.ordVal D' π.u := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.hyperplaneDiv_eq_add_principalDiv 0 1)
    rw [Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 1 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 1) (π.y_ne0 0))] at h1
    change 0 = π.hyperplaneDiv 0 D' + S.ordVal D' π.u at h1; omega
  have hH0_2 : ∀ D' : S.toProjModel.PrimeDiv, π.B 2 ≤ D'.1 → π.hyperplaneDiv 0 D' = -S.ordVal D' π.v := fun D' h => by
    have h1 := congr_arg (fun div : S.Div => div D') (π.hyperplaneDiv_eq_add_principalDiv 0 2)
    rw [Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 2 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 2) (π.y_ne0 0))] at h1
    change 0 = π.hyperplaneDiv 0 D' + S.ordVal D' π.v at h1; omega
  have hf0 : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 0 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' x) ↔
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) := by
    intro U hU x
    constructor <;> refine fun h => h.imp id fun hx D' hUD' => ?_
    · rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero]
      exact hx D' hUD'
    · have := hx D' hUD'
      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero] at this
  have hf1_fwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' x) →
      (π.u ^ m * x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' (π.u ^ m * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [ordVal_mul S D' (zpow_ne_zero m π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')]
      linarith
  have hf1_bwd : ∀ {U : S.toProjModel.PrimeDiv → Prop} (_hU : ∀ D', U D' → π.B 1 ≤ D'.1) {x : K},
      (x = 0 ∨ ∀ D', U D' → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) →
      (π.u ^ (-m) * x = 0 ∨ ∀ D', U D' → -D D' ≤ S.ordVal D' (π.u ^ (-m) * x)) := by
    intro U hU x hx
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')] at h1
      rw [ordVal_mul S D' (zpow_ne_zero (-m) π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 (-m)]
      linarith
  have hf2_fwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.ordVal D' x) →
      (π.v ^ m * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' (π.v ^ m * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [ordVal_mul S D' (zpow_ne_zero m π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD']
      linarith
  have hf2_bwd : ∀ {x : K},
      (x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -(D + m • π.hyperplaneDiv 0) D' ≤ S.ordVal D' x) →
      (π.v ^ (-m) * x = 0 ∨ ∀ D', π.B 2 ≤ D'.1 → -D D' ≤ S.ordVal D' (π.v ^ (-m) * x)) := fun {x} hx => by
    by_cases hx0 : x = 0
    · exact Or.inl (by rw [hx0, mul_zero])
    · right; intro D' hUD'
      have h1 := hx.resolve_left hx0 D' hUD'
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD'] at h1
      rw [ordVal_mul S D' (zpow_ne_zero (-m) π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 (-m)]
      linarith
  have hu_inv : ∀ z : K, π.u ^ (-m) * (π.u ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.u_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hu_inv' : ∀ z : K, π.u ^ m * (π.u ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]
  have hv_inv : ∀ z : K, π.v ^ (-m) * (π.v ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.v_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hv_inv' : ∀ z : K, π.v ^ m * (π.v ^ (-m) * z) = z := fun z => by
    rw [← mul_assoc, ← zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]
  have huv_eq : laurEmbed π (mon C (-m) m) = π.u ^ (-m) * π.v ^ m := laurEmbed_mon π (-m) m
  refine
    { hom :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ m * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ m * x.1.val⟩, hf2_fwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.v ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.v ^ m * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mp x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ m * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      rw [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero]
                      exact h D' h0 h1 h2⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((nam4 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * x.1.val = π.u ^ m * x.1.val
            rw [nbA5, laurEmbed_mon, zpow_zero, mul_one]))
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((nam5 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * x.1.val = π.v ^ m * x.1.val
            rw [nbA6, laurEmbed_mon, zpow_zero, one_mul]))
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (KOver.ext (by
            change π.u ^ m * (laurEmbed π ((nam7 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * x.1.val) = π.v ^ m * x.1.val
            rw [nbA7, huv_eq, ← mul_assoc, ← mul_assoc, ← zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => Subtype.ext (KOver.ext (by
            change laurEmbed π ((naC6 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * x.1.val = π.u ^ m * x.1.val
            rw [nbe9, laurEmbed_mon, zpow_zero, mul_one])) }
      inv :=
        { f0 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f1 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h) x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          f2 := { toFun := fun x => ⟨⟨π.v ^ (-m) * x.1.val⟩, hf2_bwd x.2⟩,
                  map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.v ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.v ^ (-m) * x.1.val); ring)) }
          f01 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f02 := { toFun := fun x => ⟨x.1, (hf0 (fun _ h => h.1)).mpr x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          f12 := { toFun := fun x => ⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h => h.1) x.2⟩,
                   map_add' := fun _ _ => Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul' := fun r x => Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val) = laurEmbed π r.1 * (π.u ^ (-m) * x.1.val); ring)) }
          f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D' h0 h1 h2 => by
                      have h1' := h D' h0 h1 h2
                      rwa [Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero] at h1'⟩,
                    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          comm0_01 := fun _ => rfl
          comm1_01 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((nam4 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw [nbA5, laurEmbed_mon, zpow_zero, mul_one, hu_inv']))
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((nam5 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw [nbA6, laurEmbed_mon, zpow_zero, one_mul, hv_inv']))
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (KOver.ext (by
            change π.u ^ (-m) * x.1.val = laurEmbed π ((nam7 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw [nbA7, huv_eq, mul_assoc (π.u ^ (-m)), ← mul_assoc (π.v ^ m),
              ← zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => Subtype.ext (KOver.ext (by
            change x.1.val = laurEmbed π ((naC6 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw [nbe9, laurEmbed_mon, zpow_zero, mul_one, hu_inv'])) }
      left0 := fun _ => rfl
      left1 := fun _ => Subtype.ext (KOver.ext (hu_inv _))
      left2 := fun _ => Subtype.ext (KOver.ext (hv_inv _))
      left01 := fun _ => rfl
      left02 := fun _ => rfl
      left12 := fun _ => Subtype.ext (KOver.ext (hu_inv _))
      left012 := fun _ => rfl
      right0 := fun _ => rfl
      right1 := fun _ => Subtype.ext (KOver.ext (hu_inv' _))
      right2 := fun _ => Subtype.ext (KOver.ext (hv_inv' _))
      right01 := fun _ => rfl
      right02 := fun _ => rfl
      right12 := fun _ => Subtype.ext (KOver.ext (hu_inv' _))
      right012 := fun _ => rfl }
def twistCoh_QSheaf_iso{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(D:S.Div)(m:ℤ):
  P2CohIso (twistCoh (QSheaf π C₀ D) m) (QSheaf π C₀ (D+m•π.hyperplaneDiv 0)):=by
 have heq:D-Finsupp.single C₀ 1+m•π.hyperplaneDiv 0 =
   D+m•π.hyperplaneDiv 0-Finsupp.single C₀ 1:=by abel
 let eG:=twistCoh_OSheaf_iso π D m
 let eF:=twistCoh_OSheaf_iso π (D-Finsupp.single C₀ 1) m
 have h1:P2CohIso (twistCoh (QSheaf π C₀ D) m) (cokerCoh (twistHom (incDivHom π D C₀) m)):=
  twistCoh_cokerCoh_iso (incDivHom π D C₀) m
 have h2:P2CohIso (cokerCoh (twistHom (incDivHom π D C₀) m))
   (QSheaf π C₀ (D+m•π.hyperplaneDiv 0)):=
  cokerIsoOfIso (twistHom (incDivHom π D C₀) m) (incDivHom π (D+m•π.hyperplaneDiv 0) C₀) eG
   (fun x=>⟨⟨(eF.hom.f0 x).1,by rw[←heq];exact(eF.hom.f0 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f1 x).1,by rw[←heq];exact(eF.hom.f1 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f2 x).1,by rw[←heq];exact(eF.hom.f2 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f01 x).1,by rw[←heq];exact(eF.hom.f01 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f02 x).1,by rw[←heq];exact(eF.hom.f02 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f12 x).1,by rw[←heq];exact(eF.hom.f12 x).2⟩,rfl⟩)
   (fun x=>⟨⟨(eF.hom.f012 x).1,by rw[←heq];exact(eF.hom.f012 x).2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f0 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f1 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f2 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f01 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f02 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f12 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
   (fun x=>⟨eF.inv.f012 ⟨x.1,by rw[heq];exact x.2⟩,rfl⟩)
 exact h1.trans h2
theorem exists_serre_vanishing_OSheaf{S:SmoothProjSurface C K}(π:P2Projection S)(D:S.Div):
  ∃m₀:ℕ, ∀m:ℕ,m₀≤ m →
   Subsingleton (P2Coh.H1 (OSheaf π (D+(m:ℤ)•π.hyperplaneDiv 0))) ∧
   Subsingleton (P2Coh.H2 (OSheaf π (D+(m:ℤ)•π.hyperplaneDiv 0))):=by
 obtain⟨m₁,hm₁⟩:=exists_serre_vanishing_H1 (OSheaf π D)
 obtain⟨m₂,hm₂⟩:=exists_serre_vanishing_H2 (OSheaf π D)
 refine⟨(max m₁ m₂).toNat,fun m hm=> ?_⟩
 have hmZ1:m₁≤(m:ℤ):=le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
 have hmZ2:m₂≤(m:ℤ):=le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
 let e:=twistCoh_OSheaf_iso π D (m:ℤ)
 exact⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m:ℤ) hmZ1),
  e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m:ℤ) hmZ2)⟩
theorem exists_serre_vanishing_QSheaf{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(D:S.Div):
  ∃m₀:ℕ, ∀m:ℕ,m₀≤ m →
   Subsingleton (P2Coh.H1 (QSheaf π C₀ (D+(m:ℤ)•π.hyperplaneDiv 0))) ∧
   Subsingleton (P2Coh.H2 (QSheaf π C₀ (D+(m:ℤ)•π.hyperplaneDiv 0))):=by
 obtain⟨m₁,hm₁⟩:=exists_serre_vanishing_H1 (QSheaf π C₀ D)
 obtain⟨m₂,hm₂⟩:=exists_serre_vanishing_H2 (QSheaf π C₀ D)
 refine⟨(max m₁ m₂).toNat,fun m hm=> ?_⟩
 have hmZ1:m₁≤(m:ℤ):=le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
 have hmZ2:m₂≤(m:ℤ):=le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
 let e:=twistCoh_QSheaf_iso π C₀ D (m:ℤ)
 exact⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m:ℤ) hmZ1),
  e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m:ℤ) hmZ2)⟩
theorem exists_global_gen_divSpace{S:SmoothProjSurface C K}(π:P2Projection S)(D:S.Div):
  ∃k₀:ℕ, ∀m:ℕ,k₀≤ m →
   ∃(N:ℕ) (t:Fin N→divSpace S (D+(m:ℤ)•π.hyperplaneDiv 0)),
    ∀(a:Fin 3) (x:K),chartSectPred π a (D+(m:ℤ)•π.hyperplaneDiv 0) x →
     ∃c:Fin N→π.P a,x= ∑i,(c i).1*(t i).1:=by
 obtain⟨k₀,hk₀⟩:=exists_global_gen_charts (OSheaf π D)
 refine⟨k₀,fun m hm=> ?_⟩
 obtain⟨N,s,hspan0,hspan1,hspan2⟩:=hk₀ m hm
 let E:=D+(m:ℤ)•π.hyperplaneDiv 0
 let e:=twistCoh_OSheaf_iso π D (m:ℤ)
 let sE:Fin N→ P2Coh.H0 (OSheaf π E):=fun i=>e.H0_equiv (s i)
 let t:Fin N→divSpace S E:=fun i=>H0_OSheaf_equiv_divSpace π E (sE i)
 have ht_chart0:∀i,((sE i).1.1).1.val=(t i).1:=fun _=>rfl
 have ht_chart1:∀i,((sE i).1.2.1).1.val=(t i).1:=fun i=>by
  have hker:=LinearMap.mem_ker.mp (sE i).2
  exact sub_eq_zero.mp (congr_arg (fun z:(OSheaf π E).M01=>z.1.val) (congr_arg Prod.fst hker))
 have ht_chart2:∀i,((sE i).1.2.2).1.val=(t i).1:=fun i=>by
  have hker:=LinearMap.mem_ker.mp (sE i).2
  exact sub_eq_zero.mp (congr_arg (fun z:(OSheaf π E).M02=>z.1.val) (congr_arg (fun p=>p.2.1) hker))
 refine⟨N,t,fun a x hx=> ?_⟩
 fin_cases a
 · let y:(OSheaf π E).M0:=⟨⟨x⟩,hx⟩
   have hy_mem:e.inv.f0 y∈Submodule.span (A0 C) (Set.range fun i=>(s i).1.1):=by rw[hspan0];trivial
   rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
   obtain⟨c,hc⟩:=hy_mem
   refine⟨fun i=>equivP0 π (c i), ?_⟩
   have hEq:=congr_arg (fun z:(OSheaf π E).M0=>z.1.val) (by
    calc y=e.hom.f0 (e.inv.f0 y):=(e.right0 y).symm
     _=e.hom.f0 (∑i:Fin N,c i•(s i).1.1):=by
       rw[←hc,Finsupp.sum_fintype c (fun i a=>a•(s i).1.1) (fun _=>zero_smul _ _)]
     _= ∑i:Fin N,c i•(sE i).1.1:=by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
   change x=_ at hEq
   rw[hEq]
   have hval_sum:∀T:Finset (Fin N),
     ((∑i∈T,c i•(sE i).1.1:(OSheaf π E).M0)).1.val =
      ∑i∈T,(equivP0 π (c i)).1*(t i).1:=fun T=>by
    induction T using Finset.induction_on with
    | empty=>simp;rfl
    | insert i T hi ih=>
     rw[Finset.sum_insert hi,Finset.sum_insert hi]
     change (c i•(sE i).1.1).1.val+(∑j∈T,c j•(sE j).1.1:(OSheaf π E).M0).1.val=_
     rw[ih];congr 1
   exact hval_sum Finset.univ
 · let y:(OSheaf π E).M1:=⟨⟨x⟩,hx⟩
   have hy_mem:e.inv.f1 y∈Submodule.span (A1 C) (Set.range fun i=>(s i).1.2.1):=by rw[hspan1];trivial
   rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
   obtain⟨c,hc⟩:=hy_mem
   refine⟨fun i=>equivP1 π (c i), ?_⟩
   have hEq:=congr_arg (fun z:(OSheaf π E).M1=>z.1.val) (by
    calc y=e.hom.f1 (e.inv.f1 y):=(e.right1 y).symm
     _=e.hom.f1 (∑i:Fin N,c i•(s i).1.2.1):=by
       rw[←hc,Finsupp.sum_fintype c (fun i a=>a•(s i).1.2.1) (fun _=>zero_smul _ _)]
     _= ∑i:Fin N,c i•(sE i).1.2.1:=by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
   change x=_ at hEq
   rw[hEq]
   have hval_sum:∀T:Finset (Fin N),
     ((∑i∈T,c i•(sE i).1.2.1:(OSheaf π E).M1)).1.val =
      ∑i∈T,(equivP1 π (c i)).1*(t i).1:=fun T=>by
    induction T using Finset.induction_on with
    | empty=>simp;rfl
    | insert i T hi ih=>
     rw[Finset.sum_insert hi,Finset.sum_insert hi]
     change (c i•(sE i).1.2.1).1.val+(∑j∈T,c j•(sE j).1.2.1:(OSheaf π E).M1).1.val=_
     rw[ih];congr 1
     change laurEmbed π (c i).1*((sE i).1.2.1).1.val=(equivP1 π (c i)).1*(t i).1
     rw[ht_chart1];rfl
   exact hval_sum Finset.univ
 · let y:(OSheaf π E).M2:=⟨⟨x⟩,hx⟩
   have hy_mem:e.inv.f2 y∈Submodule.span (A2 C) (Set.range fun i=>(s i).1.2.2):=by rw[hspan2];trivial
   rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
   obtain⟨c,hc⟩:=hy_mem
   refine⟨fun i=>equivP2 π (c i), ?_⟩
   have hEq:=congr_arg (fun z:(OSheaf π E).M2=>z.1.val) (by
    calc y=e.hom.f2 (e.inv.f2 y):=(e.right2 y).symm
     _=e.hom.f2 (∑i:Fin N,c i•(s i).1.2.2):=by
       rw[←hc,Finsupp.sum_fintype c (fun i a=>a•(s i).1.2.2) (fun _=>zero_smul _ _)]
     _= ∑i:Fin N,c i•(sE i).1.2.2:=by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
   change x=_ at hEq
   rw[hEq]
   have hval_sum:∀T:Finset (Fin N),
     ((∑i∈T,c i•(sE i).1.2.2:(OSheaf π E).M2)).1.val =
      ∑i∈T,(equivP2 π (c i)).1*(t i).1:=fun T=>by
    induction T using Finset.induction_on with
    | empty=>simp;rfl
    | insert i T hi ih=>
     rw[Finset.sum_insert hi,Finset.sum_insert hi]
     change (c i•(sE i).1.2.2).1.val+(∑j∈T,c j•(sE j).1.2.2:(OSheaf π E).M2).1.val=_
     rw[ih];congr 1
     change laurEmbed π (c i).1*((sE i).1.2.2).1.val=(equivP2 π (c i)).1*(t i).1
     rw[ht_chart2];rfl
   exact hval_sum Finset.univ
end SurfaceSheafTwist
section SmoothCurveQSheaf
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def restrictDiv(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (D:S.Div):CurveRR7000.Divisor C (IsLocalRing.ResidueField E.1):=
 ∑D'∈D.support,
  if h:D'=E then 0
  else ∑P∈(finite_common_closedPt S h).toFinset.attach,
   Finsupp.single (e ⟨P.1,((finite_common_closedPt S h).mem_toFinset.mp P.2).2⟩)
    (D D'*(localInter S P.1 D' E:ℤ))
lemma restrictDiv_apply(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  {D:S.Div}(hnotE:E∉D.support)(P:{ P:S.toProjModel.ClosedPt // P.onDiv E }):
  restrictDiv S E e D (e P)= ∑D'∈D.support,D D'*(localInter S P.1 D' E:ℤ):=by
 unfold restrictDiv
 change (Finsupp.applyAddHom (e P)) _=_
 rw[map_sum]
 refine Finset.sum_congr rfl fun D' hD'=> ?_
 have hne:D'≠E:=fun hEq=>hnotE (hEq ▸ hD')
 rw[dite_eq_right hne,map_sum]
 by_cases hPD':P.1.onDiv D'
 · have hPmem:P.1∈(finite_common_closedPt S hne).toFinset:=
    (finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD',P.2⟩
   rw[Finset.sum_eq_single ⟨P.1,hPmem⟩
    (fun Q _ hQne=>by
     change Finsupp.single (e ⟨Q.1,_⟩) _ (e P)=0
     rw[Finsupp.single_eq_of_ne]
     intro hEq
     have hQeq:Q.1=P.1:=congr_arg (fun z:{ x:S.toProjModel.ClosedPt // x.onDiv E }=>z.1) (e.injective hEq).symm
     exact hQne (Subtype.ext hQeq))
    (fun h=>absurd (Finset.mem_attach _ _) h)]
   change Finsupp.single (e P) (D D'*(localInter S P.1 D' E:ℤ)) (e P)=_
   rw[Finsupp.single_eq_same]
 · rw[localInter_eq_zero_of_not_onDiv_left S P.1 hPD' E,Nat.cast_zero,mul_zero]
   refine Finset.sum_eq_zero fun Q _=> ?_
   change Finsupp.single (e ⟨Q.1,_⟩) _ (e P)=0
   rw[Finsupp.single_eq_of_ne]
   intro hEq
   have hQeq:Q.1=P.1:=congr_arg Subtype.val (e.injective hEq).symm
   exact hPD' (hQeq ▸ ((finite_common_closedPt S hne).mem_toFinset.mp Q.2).1)
private lemma deg_finset_sum(F L:Type*)[Field F][Field L]
  [Algebra (RatFunc F) L][Algebra F L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  {ι:Type*}(s:Finset ι)(f:ι→ CurveRR7000.Divisor F L):
  CurveRR7000.Divisor.deg F L (∑i∈s,f i)= ∑i∈s,CurveRR7000.Divisor.deg F L (f i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[Finset.sum_empty,Finset.sum_empty]
  exact CurveRR7000.Divisor.deg_zero F L
 | insert a s ha ih=>
  rw[Finset.sum_insert ha,Finset.sum_insert ha,CurveRR7000.Divisor.deg_add,ih]
private lemma place_ord_zpow(F L:Type*)[Field F][Field L]
  [Algebra (RatFunc F) L][Algebra F L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (v:CurveRR7000.Place F L){x:L}(hx:x≠0)(k:ℤ):
  CurveRR7000.Place.ord F L v (x^k)=k*CurveRR7000.Place.ord F L v x:=by
 have hnat:∀n:ℕ,CurveRR7000.Place.ord F L v (x^n)=(n:ℤ)*CurveRR7000.Place.ord F L v x:=fun n=>by
  induction n with
  | zero=>rw[pow_zero,CurveRR7000.Place.ord_one];simp
  | succ m ih=>
   rw[pow_succ,CurveRR7000.Place.ord_mul F L v (pow_ne_zero m hx) hx,ih]
   push_cast;ring
 cases k with
 | ofNat n=>
  change CurveRR7000.Place.ord F L v (x^(n:ℤ))=(n:ℤ)*CurveRR7000.Place.ord F L v x
  rw[zpow_natCast,hnat n]
 | negSucc n=>
  rw[zpow_negSucc,CurveRR7000.Place.ord_inv F L v (pow_ne_zero (n+1) hx),hnat (n+1)]
  change -(((n+1:ℕ):ℤ)*CurveRR7000.Place.ord F L v x)= -(↑(n+1):ℤ)*CurveRR7000.Place.ord F L v x;ring
lemma deg_restrictDiv(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  {D:S.Div}(hnotE:E∉D.support):
  CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D) =
   inter S D (Finsupp.single E 1):=by
 unfold restrictDiv
 rw[deg_finset_sum C (IsLocalRing.ResidueField E.1)]
 have hRHS:inter S D (Finsupp.single E 1)= ∑D'∈D.support,D D'*(primeInterDistinct S D' E:ℤ):=by
  conv_lhs=>rw[←Finsupp.sum_single D]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D' hD'=> ?_
  have hne:D'≠E:=fun hEq=>hnotE (hEq ▸ hD')
  rw[show Finsupp.single D' (D D')=D D'•Finsupp.single D' (1:ℤ) from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_single_single S D' E,primeInter_of_ne S hne];ring
 rw[hRHS]
 refine Finset.sum_congr rfl fun D' hD'=> ?_
 have hne:D'≠E:=fun hEq=>hnotE (hEq ▸ hD')
 rw[dite_eq_right hne,deg_finset_sum C (IsLocalRing.ResidueField E.1)]
 have hsum_att:(∑P∈(finite_common_closedPt S hne).toFinset.attach,
   CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
    (Finsupp.single (e ⟨P.1,((finite_common_closedPt S hne).mem_toFinset.mp P.2).2⟩)
     (D D'*(localInter S P.1 D' E:ℤ)))) =
   ∑P∈(finite_common_closedPt S hne).toFinset,D D'*(localInter S P D' E:ℤ):=by
  rw[←Finset.sum_attach (finite_common_closedPt S hne).toFinset]
  refine Finset.sum_congr rfl fun P _=> ?_
  rw[CurveRR7000.Divisor.deg_single,
   CurveRR7000.Place.deg_eq_one_of_isAlgClosed C (IsLocalRing.ResidueField E.1),Nat.cast_one,mul_one]
 rw[hsum_att, ←Finset.mul_sum, ←Nat.cast_sum]
 congr 1;unfold primeInterDistinct;rw[dite_eq_right hne]
omit [IsAlgClosed C] in
private lemma ordVal_pos_iff_res_zero(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {x:K}(hx:x≠0):
  0<S.ordVal E x↔ ∃h:x∈E.1,IsLocalRing.residue E.1 ⟨x,h⟩=0:=by
 constructor
 · intro hpos
   have h:=(dvrOrd_pos_iff E.1 hx).mp hpos
   exact⟨h.1,Ideal.Quotient.eq_zero_iff_mem.mpr h.2⟩
 · rintro ⟨hm,hres⟩
   exact(dvrOrd_pos_iff E.1 hx).mpr ⟨hm,Ideal.Quotient.eq_zero_iff_mem.mp hres⟩
private lemma smooth_localDivEq_unit_ord(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  {D:S.Div}(hnotE:E∉D.support)
  (P:{ P:S.toProjModel.ClosedPt // P.onDiv E }):
  ∃hmem:localDivEq S P.1 D∈E.1,
   IsLocalRing.residue E.1 ⟨localDivEq S P.1 D,hmem⟩≠0 ∧
   CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
    (IsLocalRing.residue E.1 ⟨localDivEq S P.1 D,hmem⟩)= -restrictDiv S E e D (e P):=by
 have hDE0:D E=0:=Finsupp.notMem_support_iff.mp hnotE
 have hld0:=localDivEq_ne_zero S P.1 D
 have hordE0:S.ordVal E (localDivEq S P.1 D)=0:=by rw[ordVal_localDivEq S P.1 D E P.2,hDE0,neg_zero]
 have hmem:localDivEq S P.1 D∈E.1:=(ordVal_nonneg_iff S E hld0).mp hordE0.ge
 have hne:IsLocalRing.residue E.1 ⟨localDivEq S P.1 D,hmem⟩≠0:=fun h0=>by
  have hpos:0<S.ordVal E (localDivEq S P.1 D):=
   (ordVal_pos_iff_res_zero S E hld0).mpr ⟨hmem,h0⟩
  omega
 refine⟨hmem,hne, ?_⟩
 rw[restrictDiv_apply S E e hnotE P]
 have hprod_ord:∀T:Finset S.toProjModel.PrimeDiv,E∉T →
   ∃(hm:(∏D'∈T,(localEq S P.1 D').1^(-D D'))∈E.1),
    IsLocalRing.residue E.1 ⟨∏D'∈T,(localEq S P.1 D').1^(-D D'),hm⟩≠0 ∧
    CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
     (IsLocalRing.residue E.1 ⟨∏D'∈T,(localEq S P.1 D').1^(-D D'),hm⟩) =
     ∑D'∈T,(-D D')*(localInter S P.1 D' E:ℤ):=fun T=>by
  induction T using Finset.induction_on with
  | empty=>
   intro _
   refine⟨E.1.one_mem,by change IsLocalRing.residue E.1 1≠0;rw[map_one];exact one_ne_zero, ?_⟩
   simp only[Finset.prod_empty,Finset.sum_empty]
   exact CurveRR7000.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
  | insert D' T hD'T ih=>
   intro hEn
   have hD'E:D'≠E:=fun hEq=>hEn (hEq ▸ Finset.mem_insert_self _ _)
   obtain⟨hmT,hresT,hordT⟩:=ih (fun h=>hEn (Finset.mem_insert_of_mem h))
   have hloc_ord0:S.ordVal E (localEq S P.1 D').1=0:=ordVal_localEq_ne S P.1 P.2 hD'E
   have hloc_ne0:=localEq_val_ne_zero S P.1 D'
   have hpow_ne0:(localEq S P.1 D').1^(-D D')≠0:=zpow_ne_zero _ hloc_ne0
   have hpow_ord0:S.ordVal E ((localEq S P.1 D').1^(-D D'))=0:=by
    rw[ordVal_zpow_S S E hloc_ne0 (-D D'),hloc_ord0,mul_zero]
   have hmPow:(localEq S P.1 D').1^(-D D')∈E.1:=(ordVal_nonneg_iff S E hpow_ne0).mp hpow_ord0.ge
   have hresLoc_ne0:IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩≠0:=fun h0=>by
    have hpos:=(ordVal_pos_iff_res_zero S E hloc_ne0).mpr ⟨P.2 (localEq S P.1 D').2,h0⟩
    omega
   have hresPow_gen:∀(k:ℤ) (hk:(localEq S P.1 D').1^k∈E.1),
     IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^k,hk⟩ =
      (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^k:=fun k=>by
    cases k with
    | ofNat n=>
     intro hk
     have heq:(⟨(localEq S P.1 D').1^(Int.ofNat n),hk⟩:E.1) =
       ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩^n:=
      Subtype.ext (by change (localEq S P.1 D').1^(n:ℤ)=_;rw[zpow_natCast,Subalgebra.coe_pow])
     rw[heq,map_pow]
     exact(zpow_natCast _ n).symm
    | negSucc n=>
     intro hk
     rw[show(IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^Int.negSucc n =
       ((IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩)^(n+1))⁻¹ from
      zpow_negSucc _ n]
     apply mul_right_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0)
     rw[inv_mul_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0), ←map_pow, ←map_mul]
     have h1:(⟨(localEq S P.1 D').1^Int.negSucc n,hk⟩:E.1) *
       ⟨(localEq S P.1 D').1,P.2 (localEq S P.1 D').2⟩^(n+1)=1:=by
      apply Subtype.ext;change (localEq S P.1 D').1^Int.negSucc n*(localEq S P.1 D').1^(n+1)=1
      rw[zpow_negSucc,inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)]
     rw[h1,map_one]
   have hresPow_eq:=hresPow_gen (-D D') hmPow
   have hresPow_ne0:IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^(-D D'),hmPow⟩≠0:=by
    rw[hresPow_eq];exact zpow_ne_zero _ hresLoc_ne0
   have hmIns:(∏x∈insert D' T,(localEq S P.1 x).1^(-D x))∈E.1:=by
    rw[Finset.prod_insert hD'T];exact E.1.mul_mem hmPow hmT
   have hresIns:IsLocalRing.residue E.1 ⟨∏x∈insert D' T,(localEq S P.1 x).1^(-D x),hmIns⟩ =
     IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1^(-D D'),hmPow⟩ *
     IsLocalRing.residue E.1 ⟨∏x∈T,(localEq S P.1 x).1^(-D x),hmT⟩:=by
    rw[←map_mul];congr 1;apply Subtype.ext;exact Finset.prod_insert hD'T
   refine⟨hmIns,by rw[hresIns];exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
   rw[hresIns,CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hresPow_ne0 hresT,
    hordT,hresPow_eq,place_ord_zpow C (IsLocalRing.ResidueField E.1) (e P) hresLoc_ne0 (-D D'),
    ←he_len P (localEq S P.1 D') (localEq_ne_zero S P.1 D') hloc_ord0,Finset.sum_insert hD'T]
   rfl
 obtain⟨hm,_,hord⟩:=hprod_ord D.support hnotE
 have hEq:(⟨localDivEq S P.1 D,hmem⟩:E.1)=⟨∏D'∈D.support,(localEq S P.1 D').1^(-D D'),hm⟩:=rfl
 rw[hEq,hord, ←Finset.sum_neg_distrib]
 exact Finset.sum_congr rfl fun D' _=>by ring
private lemma smooth_pt_lift_of_ord_nonneg(S:SmoothProjSurface C K)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  (P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(g:IsLocalRing.ResidueField E.1)
  (hg:g=0∨0≤CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g):
  ∃r:P.1.1,IsLocalRing.residue E.1 ⟨r.1,P.2 r.2⟩=g:=by
 rcases eq_or_ne g 0 with rfl | hg0
 · exact⟨0,map_zero _⟩
 · have hord_nn:0≤CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g:=hg.resolve_left hg0
   obtain⟨hdom,hdvr,φ,hφ_inj,hφ_mk,hfrac,_⟩:=smooth_local_dvr S E P.1 P.2 (hsmooth P.1 P.2)
   let I_P:Ideal P.1.1:=Ideal.span ({localEq S P.1 E}:Set P.1.1)
   let A_P:=P.1.1 ⧸ I_P
   let:Algebra A_P (IsLocalRing.ResidueField E.1):=φ.toRingHom.toAlgebra
   have:IsFractionRing A_P (IsLocalRing.ResidueField E.1):=hfrac
   obtain⟨a,b,hb_nzd,hgab⟩:=IsFractionRing.div_surjective (A:=A_P) g
   have hb0:b≠0:=nonZeroDivisors.ne_zero hb_nzd
   have ha0:a≠0:=fun h0=>hg0 (by rw[←hgab,h0,map_zero,zero_div])
   have hba_or:b∣a∨a∣b:=by
    obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible A_P
    obtain⟨na,ua,rfl⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain⟨nb,ub,rfl⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
    by_cases hle:nb≤na
    · left;refine⟨(ua:A_P)*(ub⁻¹:A_Pˣ)*ϖ^(na-nb), ?_⟩
      have:(ub:A_P)*ϖ^nb*((ua:A_P)*(ub⁻¹:A_Pˣ)*ϖ^(na-nb)) =
        ((ub:A_P)*(ub⁻¹:A_Pˣ))*(ua:A_P)*(ϖ^nb*ϖ^(na-nb)):=by ring
      rw[this,Units.mul_inv,one_mul, ←pow_add,Nat.add_sub_of_le hle]
    · right;refine⟨(ub:A_P)*(ua⁻¹:A_Pˣ)*ϖ^(nb-na), ?_⟩
      have:(ua:A_P)*ϖ^na*((ub:A_P)*(ua⁻¹:A_Pˣ)*ϖ^(nb-na)) =
        ((ua:A_P)*(ua⁻¹:A_Pˣ))*(ub:A_P)*(ϖ^na*ϖ^(nb-na)):=by ring
      rw[this,Units.mul_inv,one_mul, ←pow_add,Nat.add_sub_of_le (by omega)]
   rcases hba_or with ⟨c,rfl⟩ | ⟨t,rfl⟩
   · obtain⟨r,rfl⟩:=Ideal.Quotient.mk_surjective c
     refine⟨r, ?_⟩
     rw[←hφ_mk r, ←hgab,map_mul]
     have hφb0:algebraMap A_P (IsLocalRing.ResidueField E.1) b≠0:=(map_ne_zero_iff φ hφ_inj).mpr hb0
     exact(mul_div_cancel_left₀ _ hφb0).symm
   · by_cases ht_u:IsUnit t
     · obtain⟨u,rfl⟩:=ht_u
       obtain⟨r,hr⟩:=Ideal.Quotient.mk_surjective (u⁻¹:A_Pˣ).1
       refine⟨r, ?_⟩
       rw[←hφ_mk r,hr, ←hgab,map_mul]
       have hφa0:φ a≠0:=(map_ne_zero_iff φ hφ_inj).mpr ha0
       have hφu0:φ (u:A_P)≠0:=(map_ne_zero_iff φ hφ_inj).mpr u.ne_zero
       change φ (u⁻¹:A_Pˣ).1=φ a/(φ a*φ (u:A_P))
       rw[div_mul_eq_div_div,div_self hφa0,one_div]
       apply mul_right_cancel₀ hφu0
       rw[←map_mul,Units.inv_mul,map_one,inv_mul_cancel₀ hφu0]
     · exfalso
       obtain⟨rt,rfl⟩:=Ideal.Quotient.mk_surjective t
       have ht0:Ideal.Quotient.mk I_P rt≠0:=fun h0=>hb0 (by rw[h0,mul_zero])
       have hrt_ordE0:S.ordVal E rt.1=0:=by
        have hrt_notI:rt∉I_P:=fun h=>ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
        have hrt0:rt.1≠0:=fun h0=>hrt_notI (by rw[show rt=0 from Subtype.ext h0];exact I_P.zero_mem)
        have hnn:=(ordVal_nonneg_iff S E hrt0).mpr (P.2 rt.2)
        have hnotpos:¬ (0<S.ordVal E rt.1):=fun hpos=>hrt_notI (by
         dsimp only[I_P]
         rw[←localEq_span_of_onDiv S P.1 E P.2];exact((dvrOrd_pos_iff E.1 hrt0).mp hpos).2)
        omega
       have hrt_ne0:rt≠0:=fun h0=>ht0 (by rw[h0,map_zero])
       have hrt_m:rt∈maximalIdeal P.1.1:=by
        rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
        intro hu;exact ht_u (hu.map (Ideal.Quotient.mk I_P))
       have hlen_pos:1≤LocalSurface2D7000.localInterLength P.1.1 rt (localEq S P.1 E):=by
        have hspan_le:Ideal.span ({rt,localEq S P.1 E}:Set P.1.1)≤ maximalIdeal P.1.1:=by
         rw[Ideal.span_le];rintro z (rfl | rfl)
         · exact hrt_m
         · exact IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P.1 E P.2 ▸
            (primeDiv_comap_height_one S P.1 E P.2).1).ne_top (Ideal.subset_span rfl)
        have hnt:Nontrivial (P.1.1 ⧸ Ideal.span ({rt,localEq S P.1 E}:Set P.1.1)):=
         Ideal.Quotient.nontrivial_iff.mpr fun htop=>
          (IsLocalRing.maximalIdeal.isMaximal P.1.1).ne_top (eq_top_iff.mpr (htop ▸ hspan_le))
        have hfin:Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt,localEq S P.1 E}:Set P.1.1))≠ ⊤ :=
         LocalSurface2D7000.length_quotient_span_pair_ne_top hrt_ne0 (by
          intro p hp hp_ht ⟨hrt_p,hu_p⟩
          have hI_le:I_P≤p:=(Ideal.span_singleton_le_iff_mem _).mpr hu_p
          let qE:Ideal P.1.1:=(maximalIdeal E.1).comap (Subalgebra.inclusion P.2).toRingHom
          have hqE_info:=primeDiv_comap_height_one S P.1 E P.2
          have:qE.IsPrime:=hqE_info.1
          have hqE_eq_I:qE=I_P:=localEq_span_of_onDiv S P.1 E P.2
          have hp_lt:p< maximalIdeal P.1.1:=
           lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top)
            ((IsSmoothLocal2D.height_eq_one_iff p).mp hp_ht).2
          have hq_eq:qE=p:=IsSmoothLocal2D.eq_of_prime_lt_prime hqE_info.2.1 hp_lt (hqE_eq_I ▸ hI_le)
          have hrt_I:rt∈I_P:=hqE_eq_I ▸ hq_eq.symm ▸ hrt_p
          exact ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr hrt_I))
        have hposE:0<Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt,localEq S P.1 E}:Set P.1.1)):=
         Module.length_pos_iff.mpr hnt
        by_contra h0;push Not at h0
        unfold LocalSurface2D7000.localInterLength at h0
        have hzero:Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt,localEq S P.1 E}:Set P.1.1))=0:=by
         rw[←ENat.natCast_toNat hfin,Nat.lt_one_iff.mp h0];rfl
        exact(ne_of_gt hposE) hzero
       have hφa0:algebraMap A_P (IsLocalRing.ResidueField E.1) a≠0:=(map_ne_zero_iff φ hφ_inj).mpr ha0
       have hφt0:algebraMap A_P (IsLocalRing.ResidueField E.1) (Ideal.Quotient.mk I_P rt)≠0:=
        (map_ne_zero_iff φ hφ_inj).mpr ht0
       have hg_inv:g=(IsLocalRing.residue E.1 ⟨rt.1,P.2 rt.2⟩)⁻¹:=by
        rw[←hgab,map_mul,div_mul_eq_div_div,div_self hφa0,one_div, ←hφ_mk rt];rfl
       have hord_t:1≤CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
         (IsLocalRing.residue E.1 ⟨rt.1,P.2 rt.2⟩):=by
        rw[←he_len P rt hrt_ne0 hrt_ordE0];exact_mod_cast hlen_pos
       rw[hg_inv,CurveRR7000.Place.ord_inv C (IsLocalRing.ResidueField E.1) (e P)
        (by rw[←hφ_mk rt];exact hφt0)] at hord_nn
       omega
private lemma smooth_chart_lift_of_rrSpace{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  {D:S.Div}(hnotE:E∉D.support)
  (f:CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D))
  (a:Fin 3)(hBa:π.B a≤E.1):
  ∃(x:K) (_:chartSectPred π a D x) (hxE:x∈E.1),
   IsLocalRing.residue E.1 ⟨x,hxE⟩=f.1:=by
 have hDE0:D E=0:=Finsupp.notMem_support_iff.mp hnotE
 have hmemE:∀x:K,chartSectPred π a D x→x∈E.1:=fun x hx=>by
  by_cases hx0:x=0
  · rw[hx0];exact E.1.zero_mem
  · exact(ordVal_nonneg_iff S E hx0).mp (by have:=hx.resolve_left hx0 E hBa;rwa[hDE0,neg_zero] at this)
 let I_a:Ideal (π.B a):=
  { carrier:={b:π.B a | ∃(x:K)(hx:chartSectPred π a D x),
     IsLocalRing.residue E.1 ⟨x,hmemE x hx⟩=IsLocalRing.residue E.1 ⟨b.1,hBa b.2⟩*f.1}
    add_mem':=by
     rintro b₁ b₂ ⟨x₁,hx₁,h₁⟩ ⟨x₂,hx₂,h₂⟩
     refine⟨x₁+x₂,chartSectPred_add π a D hx₁ hx₂, ?_⟩
     have hadd1:IsLocalRing.residue E.1 ⟨x₁+x₂,hmemE (x₁+x₂) (chartSectPred_add π a D hx₁ hx₂)⟩ =
       IsLocalRing.residue E.1 ⟨x₁,hmemE x₁ hx₁⟩+IsLocalRing.residue E.1 ⟨x₂,hmemE x₂ hx₂⟩:=by
      change IsLocalRing.residue E.1 ((⟨x₁,hmemE x₁ hx₁⟩:E.1)+⟨x₂,hmemE x₂ hx₂⟩)=_
      exact map_add (IsLocalRing.residue E.1) _ _
     have hadd2:IsLocalRing.residue E.1 ⟨(b₁+b₂).1,hBa (b₁+b₂).2⟩ =
       IsLocalRing.residue E.1 ⟨b₁.1,hBa b₁.2⟩+IsLocalRing.residue E.1 ⟨b₂.1,hBa b₂.2⟩:=by
      change IsLocalRing.residue E.1 ((⟨b₁.1,hBa b₁.2⟩:E.1)+⟨b₂.1,hBa b₂.2⟩)=_
      exact map_add (IsLocalRing.residue E.1) _ _
     rw[hadd1,h₁,h₂,hadd2,add_mul]
    zero_mem':=⟨0,Or.inl rfl,by
     change IsLocalRing.residue E.1 0=IsLocalRing.residue E.1 0*f.1;simp⟩
    smul_mem':=by
     rintro r b ⟨x,hx,h⟩
     refine⟨r.1*x,chartSectPred_mul_B π a D r hx, ?_⟩
     have hm1:IsLocalRing.residue E.1 ⟨r.1*x,hmemE (r.1*x) (chartSectPred_mul_B π a D r hx)⟩ =
       IsLocalRing.residue E.1 ⟨r.1,hBa r.2⟩*IsLocalRing.residue E.1 ⟨x,hmemE x hx⟩:=by
      change IsLocalRing.residue E.1 ((⟨r.1,hBa r.2⟩:E.1)*⟨x,hmemE x hx⟩)=_
      exact map_mul (IsLocalRing.residue E.1) _ _
     have hm2:IsLocalRing.residue E.1 ⟨(r*b).1,hBa (r*b).2⟩ =
       IsLocalRing.residue E.1 ⟨r.1,hBa r.2⟩*IsLocalRing.residue E.1 ⟨b.1,hBa b.2⟩:=by
      change IsLocalRing.residue E.1 ((⟨r.1,hBa r.2⟩:E.1)*⟨b.1,hBa b.2⟩)=_
      exact map_mul (IsLocalRing.residue E.1) _ _
     rw[hm1,h,smul_eq_mul,hm2,mul_assoc] }
 have hIa_top:I_a= ⊤ := by
  by_contra hne_top
  obtain⟨m,hm_max,hI_le⟩:=Ideal.exists_le_maximal I_a hne_top
  obtain⟨P,hP_loc⟩:=π.closedPt_of_maximal_B a m hm_max
  have hBaP:π.B a≤P.1:=hP_loc.symm ▸ fun z hz=>le_locSubalgebra _ m hz
  have hm_eq:m=(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom:=by
   apply hm_max.eq_of_le (locSubalgebra_B_eq_closedPt π a P hBaP).1.ne_top
   intro z hz
   change (⟨z.1,hBaP z.2⟩:P.1)∈maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have hnu:=(mem_prime_iff_not_isUnit_locSubalgebra (π.B a) m z).mp hz
   apply hnu;obtain⟨u,hu'⟩:=hu
   exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(P.1)ˣ).1.1,hP_loc ▸ (u⁻¹:(P.1)ˣ).1.2⟩,Subtype.ext (by
    have h1:=congr_arg Subtype.val u.mul_inv
    have h2:u.1.1=z.1:=congr_arg Subtype.val hu'
    change z.1*(u⁻¹:(P.1)ˣ).1.1=1;rw[←h2];exact h1)⟩
  let q_E:Ideal (π.B a):=(maximalIdeal E.1).comap (Subalgebra.inclusion hBa).toRingHom
  have hqE_le_I:q_E≤I_a:=fun b hb=>⟨0,Or.inl rfl,by
   have hb0:IsLocalRing.residue E.1 ⟨b.1,hBa b.2⟩=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hb
   rw[hb0,zero_mul];exact map_zero _⟩
  have hqE_le:q_E≤ m:=le_trans hqE_le_I hI_le
  have hPE:P.onDiv E:=by
   obtain⟨_,_,hEloc⟩:=locSubalgebra_B_eq_primeDiv π a E hBa
   change P.1≤E.1;rw[hP_loc,hEloc]
   rintro z ⟨r,s,hs,rfl⟩;exact⟨r,s,fun hq=>hs (hqE_le hq),rfl⟩
  let P':{ P:S.toProjModel.ClosedPt // P.onDiv E }:=⟨P,hPE⟩
  obtain⟨hld_E,hld_res_ne0,hld_ord⟩:=smooth_localDivEq_unit_ord S E e he_len hnotE P'
  let g:IsLocalRing.ResidueField E.1:=f.1/IsLocalRing.residue E.1 ⟨localDivEq S P D,hld_E⟩
  have hg_ord:g=0∨0≤CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P') g:=by
   by_cases hf0:f.1=0
   · exact Or.inl (by simp[g,hf0])
   · right
     have hle:=(CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P') hf0 _).mp (f.2 (e P'))
     dsimp only[g]
     rw[CurveRR7000.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P') hf0 hld_res_ne0,hld_ord];omega
  obtain⟨r,hr_res⟩:=smooth_pt_lift_of_ord_nonneg S E hsmooth e he_len P' g hg_ord
  let y:K:=r.1*localDivEq S P D
  have hy_P:y=0∨ ∀D',P.onDiv D'→ -D D'≤S.ordVal D' y:=by
   by_cases hy0:y=0
   · exact Or.inl hy0
   · right;intro D' hPD'
     have hr0:r.1≠0:=left_ne_zero_of_mul hy0
     rw[ordVal_mul S D' hr0 (localDivEq_ne_zero S P D),ordVal_localDivEq S P D D' hPD']
     have hnn:=(ordVal_nonneg_iff S D' hr0).mpr (hPD' r.2);omega
  obtain⟨u,hu_notm,hu_sect⟩:=exists_clear_outside_pt π a P hBaP D y hy_P
  have hu_Ia:u∈I_a:=by
   refine⟨u.1*y,hu_sect, ?_⟩
   have heq:(⟨u.1*y,hmemE (u.1*y) hu_sect⟩:E.1) =
     ⟨u.1,hBa u.2⟩*(⟨r.1,hPE r.2⟩*⟨localDivEq S P D,hld_E⟩):=Subtype.ext rfl
   rw[heq,map_mul,map_mul,hr_res,div_mul_cancel₀ _ hld_res_ne0]
  exact hu_notm (show u∈(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le hu_Ia)
 have h1_Ia:(1:π.B a)∈I_a:=hIa_top ▸ Submodule.mem_top
 obtain⟨x,hx,hres⟩:=h1_Ia
 refine⟨x,hx,hmemE x hx, ?_⟩
 rw[hres];change IsLocalRing.residue E.1 1*f.1=f.1;rw[map_one,one_mul]
lemma H0_QSheaf_equiv_rrSpace{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.ClosedPt // P.onDiv E })(a:P.1.1),
   a≠0→ S.ordVal E a.1=0 →
    (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E):ℤ) =
     CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  {D:S.Div}(hnotE:E∉D.support):
  ∃Φ:P2Coh.H0 (QSheaf π E D) ≃ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D),
   ∀(g:divSpace S D),
    (Φ (P2Coh.H0_map (cokerProj (incDivHom π D E)) ((H0_OSheaf_equiv_divSpace π D).symm g))).1 =
     IsLocalRing.residue E.1 ⟨g.1,by
      by_cases hg0:g.1=0
      · rw[hg0];exact E.1.zero_mem
      · exact(ordVal_nonneg_iff S E hg0).mp (by
         have h:=(mem_divSpace_iff.mp g.2).resolve_left hg0 E
         rwa[Finsupp.notMem_support_iff.mp hnotE,neg_zero] at h)⟩:=by
 have hDE0:D E=0:=Finsupp.notMem_support_iff.mp hnotE
 have hmemE:∀(a:Fin 3) (hBa:π.B a≤E.1) (x:K),chartSectPred π a D x→x∈E.1:=fun a hBa x hx=>by
  by_cases hx0:x=0
  · rw[hx0];exact E.1.zero_mem
  · exact(ordVal_nonneg_iff S E hx0).mp (by have:=hx.resolve_left hx0 E hBa;rwa[hDE0,neg_zero] at this)
 have hres0_iff:∀(a:Fin 3) (hBa:π.B a≤E.1) (x:K) (hx:chartSectPred π a D x),
   IsLocalRing.residue E.1 ⟨x,hmemE a hBa x hx⟩=0↔
    chartSectPred π a (D-Finsupp.single E 1) x:=fun a hBa x hx=>by
  constructor
  · intro h0
    by_cases hx0:x=0
    · exact Or.inl hx0
    · right;intro D' hBa'
      by_cases hEq:D'=E
      · subst hEq
        have hpos:0<S.ordVal D' x:=(ordVal_pos_iff_res_zero S D' hx0).mpr ⟨hmemE a hBa x hx,h0⟩
        rw[Finsupp.sub_apply,Finsupp.single_eq_same,hDE0];omega
      · rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hEq,sub_zero]
        exact hx.resolve_left hx0 D' hBa'
  · intro hx'
    by_cases hx0:x=0
    · have:(⟨x,hmemE a hBa x hx⟩:E.1)=0:=Subtype.ext hx0;rw[this,map_zero]
    · have h1:=hx'.resolve_left hx0 E hBa
      rw[Finsupp.sub_apply,Finsupp.single_eq_same,hDE0] at h1
      exact((ordVal_pos_iff_res_zero S E hx0).mp (by omega)).2
 have hres_smul:∀(c:C) (x:K) (hx:x∈E.1) (hcx:algebraMap C K c*x∈E.1),
   IsLocalRing.residue E.1 ⟨algebraMap C K c*x,hcx⟩=c•IsLocalRing.residue E.1 ⟨x,hx⟩:=fun c x hx hcx=>by
  have hmul:(⟨algebraMap C K c*x,hcx⟩:E.1)=algebraMap C E.1 c*⟨x,hx⟩:=Subtype.ext rfl
  rw[hmul,map_mul,Algebra.smul_def];rfl
 let mkRes0 (hBa:π.B 0≤E.1):(QSheaf π E D).M0 →ₗ[C] IsLocalRing.ResidueField E.1:=
  Submodule.liftQ ((LinearMap.range (incDivHom π D E).f0).restrictScalars C)
   { toFun:=fun x=>IsLocalRing.residue E.1 ⟨x.1.val,hmemE 0 hBa x.1.val x.2⟩
     map_add':=fun _ _=>by rw[←map_add];rfl
     map_smul':=fun c x=>hres_smul c x.1.val _ _ }
   (by rintro _ ⟨y,rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 0 hBa y.1.val ((incDivHom π D E).f0 y).2).mpr y.2)
 let mkRes1 (hBa:π.B 1≤E.1):(QSheaf π E D).M1 →ₗ[C] IsLocalRing.ResidueField E.1:=
  Submodule.liftQ ((LinearMap.range (incDivHom π D E).f1).restrictScalars C)
   { toFun:=fun x=>IsLocalRing.residue E.1 ⟨x.1.val,hmemE 1 hBa x.1.val x.2⟩
     map_add':=fun _ _=>by rw[←map_add];rfl
     map_smul':=fun c x=>hres_smul c x.1.val _ _ }
   (by rintro _ ⟨y,rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 1 hBa y.1.val ((incDivHom π D E).f1 y).2).mpr y.2)
 let mkRes2 (hBa:π.B 2≤E.1):(QSheaf π E D).M2 →ₗ[C] IsLocalRing.ResidueField E.1:=
  Submodule.liftQ ((LinearMap.range (incDivHom π D E).f2).restrictScalars C)
   { toFun:=fun x=>IsLocalRing.residue E.1 ⟨x.1.val,hmemE 2 hBa x.1.val x.2⟩
     map_add':=fun _ _=>by rw[←map_add];rfl
     map_smul':=fun c x=>hres_smul c x.1.val _ _ }
   (by rintro _ ⟨y,rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 2 hBa y.1.val ((incDivHom π D E).f2 y).2).mpr y.2)
 have hagree_aux:∀(x y:K) (hx:x∈E.1) (hy:y∈E.1)
   (hd:x-y=0∨ -(D-Finsupp.single E (1:ℤ)) E≤S.ordVal E (x-y)),
   IsLocalRing.residue E.1 ⟨y,hy⟩=IsLocalRing.residue E.1 ⟨x,hx⟩:=fun x y hx hy hd=>by
  have hsub0:IsLocalRing.residue E.1 ⟨x-y,E.1.sub_mem hx hy⟩=0:=by
   rcases hd with h0 | hord
   · have:(⟨x-y,E.1.sub_mem hx hy⟩:E.1)=0:=Subtype.ext h0;rw[this,map_zero]
   · by_cases hxy0:x-y=0
     · have:(⟨x-y,E.1.sub_mem hx hy⟩:E.1)=0:=Subtype.ext hxy0;rw[this,map_zero]
     · rw[Finsupp.sub_apply,Finsupp.single_eq_same,hDE0] at hord
       exact((ordVal_pos_iff_res_zero S E hxy0).mp (by omega)).2
  have hsub_map:IsLocalRing.residue E.1 ⟨x,hx⟩-IsLocalRing.residue E.1 ⟨y,hy⟩=0:=by
   rw[←map_sub];exact hsub0
  exact(sub_eq_zero.mp hsub_map).symm
 have hagree01:∀(h0:π.B 0≤E.1) (h1:π.B 1≤E.1) (s:P2Coh.H0 (QSheaf π E D)),
   mkRes0 h0 s.1.1=mkRes1 h1 s.1.2.1:=fun h0 h1 s=>by
  obtain⟨x0,hx0⟩:=Submodule.Quotient.mk_surjective _ s.1.1
  obtain⟨x1,hx1⟩:=Submodule.Quotient.mk_surjective _ s.1.2.1
  have hker:=sub_eq_zero.mp (congr_arg Prod.fst (LinearMap.mem_ker.mp s.2))
  rw[←hx0, ←hx1] at hker ⊢
  change Submodule.Quotient.mk ((OSheaf π D).r1_01 x1)=Submodule.Quotient.mk ((OSheaf π D).r0_01 x0) at hker
  rw[Submodule.Quotient.eq] at hker
  obtain⟨y,hy⟩:=hker
  have hdiff:x1.1.val-x0.1.val=y.1.val:=(congr_arg (fun z:(OSheaf π D).M01=>z.1.val) hy).symm
  exact hagree_aux x1.1.val x0.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h0,h1⟩))
 have hagree02:∀(h0:π.B 0≤E.1) (h2:π.B 2≤E.1) (s:P2Coh.H0 (QSheaf π E D)),
   mkRes0 h0 s.1.1=mkRes2 h2 s.1.2.2:=fun h0 h2 s=>by
  obtain⟨x0,hx0⟩:=Submodule.Quotient.mk_surjective _ s.1.1
  obtain⟨x2,hx2⟩:=Submodule.Quotient.mk_surjective _ s.1.2.2
  have hker:=sub_eq_zero.mp (congr_arg (fun p=>p.2.1) (LinearMap.mem_ker.mp s.2))
  rw[←hx0, ←hx2] at hker ⊢
  change Submodule.Quotient.mk ((OSheaf π D).r2_02 x2)=Submodule.Quotient.mk ((OSheaf π D).r0_02 x0) at hker
  rw[Submodule.Quotient.eq] at hker
  obtain⟨y,hy⟩:=hker
  have hdiff:x2.1.val-x0.1.val=y.1.val:=(congr_arg (fun z:(OSheaf π D).M02=>z.1.val) hy).symm
  exact hagree_aux x2.1.val x0.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h0,h2⟩))
 have hagree12:∀(h1:π.B 1≤E.1) (h2:π.B 2≤E.1) (s:P2Coh.H0 (QSheaf π E D)),
   mkRes1 h1 s.1.2.1=mkRes2 h2 s.1.2.2:=fun h1 h2 s=>by
  obtain⟨x1,hx1⟩:=Submodule.Quotient.mk_surjective _ s.1.2.1
  obtain⟨x2,hx2⟩:=Submodule.Quotient.mk_surjective _ s.1.2.2
  have hker:=sub_eq_zero.mp (congr_arg (fun p=>p.2.2) (LinearMap.mem_ker.mp s.2))
  rw[←hx1, ←hx2] at hker ⊢
  change Submodule.Quotient.mk ((OSheaf π D).r2_12 x2)=Submodule.Quotient.mk ((OSheaf π D).r1_12 x1) at hker
  rw[Submodule.Quotient.eq] at hker
  obtain⟨y,hy⟩:=hker
  have hdiff:x2.1.val-x1.1.val=y.1.val:=(congr_arg (fun z:(OSheaf π D).M12=>z.1.val) hy).symm
  exact hagree_aux x2.1.val x1.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h1,h2⟩))
 have hcovE:π.B 0≤E.1∨π.B 1≤E.1∨π.B 2≤E.1:=by
  obtain⟨a,ha⟩:=π.cover_primeDiv E
  match a,ha with
  | 0,ha=>exact Or.inl ha
  | 1,ha=>exact Or.inr (Or.inl ha)
  | 2,ha=>exact Or.inr (Or.inr ha)
 let proj0:P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M0:=
  { toFun:=fun s=>s.1.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 let proj1:P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M1:=
  { toFun:=fun s=>s.1.2.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 let proj2:P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M2:=
  { toFun:=fun s=>s.1.2.2,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl }
 let toL:P2Coh.H0 (QSheaf π E D) →ₗ[C] IsLocalRing.ResidueField E.1:=
  if h0:π.B 0≤E.1 then (mkRes0 h0).comp proj0
  else if h1:π.B 1≤E.1 then (mkRes1 h1).comp proj1
  else (mkRes2 ((hcovE.resolve_left h0).resolve_left h1)).comp proj2
 have htoL0:∀(h0:π.B 0≤E.1) (s:P2Coh.H0 (QSheaf π E D)),toL s=mkRes0 h0 s.1.1:=fun h0 s=>by
  dsimp only[toL];rw[dite_eq_left h0];rfl
 have htoL1:∀(h1:π.B 1≤E.1) (s:P2Coh.H0 (QSheaf π E D)),toL s=mkRes1 h1 s.1.2.1:=fun h1 s=>by
  dsimp only[toL];split_ifs with h0
  · exact hagree01 h0 h1 s
  · rfl
 have htoL2:∀(h2:π.B 2≤E.1) (s:P2Coh.H0 (QSheaf π E D)),toL s=mkRes2 h2 s.1.2.2:=fun h2 s=>by
  dsimp only[toL];split_ifs with h0 h1
  · exact hagree02 h0 h2 s
  · exact hagree12 h1 h2 s
  · rfl
 have htoL_mem:∀s:P2Coh.H0 (QSheaf π E D),
   toL s∈CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D):=by
  intro s v
  let P:=e.symm v
  have heP:e P=v:=e.apply_symm_apply v
  rw[←heP]
  by_cases hf0:toL s=0
  · rw[hf0,map_zero];exact zero_le
  · rw[CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P) hf0]
    obtain⟨a,hBaP⟩:=π.cover_closedPt P.1
    have hBaE:π.B a≤E.1:=le_trans hBaP P.2
    have hex_x:∃(x:K) (hx:chartSectPred π a D x),
      toL s=IsLocalRing.residue E.1 ⟨x,hmemE a hBaE x hx⟩:=by
     fin_cases a
     · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.1
       exact⟨x.1.val,x.2,by rw[htoL0 hBaE s, ←hx];rfl⟩
     · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.2.1
       exact⟨x.1.val,x.2,by rw[htoL1 hBaE s, ←hx];rfl⟩
     · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.2.2
       exact⟨x.1.val,x.2,by rw[htoL2 hBaE s, ←hx];rfl⟩
    obtain⟨x,hx,hres_x⟩:=hex_x
    have hq_memP:x/localDivEq S P.1 D∈P.1.1:=div_localDivEq_mem π a P.1 hBaP D hx
    let qP:P.1.1:=⟨x/localDivEq S P.1 D,hq_memP⟩
    obtain⟨hld_E,hld_res_ne0,hld_ord⟩:=smooth_localDivEq_unit_ord S E e he_len hnotE P
    have hx_eq_mul:(⟨x,hmemE a hBaE x hx⟩:E.1)=⟨qP.1,P.2 qP.2⟩*⟨localDivEq S P.1 D,hld_E⟩:=
     Subtype.ext (div_mul_cancel₀ x (localDivEq_ne_zero S P.1 D)).symm
    have hres_mul:toL s=IsLocalRing.residue E.1 ⟨qP.1,P.2 qP.2⟩ *
      IsLocalRing.residue E.1 ⟨localDivEq S P.1 D,hld_E⟩:=by
     rw[hres_x,hx_eq_mul,map_mul]
    have hq_res_ne0:IsLocalRing.residue E.1 ⟨qP.1,P.2 qP.2⟩≠0:=fun h0=>
     hf0 (by rw[hres_mul,h0,zero_mul])
    have hq_ne0:qP≠0:=fun h0=>hq_res_ne0 (by
     have:(⟨qP.1,P.2 qP.2⟩:E.1)=0:=Subtype.ext (congr_arg (fun z:P.1.1=>z.1) h0)
     rw[this,map_zero])
    have hq_ordE0:S.ordVal E qP.1=0:=by
     have hq0:qP.1≠0:=fun h0=>hq_ne0 (Subtype.ext h0)
     have hnn:=(ordVal_nonneg_iff S E hq0).mpr (P.2 qP.2)
     have hnotpos:¬ (0<S.ordVal E qP.1):=fun hpos=>
      hq_res_ne0 ((ordVal_pos_iff_res_zero S E hq0).mp hpos).2
     omega
    have hq_ord_nn:0≤CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨qP.1,P.2 qP.2⟩):=by
     rw[←he_len P qP hq_ne0 hq_ordE0];exact Nat.cast_nonneg _
    rw[hres_mul,CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hq_res_ne0 hld_res_ne0,hld_ord]
    omega
 let toRR:P2Coh.H0 (QSheaf π E D) →ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D):=
  { toFun:=fun s=>⟨toL s,htoL_mem s⟩
    map_add':=fun _ _=>Subtype.ext (map_add toL _ _)
    map_smul':=fun _ _=>Subtype.ext (map_smul toL _ _) }
 have htoRR_inj:Function.Injective toRR:=by
  rw[injective_iff_map_eq_zero]
  intro s hs
  have hsL:toL s=0:=congr_arg Subtype.val hs
  have hkill:∀(a:Fin 3) (x:K), ¬ π.B a≤E.1→chartSectPred π a D x →
    chartSectPred π a (D-Finsupp.single E 1) x:=fun a x hnot hx=>
   hx.imp id fun h D' hBa'=>by
    have hne:D'≠E:=fun hEq=>hnot (hEq ▸ hBa')
    rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero]
    exact h D' hBa'
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.1
    rw[←hx];change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
    by_cases h0:π.B 0≤E.1
    · have h0':=htoL0 h0 s;rw[hsL, ←hx] at h0'
      exact⟨⟨x.1,(hres0_iff 0 h0 x.1.val x.2).mp h0'.symm⟩,rfl⟩
    · exact⟨⟨x.1,hkill 0 x.1.val h0 x.2⟩,rfl⟩
  · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.2.1
    rw[←hx];change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
    by_cases h1:π.B 1≤E.1
    · have h1':=htoL1 h1 s;rw[hsL, ←hx] at h1'
      exact⟨⟨x.1,(hres0_iff 1 h1 x.1.val x.2).mp h1'.symm⟩,rfl⟩
    · exact⟨⟨x.1,hkill 1 x.1.val h1 x.2⟩,rfl⟩
  · obtain⟨x,hx⟩:=Submodule.Quotient.mk_surjective _ s.1.2.2
    rw[←hx];change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
    by_cases h2:π.B 2≤E.1
    · have h2':=htoL2 h2 s;rw[hsL, ←hx] at h2'
      exact⟨⟨x.1,(hres0_iff 2 h2 x.1.val x.2).mp h2'.symm⟩,rfl⟩
    · exact⟨⟨x.1,hkill 2 x.1.val h2 x.2⟩,rfl⟩
 have htoRR_surj:Function.Surjective toRR:=by
  intro f
  have hchart_lift:=fun a hBa=>smooth_chart_lift_of_rrSpace π E hsmooth e he_len hnotE f a hBa
  have hdiff_mem:∀{a b:Fin 3} (ha:π.B a≤E.1) (hb:π.B b≤E.1)
    (xa xb:K)(hxa:chartSectPred π a D xa)(hxb:chartSectPred π b D xb)
    (hra:IsLocalRing.residue E.1 ⟨xa,hmemE a ha xa hxa⟩=f.1)
    (hrb:IsLocalRing.residue E.1 ⟨xb,hmemE b hb xb hxb⟩=f.1),
    xb-xa=0∨ ∀D',(π.B a≤D'.1∧π.B b≤D'.1)→ -(D-Finsupp.single E (1:ℤ)) D'≤S.ordVal D' (xb-xa):=
   fun ha hb xa xb hxa hxb hra hrb=>by
    by_cases hd0:xb-xa=0
    · exact Or.inl hd0
    · right;intro D' ⟨hDa,hDb⟩
      by_cases hDE:D'=E
      · subst hDE
        have hres_sub:IsLocalRing.residue D'.1 ⟨xb-xa,D'.1.sub_mem (hmemE _ hb xb hxb) (hmemE _ ha xa hxa)⟩=0:=by
         have:=map_sub (IsLocalRing.residue D'.1) ⟨xb,hmemE _ hb xb hxb⟩ ⟨xa,hmemE _ ha xa hxa⟩
         rw[hrb,hra,sub_self] at this;exact this
        have hpos:=(ordVal_pos_iff_res_zero S D' hd0).mpr ⟨_,hres_sub⟩
        rw[Finsupp.sub_apply,Finsupp.single_eq_same,hDE0];omega
      · rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hDE,sub_zero]
        have hordb:xb=0∨ -D D'≤S.ordVal D' xb:=hxb.imp id fun h=>h D' hDb
        have horda:xa=0∨ -D D'≤S.ordVal D' xa:=hxa.imp id fun h=>h D' hDa
        by_cases hbz:xb=0
        · rw[hbz,zero_sub,SurfaceCanonical7000.ordVal_neg];exact horda.resolve_left (by simpa[hbz] using hd0)
        · by_cases haz:xa=0
          · rw[haz,sub_zero];exact hordb.resolve_left hbz
          · rw[sub_eq_add_neg]
            exact le_trans (le_min (hordb.resolve_left hbz) (by rw[SurfaceCanonical7000.ordVal_neg];exact horda.resolve_left haz))
             (ordVal_add_ge_min S D' hbz (neg_ne_zero.mpr haz) (by rwa[←sub_eq_add_neg]))
  let q0:(QSheaf π E D).M0:=
   if h0:π.B 0≤E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 0 h0).choose⟩,(hchart_lift 0 h0).choose_spec.choose⟩ else 0
  let q1:(QSheaf π E D).M1:=
   if h1:π.B 1≤E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 1 h1).choose⟩,(hchart_lift 1 h1).choose_spec.choose⟩ else 0
  let q2:(QSheaf π E D).M2:=
   if h2:π.B 2≤E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 2 h2).choose⟩,(hchart_lift 2 h2).choose_spec.choose⟩ else 0
  have hglue:P2Coh.d0 (QSheaf π E D) (q0,q1,q2)=0:=by
   refine Prod.ext ?_ (Prod.ext ?_ ?_)
   · change (QSheaf π E D).r1_01 q1-(QSheaf π E D).r0_01 q0=0;rw[sub_eq_zero]
     by_cases h0:π.B 0≤E.1
     · by_cases h1:π.B 1≤E.1
       · simp only[q0,q1,h0,h1, ↓reduceDIte]
         change Submodule.Quotient.mk _=Submodule.Quotient.mk _
         rw[Submodule.Quotient.eq]
         exact⟨⟨⟨(hchart_lift 1 h1).choose-(hchart_lift 0 h0).choose⟩,
          hdiff_mem h0 h1 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 1 h1).choose_spec.choose
           (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
           (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec⟩,rfl⟩
       · have hsub01:∀q:(QSheaf π E D).M01,q=0:=fun q=>by
          obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
          change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
          refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD0,hD1⟩=> ?_⟩,rfl⟩
          have hne:D'≠E:=fun hEq=>h1 (hEq ▸ hD1)
          rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD0,hD1⟩
         exact(hsub01 _).trans (hsub01 _).symm
     · have hsub01:∀q:(QSheaf π E D).M01,q=0:=fun q=>by
        obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
        refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD0,hD1⟩=> ?_⟩,rfl⟩
        have hne:D'≠E:=fun hEq=>h0 (hEq ▸ hD0)
        rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD0,hD1⟩
       exact(hsub01 _).trans (hsub01 _).symm
   · change (QSheaf π E D).r2_02 q2-(QSheaf π E D).r0_02 q0=0;rw[sub_eq_zero]
     by_cases h0:π.B 0≤E.1
     · by_cases h2:π.B 2≤E.1
       · simp only[q0,q2,h0,h2, ↓reduceDIte]
         change Submodule.Quotient.mk _=Submodule.Quotient.mk _
         rw[Submodule.Quotient.eq]
         exact⟨⟨⟨(hchart_lift 2 h2).choose-(hchart_lift 0 h0).choose⟩,
          hdiff_mem h0 h2 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
           (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
           (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩,rfl⟩
       · have hsub02:∀q:(QSheaf π E D).M02,q=0:=fun q=>by
          obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
          change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
          refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD0,hD2⟩=> ?_⟩,rfl⟩
          have hne:D'≠E:=fun hEq=>h2 (hEq ▸ hD2)
          rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD0,hD2⟩
         exact(hsub02 _).trans (hsub02 _).symm
     · have hsub02:∀q:(QSheaf π E D).M02,q=0:=fun q=>by
        obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
        refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD0,hD2⟩=> ?_⟩,rfl⟩
        have hne:D'≠E:=fun hEq=>h0 (hEq ▸ hD0)
        rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD0,hD2⟩
       exact(hsub02 _).trans (hsub02 _).symm
   · change (QSheaf π E D).r2_12 q2-(QSheaf π E D).r1_12 q1=0;rw[sub_eq_zero]
     by_cases h1:π.B 1≤E.1
     · by_cases h2:π.B 2≤E.1
       · simp only[q1,q2,h1,h2, ↓reduceDIte]
         change Submodule.Quotient.mk _=Submodule.Quotient.mk _
         rw[Submodule.Quotient.eq]
         exact⟨⟨⟨(hchart_lift 2 h2).choose-(hchart_lift 1 h1).choose⟩,
          hdiff_mem h1 h2 _ _ (hchart_lift 1 h1).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
           (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
           (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩,rfl⟩
       · have hsub12:∀q:(QSheaf π E D).M12,q=0:=fun q=>by
          obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
          change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
          refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD1,hD2⟩=> ?_⟩,rfl⟩
          have hne:D'≠E:=fun hEq=>h2 (hEq ▸ hD2)
          rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD1,hD2⟩
         exact(hsub12 _).trans (hsub12 _).symm
     · have hsub12:∀q:(QSheaf π E D).M12,q=0:=fun q=>by
        obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk x=0;rw[Submodule.Quotient.mk_eq_zero]
        refine⟨⟨x.1,x.2.imp id fun h D' ⟨hD1,hD2⟩=> ?_⟩,rfl⟩
        have hne:D'≠E:=fun hEq=>h1 (hEq ▸ hD1)
        rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hne,sub_zero];exact h D' ⟨hD1,hD2⟩
       exact(hsub12 _).trans (hsub12 _).symm
  refine⟨⟨(q0,q1,q2),LinearMap.mem_ker.mpr hglue⟩,Subtype.ext ?_⟩
  rcases hcovE with h0 | h1 | h2
  · change toL ⟨(q0,q1,q2),_⟩=f.1
    rw[htoL0 h0];simp only[q0,h0, ↓reduceDIte]
    exact(hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
  · change toL ⟨(q0,q1,q2),_⟩=f.1
    rw[htoL1 h1];simp only[q1,h1, ↓reduceDIte]
    exact(hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
  · change toL ⟨(q0,q1,q2),_⟩=f.1
    rw[htoL2 h2];simp only[q2,h2, ↓reduceDIte]
    exact(hchart_lift 2 h2).choose_spec.choose_spec.choose_spec
 refine⟨LinearEquiv.ofBijective toRR ⟨htoRR_inj,htoRR_surj⟩,fun g=> ?_⟩
 rcases hcovE with h0 | h1 | h2
 · exact(htoL0 h0 _).trans rfl
 · exact(htoL1 h1 _).trans rfl
 · exact(htoL2 h2 _).trans rfl
theorem chi_QSheaf_zero_eq_one_sub_genus{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]:
  P2Coh.chi (QSheaf π E 0)=1-(CurveRR7000.genus C (IsLocalRing.ResidueField E.1):ℤ):=by
 obtain⟨e,_,he_len⟩:=SmoothAdjunction7000.smooth_place_bijection S E hsmooth
 obtain⟨a,hBaE⟩:=π.cover_primeDiv E
 obtain⟨m₀,hm₀⟩:=exists_serre_vanishing_QSheaf π E 0
 let d:ℤ:=inter S (π.hyperplaneDiv 0) (Finsupp.single E 1)
 have hd_pos:0<d:=π.inter_hyperplaneDiv_primeDiv_pos E
 let m:ℕ:=max m₀ (2*CurveRR7000.genus C (IsLocalRing.ResidueField E.1)+1)
 have hm_ge:m₀≤ m:=le_max_left _ _
 obtain⟨hH1_0,hH2_0⟩:=hm₀ m hm_ge
 rw[zero_add] at hH1_0 hH2_0
 have hlin:(m:ℤ)•π.hyperplaneDiv a=(m:ℤ)•π.hyperplaneDiv 0 +
   S.principalDiv ((π.y a/π.y 0)^m):=by
  have h1:=π.hyperplaneDiv_eq_add_principalDiv 0 a
  have hpow:S.principalDiv ((π.y a/π.y 0)^m)=(m:ℤ)•S.principalDiv (π.y a/π.y 0):=by
   ext D'
   rw[S.principalDiv_apply (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))),
    ordVal_pow S D' (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)) m,
    Finsupp.smul_apply,S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)),smul_eq_mul]
  rw[h1,smul_add,hpow]
 let eShift:=mulIsoQSheaf π E ((m:ℤ)•π.hyperplaneDiv 0) (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)))
 have hH1_a:Subsingleton (P2Coh.H1 (QSheaf π E ((m:ℤ)•π.hyperplaneDiv a))):=by
  rw[hlin];exact eShift.H1_equiv.toEquiv.subsingleton_congr.mpr hH1_0
 have hH2_a:Subsingleton (P2Coh.H2 (QSheaf π E ((m:ℤ)•π.hyperplaneDiv a))):=by
  rw[hlin];exact eShift.H2_equiv.toEquiv.subsingleton_congr.mpr hH2_0
 have hnotE:E∉((m:ℤ)•π.hyperplaneDiv a).support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.smul_apply,(π.hyperplaneDiv_eq_zero_iff a E).mpr hBaE,smul_zero]
 obtain⟨Φ,_⟩:=H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
 let Δ:=restrictDiv S E e ((m:ℤ)•π.hyperplaneDiv a)
 have hdegΔ:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ=(m:ℤ)*d:=by
  rw[deg_restrictDiv S E e hnotE,hlin,map_add,LinearMap.add_apply,
   inter_principalDiv_left S _,add_zero,map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 have hrr:=CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
 have hKsub_neg:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
   (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1)-Δ)<0:=by
  rw[CurveRR7000.Divisor.deg_sub,CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1),hdegΔ]
  have hm_gt:(2*CurveRR7000.genus C (IsLocalRing.ResidueField E.1)+1:ℤ)≤(m:ℤ):=by
   exact_mod_cast le_max_right m₀ _
  nlinarith
 have hrrK0:CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
   (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1)-Δ)=0:=
  CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
 have hfin0:(Module.finrank C (P2Coh.H0 (QSheaf π E ((m:ℤ)•π.hyperplaneDiv a))):ℤ) =
   (m:ℤ)*d+1-(CurveRR7000.genus C (IsLocalRing.ResidueField E.1):ℤ):=by
  rw[Φ.finrank_eq]
  change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ:ℤ)=_
  rw[hrrK0,hdegΔ] at hrr;omega
 have hchi_a:P2Coh.chi (QSheaf π E ((m:ℤ)•π.hyperplaneDiv a)) =
   (m:ℤ)*d+1-(CurveRR7000.genus C (IsLocalRing.ResidueField E.1):ℤ):=by
  unfold P2Coh.chi
  rw[Module.finrank_zero_of_subsingleton (M:=P2Coh.H1 _),
   Module.finrank_zero_of_subsingleton (M:=P2Coh.H2 _),hfin0];omega
 have hchi_step:=chi_QSheaf_add π E 0 ((m:ℤ)•π.hyperplaneDiv a)
 rw[zero_add,hlin,map_add,LinearMap.add_apply,inter_principalDiv_left S _,add_zero,
  map_zsmul,LinearMap.smul_apply,smul_eq_mul] at hchi_step
 rw[←hlin] at hchi_step
 linarith
lemma subsingleton_H2_OSheaf_of_dual_inter_neg{S:SmoothProjSurface C K}(π:P2Projection S)
  {M D:S.Div}(hM:∀E:S.Div,Module.finrank C (P2Coh.H2 (OSheaf π E))≤Module.finrank C (divSpace S (M-E)))
  (hneg:inter S (M-D) (π.hyperplaneDiv 0)<0):
  Subsingleton (P2Coh.H2 (OSheaf π D)):=by
 have hbot:divSpace S (M-D)= ⊥ := by
  rw[Submodule.eq_bot_iff];intro f hf
  by_contra hf0
  have heff:∀D',0≤(M-D+S.principalDiv f) D':=fun D'=>by
   have hord:=(mem_divSpace_iff.mp hf).resolve_left hf0 D'
   rw[Finsupp.add_apply,S.principalDiv_apply hf0];omega
  have hnn:=effective_inter_hyperplane_nonneg π heff
  rw[map_add,LinearMap.add_apply,inter_principalDiv_left S f,add_zero] at hnn
  omega
 have hfin0:Module.finrank C (P2Coh.H2 (OSheaf π D))=0:=by
  have hle:=hM D;rw[hbot,finrank_bot] at hle;omega
 have:FiniteDimensional C (P2Coh.H2 (OSheaf π D)):=P2CechCore7000.finiteDimensional_H2 _
 exact Module.finrank_zero_iff.mp hfin0
theorem castelnuovo_inductive_vanishing{S:SmoothProjSurface C K}(π:P2Projection S)
  (E:S.toProjModel.PrimeDiv)(hsmooth:IsSmoothCurve S E)
  (hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (hg0:CurveRR7000.genus C (IsLocalRing.ResidueField E.1)=0)
  (D:S.Div)(k:ℕ)(hk:inter S D (Finsupp.single E 1)=(k:ℤ))
  (hH1_base:Subsingleton (P2Coh.H1 (OSheaf π D)))
  (hH2_all:∀r:ℕ,r≤k→ Subsingleton (P2Coh.H2 (OSheaf π (D+(r:ℤ)•Finsupp.single E 1)))):
  (∀r:ℕ,r≤k→ Subsingleton (P2Coh.H1 (OSheaf π (D+(r:ℤ)•Finsupp.single E 1)))) ∧
  (∀r:ℕ,1≤r→ r≤k →
   Function.Surjective (P2Coh.H0_map (cokerProj (incDivHom π (D+(r:ℤ)•Finsupp.single E 1) E)))):=by
 obtain⟨e,_,he_len⟩:=SmoothAdjunction7000.smooth_place_bijection S E hsmooth
 have hchi0:P2Coh.chi (QSheaf π E 0)=1:=by
  rw[chi_QSheaf_zero_eq_one_sub_genus π E hsmooth,hg0];simp
 have hH1_Q:∀r:ℕ,r≤k →
   Subsingleton (P2Coh.H1 (QSheaf π E (D+(r:ℤ)•Finsupp.single E 1))):=by
  intro r hr
  let Dr:=D+(r:ℤ)•Finsupp.single E 1
  let sesR:=sesOfInj (incDivHom π Dr E)
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M0=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M1=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M2=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M01=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M02=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M12=>w.1) h))
   (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M012=>w.1) h))
  have hH2_Q:Subsingleton (P2Coh.H2 (QSheaf π E Dr)):=⟨fun q₁ q₂=>by
   obtain⟨a₁,rfl⟩:=P2Coh.H2_π_surj sesR q₁
   obtain⟨a₂,rfl⟩:=P2Coh.H2_π_surj sesR q₂
   rw[(hH2_all r hr).elim a₁ a₂]⟩
  obtain⟨ϖ,hϖ0,hϖ1⟩:=SurfaceInter7000.exists_ordVal_eq_one S E
  let g:K:=ϖ^(-Dr E)
  have hg_ne0:g≠0:=zpow_ne_zero _ hϖ0
  have hnotE:E∉(Dr+S.principalDiv g).support:=by
   rw[Finsupp.notMem_support_iff,Finsupp.add_apply,S.principalDiv_apply hg_ne0,
    ordVal_zpow_S S E hϖ0 (-Dr E),hϖ1];ring
  let eShift:=mulIsoQSheaf π E Dr hg_ne0
  obtain⟨Φ,_⟩:=H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
  let Δ:=restrictDiv S E e (Dr+S.principalDiv g)
  have hdegΔ:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ=(k:ℤ)-(r:ℤ):=by
   rw[deg_restrictDiv S E e hnotE,map_add,LinearMap.add_apply,inter_principalDiv_left S g,add_zero]
   dsimp only[Dr]
   rw[map_add,LinearMap.add_apply,hk,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2];ring
  have hrr:=CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
  have hKsub_neg:CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
    (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1)-Δ)<0:=by
   rw[CurveRR7000.Divisor.deg_sub,CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1),hg0,hdegΔ];omega
  have hrrK0:CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
    (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1)-Δ)=0:=
   CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
  have hh0:(Module.finrank C (P2Coh.H0 (QSheaf π E Dr)):ℤ)=(k:ℤ)-(r:ℤ)+1:=by
   rw[←eShift.H0_equiv.finrank_eq,Φ.finrank_eq]
   change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ:ℤ)=_
   rw[hrrK0,hdegΔ,hg0] at hrr;omega
  have hchi_Dr:P2Coh.chi (QSheaf π E Dr)=(k:ℤ)-(r:ℤ)+1:=by
   have hadd:=chi_QSheaf_add π E 0 Dr
   rw[zero_add,hchi0] at hadd
   have hinter:inter S Dr (Finsupp.single E 1)=(k:ℤ)-(r:ℤ):=by
    dsimp only[Dr]
    rw[map_add,LinearMap.add_apply,hk,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2];ring
   linarith
  have hfin1:Module.finrank C (P2Coh.H1 (QSheaf π E Dr))=0:=by
   unfold P2Coh.chi at hchi_Dr
   rw[Module.finrank_zero_of_subsingleton (M:=P2Coh.H2 (QSheaf π E Dr)),hh0] at hchi_Dr
   omega
  have:FiniteDimensional C (P2Coh.H1 (QSheaf π E Dr)):=P2CechCore7000.finiteDimensional_H1 _
  exact Module.finrank_zero_iff.mp hfin1
 have hH1_O:∀r:ℕ,r≤k →
   Subsingleton (P2Coh.H1 (OSheaf π (D+(r:ℤ)•Finsupp.single E 1))):=by
  intro r;induction r with
  | zero=>intro _;simpa using hH1_base
  | succ m ih=>
   intro hmk
   have hm_le:m≤k:=Nat.le_of_succ_le hmk
   have hprev:=ih hm_le
   have hQ:=hH1_Q (m+1) hmk
   let Dsucc:=D+((m+1:ℕ):ℤ)•Finsupp.single E 1
   have hsub_eq:Dsucc-Finsupp.single E 1=D+(m:ℤ)•Finsupp.single E 1:=by
    dsimp only[Dsucc];push_cast;rw[add_smul,one_smul];abel
   let sesM:=sesOfInj (incDivHom π Dsucc E)
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M0=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M1=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M2=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M01=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M02=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M12=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dsucc).M012=>w.1) h))
   refine⟨fun q₁ q₂=> ?_⟩
   suffices h0:∀q:P2Coh.H1 (OSheaf π Dsucc),q=0 by rw[h0 q₁,h0 q₂]
   intro q
   have hker:q∈LinearMap.ker (P2Coh.H1_map sesM.π):=by
    rw[LinearMap.mem_ker];exact hQ.elim _ 0
   rw[P2Coh.exact_H1B sesM] at hker
   obtain⟨a,rfl⟩:=hker
   have hsub_prev:Subsingleton (P2Coh.H1 (OSheaf π (Dsucc-Finsupp.single E 1))):=by
    rw[hsub_eq];exact hprev
   rw[hsub_prev.elim a 0,map_zero]
 refine⟨hH1_O,fun r hr1 hrk=> ?_⟩
 let Dr:=D+(r:ℤ)•Finsupp.single E 1
 have hsub_eq:Dr-Finsupp.single E 1=D+((r-1:ℕ):ℤ)•Finsupp.single E 1:=by
  dsimp only[Dr]
  have h1:(r:ℤ)=((r-1:ℕ):ℤ)+1:=by omega
  rw[h1,add_smul,one_smul];abel
 let sesR:=sesOfInj (incDivHom π Dr E)
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M0=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M1=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M2=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M01=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M02=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M12=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π Dr).M012=>w.1) h))
 have hprev_sub:Subsingleton (P2Coh.H1 (OSheaf π (Dr-Finsupp.single E 1))):=by
  rw[hsub_eq];exact hH1_O (r-1) (by omega)
 intro z
 have hker:z∈LinearMap.ker (P2Coh.delta0 sesR):=by
  rw[LinearMap.mem_ker];exact hprev_sub.elim _ 0
 rw[P2Coh.exact_H0D sesR] at hker
 exact hker
end SmoothCurveQSheaf
end
end SerreVanish7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace CastelnuovoLocal7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 ProjNoetherP27000 P2CechSerre7000 SurfaceAsympRR7000
section AlgIndepSmoothBase
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
private lemma exists_eq_algebraMap_of_isAlgebraic_field{C L:Type*} [Field C][IsAlgClosed C]
  [Field L][Algebra C L]{t:L}(ht:IsAlgebraic C t):
  ∃c:C,algebraMap C L c=t:=by
 have hint:IsIntegral C t:=ht.isIntegral
 have hdeg:(minpoly C t).degree=1:=
  IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
 have hndeg:(minpoly C t).natDegree=1:=Polynomial.natDegree_eq_of_degree_eq_some hdeg
 have hmon:(minpoly C t).Monic:=minpoly.monic hint
 have hlin:minpoly C t=Polynomial.X+Polynomial.C ((minpoly C t).coeff 0):=by
  conv_lhs=>rw[Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hndeg)]
  rw[←hndeg,Polynomial.coeff_natDegree,hmon.leadingCoeff,map_one,one_mul]
 have hev:=minpoly.aeval C t
 rw[hlin,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at hev
 exact⟨-(minpoly C t).coeff 0,by rw[map_neg];linear_combination -hev⟩
private lemma eq_maximalIdeal_of_length_one{R:Type*} [CommRing R][IsLocalRing R]
  {I:Ideal R}(hlen:Module.length R (R ⧸ I)=1):
  I=maximalIdeal R:=by
 have hI_ne_top:I≠ ⊤ := by
  intro htop
  have hsub:Subsingleton (R ⧸ I):=Ideal.Quotient.subsingleton_iff.mpr htop
  have hlen0:Module.length R (R ⧸ I)=0:=Module.length_eq_zero_iff.mpr hsub
  rw[hlen0] at hlen;exact zero_ne_one hlen
 have hI_le:I≤ maximalIdeal R:=IsLocalRing.le_maximalIdeal hI_ne_top
 by_contra hne
 have hlt:I< maximalIdeal R:=lt_of_le_of_ne hI_le hne
 let M:Submodule R (R ⧸ I):=Submodule.map I.mkQ (maximalIdeal R)
 have hM_ne_bot:M≠ ⊥ := by
  intro hbot
  obtain⟨z,hz_max,hz_notI⟩:=IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
  have hz_mem:I.mkQ z∈M:=Submodule.mem_map_of_mem hz_max
  rw[hbot,Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz_mem
  exact hz_notI hz_mem
 have hM_ne_top:M≠ ⊤ := by
  intro htop
  have h1:I.mkQ 1∈M:=htop.symm ▸ Submodule.mem_top
  obtain⟨z,hz_max,hz1⟩:=Submodule.mem_map.mp h1
  have hsub:1-z∈I:=by
   have h0:I.mkQ (1-z)=0:=by rw[map_sub,hz1,sub_self]
   exact(Submodule.Quotient.mk_eq_zero I).mp h0
  exact(maximalIdeal.isMaximal R).ne_top
   (Ideal.eq_top_of_isUnit_mem _ (by simpa using (maximalIdeal R).add_mem (hI_le hsub) hz_max) isUnit_one)
 have hlen_ge2:(2:ℕ∞)≤Module.length R (R ⧸ I):=by
  have hadd:=Module.length_eq_add_of_exact (f:=M.subtype) (g:=M.mkQ)
   M.injective_subtype M.mkQ_surjective (LinearMap.exact_subtype_mkQ M)
  have h1:(1:ℕ∞)≤Module.length R M:=
   Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hM_ne_bot))
  have hnt2:Nontrivial ((R ⧸ I) ⧸ M):=by
   have hex:∃y:R ⧸ I,y∉M:=by
    by_contra hall;push Not at hall
    exact hM_ne_top (eq_top_iff.mpr fun y _=>hall y)
   obtain⟨y,hy⟩:=hex
   exact⟨⟨M.mkQ y,0,fun h=>hy ((Submodule.Quotient.mk_eq_zero M).mp h)⟩⟩
  have h2:(1:ℕ∞)≤Module.length R ((R ⧸ I) ⧸ M):=
   Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr hnt2)
  rw[hadd]
  calc (2:ℕ∞)=1+1:=rfl
   _≤Module.length R M+Module.length R ((R ⧸ I) ⧸ M):=add_le_add h1 h2
 rw[hlen] at hlen_ge2
 exact absurd hlen_ge2 (by decide)
lemma exists_closedPt_onDiv_not_onDiv(S:SmoothProjSurface C K)
  {D E:S.toProjModel.PrimeDiv}(hDE:D≠E):
  ∃P:S.toProjModel.ClosedPt,P.onDiv D∧ ¬ P.onDiv E:=by
 obtain⟨j,pD,hpD_prime,_,hpD_nmax,hDO⟩:=D.2
 have:pD.IsPrime:=hpD_prime
 let A:=S.affineChart j
 have:Algebra.FiniteType C A:=S.affineChart_finiteType j
 have hjac:IsJacobsonRing A:=isJacobsonRing_of_finiteType (A:=C) (B:=A)
 let F:Finset S.toProjModel.ClosedPt:=(finite_common_closedPt S hDE).toFinset
 have hAjD:A≤D.1:=hDO.symm ▸ fun z hz=>le_locSubalgebra A pD hz
 have hex_a:∀P:S.toProjModel.ClosedPt,
   ∃a:A,a∉pD∧(∀(hAP:A≤P.1),a∈(maximalIdeal P.1).comap (Subalgebra.inclusion hAP).toRingHom):=by
  intro P
  by_cases hAP:A≤P.1
  · let mP:Ideal A:=(maximalIdeal P.1).comap (Subalgebra.inclusion hAP).toRingHom
    have hmP_not_le:¬ (mP≤pD):=by
     intro hle
     have hmP_max:mP.IsMaximal:=(P.eq_locSubalgebra_of_le j hAP).1
     exact hpD_nmax ((hmP_max.eq_of_le hpD_prime.ne_top hle) ▸ hmP_max)
    obtain⟨a,ha_mP,ha_not⟩:=IsConcreteLE.not_le_iff_exists.mp hmP_not_le
    exact⟨a,ha_not,fun _=>ha_mP⟩
  · exact⟨1,fun h1=>hpD_prime.ne_top (Ideal.eq_top_of_isUnit_mem pD h1 isUnit_one),
     fun h=>absurd h hAP⟩
 choose aP haP_not haP_mem using hex_a
 let prodA:A:= ∏P∈F,aP P
 have hprod_not:prodA∉pD:=by
  have hprod_not':∀T:Finset S.toProjModel.ClosedPt,(∏P∈T,aP P)∉pD:=fun T=>by
   induction T using Finset.induction_on with
   | empty=>
    rw[Finset.prod_empty]
    exact fun h1=>hpD_prime.ne_top (Ideal.eq_top_of_isUnit_mem pD h1 isUnit_one)
   | insert P T hPT ih=>
    rw[Finset.prod_insert hPT]
    intro hmem
    rcases hpD_prime.mem_or_mem hmem with h1 | h2
    · exact haP_not P h1
    · exact ih h2
  exact hprod_not' F
 have hrad_eq:pD.jacobson=pD:=hjac.out hpD_prime.isRadical
 have hnot_jac:prodA∉pD.jacobson:=hrad_eq.symm ▸ hprod_not
 rw[Ideal.jacobson,Ideal.mem_sInf] at hnot_jac
 push Not at hnot_jac
 obtain⟨m,⟨hpD_le_m,hm_max⟩,hprod_notm⟩:=hnot_jac
 have:m.IsPrime:=hm_max.isPrime
 let Q:S.toProjModel.ClosedPt:=⟨locSubalgebra A m,j,m,hm_max,rfl⟩
 have:IsLocalRing Q.1:=locSubalgebra_isLocalRing A m
 have hAQ:A≤Q.1:=fun z hz=>le_locSubalgebra A m hz
 have hQD:Q.onDiv D:=by
  change Q.1≤D.1
  rw[hDO]
  rintro z ⟨r,s,hs,rfl⟩
  exact⟨r,s,fun h=>hs (hpD_le_m h),rfl⟩
 refine⟨Q,hQD,fun hQE=> ?_⟩
 have hQ_memF:Q∈F:=(finite_common_closedPt S hDE).mem_toFinset.mpr ⟨hQD,hQE⟩
 have haQ_mem_comap:aP Q∈(maximalIdeal Q.1).comap (Subalgebra.inclusion hAQ).toRingHom:=haP_mem Q hAQ
 have hm_eq:m=(maximalIdeal Q.1).comap (Subalgebra.inclusion hAQ).toRingHom:=by
  apply hm_max.eq_of_le (Q.eq_locSubalgebra_of_le j hAQ).1.ne_top
  intro z hz
  change (⟨z.1,hAQ z.2⟩:Q.1)∈maximalIdeal Q.1
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  exact(mem_prime_iff_not_isUnit_locSubalgebra A m z).mp hz hu
 have haQ_m:aP Q∈m:=hm_eq.symm ▸ haQ_mem_comap
 have hdiv:aP Q∣prodA:=Finset.dvd_prod_of_mem aP hQ_memF
 obtain⟨c,hc⟩:=hdiv
 exact hprod_notm (hc ▸ m.mul_mem_right c haQ_m)
theorem algIndep_uv_of_blowup_dvr(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {u v:K}(hu0:u≠0)(hv0:v≠0)
  (hu1:S.ordVal E u=1)(hv1:S.ordVal E v=1)
  (ht_nc:IsLocalRing.residue E.1 ⟨v/u,(ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
   rw[SurfaceCanonical7000.ordVal_div S E hv0 hu0,hv1,hu1];omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField E.1))):
  AlgebraicIndependent C ![u,v]:=by
 rw[algebraicIndependent_iff]
 intro P hPev
 by_contra hP0
 have hsupp_ne:P.support.Nonempty:=MvPolynomial.support_nonempty.mpr hP0
 obtain⟨e₀,he₀_mem,he₀_min⟩:=Finset.exists_min_image P.support (fun e:Fin 2 →₀ ℕ=>e 0+e 1) hsupp_ne
 let m:ℕ:=e₀ 0+e₀ 1
 have hu_mem:u∈E.1:=(ordVal_nonneg_iff S E hu0).mp (by omega)
 have ht_mem:v/u∈E.1:=(ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
  rw[SurfaceCanonical7000.ordVal_div S E hv0 hu0,hv1,hu1];omega)
 have hu_res0:IsLocalRing.residue E.1 ⟨u,hu_mem⟩=0:=by
  have hpos:0<dvrOrd E.1 u:=by change 0<S.ordVal E u;omega
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hu0).mp hpos).2
 have hdiv0:(∑e∈P.support,algebraMap C K (P.coeff e)*u^(e 0+e 1-m)*(v/u)^(e 1))=0:=by
  have h1:(MvPolynomial.aeval (![u,v]:Fin 2→K) P)/u^m=0:=by rw[hPev,zero_div]
  rw[MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',div_eq_mul_inv,Finset.sum_mul] at h1
  rw[←h1]
  refine Finset.sum_congr rfl fun e he=> ?_
  rw[Fin.prod_univ_two]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one]
  have hle:m≤e 0+e 1:=he₀_min e he
  have hv_eq:v=u*(v/u):=(mul_div_cancel₀ v hu0).symm
  have hpow:u^e 0*v^e 1=u^m*(u^(e 0+e 1-m)*(v/u)^e 1):=by
   conv_lhs=>rw[hv_eq,mul_pow]
   rw[←mul_assoc, ←pow_add, ←mul_assoc, ←pow_add,Nat.add_sub_of_le hle]
  rw[←div_eq_mul_inv,hpow]
  field_simp [pow_ne_zero m hu0]
 let t:IsLocalRing.ResidueField E.1:=IsLocalRing.residue E.1 ⟨v/u,ht_mem⟩
 let Q:C[X]:= ∑e∈P.support.filter (fun e=>e 0+e 1=m),Polynomial.monomial (e 1) (P.coeff e)
 have hQ_eval:Polynomial.aeval t Q=0:=by
  have hterm_mem:∀e∈P.support,
    algebraMap C K (P.coeff e)*u^(e 0+e 1-m)*(v/u)^(e 1)∈E.1:=fun e _=>
   E.1.mul_mem (E.1.mul_mem (E.1.algebraMap_mem _) (E.1.pow_mem hu_mem _)) (E.1.pow_mem ht_mem _)
  have hsum_mem:(∑e∈P.support,algebraMap C K (P.coeff e)*u^(e 0+e 1-m)*(v/u)^(e 1))∈E.1:=
   E.1.sum_mem hterm_mem
  have hres_sum:IsLocalRing.residue E.1 ⟨_,hsum_mem⟩=0:=by
   have:(⟨_,hsum_mem⟩:E.1)=0:=Subtype.ext hdiv0
   rw[this,map_zero]
  have hres_expand:IsLocalRing.residue E.1 ⟨_,hsum_mem⟩ =
    ∑e∈P.support,
     algebraMap C (IsLocalRing.ResidueField E.1) (P.coeff e) *
      (IsLocalRing.residue E.1 ⟨u,hu_mem⟩)^(e 0+e 1-m)*t^(e 1):=by
   have h1:(⟨∑e∈P.support,algebraMap C K (P.coeff e)*u^(e 0+e 1-m)*(v/u)^(e 1),hsum_mem⟩:E.1) =
     ∑e∈P.support,algebraMap C E.1 (P.coeff e)*⟨u,hu_mem⟩^(e 0+e 1-m)*⟨v/u,ht_mem⟩^(e 1):=by
    apply Subtype.ext
    change _=(Subalgebra.val E.1) (∑e∈P.support,_)
    rw[map_sum]
    refine Finset.sum_congr rfl fun e _=> ?_
    simp
   rw[h1,map_sum]
   refine Finset.sum_congr rfl fun e _=> ?_
   rw[map_mul,map_mul,map_pow,map_pow];rfl
  rw[hres_expand] at hres_sum
  rw[←hres_sum]
  dsimp only[Q]
  rw[map_sum, ←Finset.sum_filter_add_sum_filter_not P.support (fun e=>e 0+e 1=m)]
  have hrest0: ∑e∈P.support.filter (fun e=> ¬ e 0+e 1=m),
    algebraMap C (IsLocalRing.ResidueField E.1) (P.coeff e) *
     (IsLocalRing.residue E.1 ⟨u,hu_mem⟩)^(e 0+e 1-m)*t^(e 1)=0:=by
   refine Finset.sum_eq_zero fun e he=> ?_
   obtain⟨heS,hne⟩:=Finset.mem_filter.mp he
   have hle:m≤e 0+e 1:=he₀_min e heS
   have hpos:0<e 0+e 1-m:=by omega
   rw[hu_res0,zero_pow (Nat.ne_of_gt hpos),mul_zero,zero_mul]
  rw[hrest0,add_zero]
  refine Finset.sum_congr rfl fun e he=> ?_
  obtain⟨_,hdeg⟩:=Finset.mem_filter.mp he
  rw[hdeg,Nat.sub_self,pow_zero,mul_one,Polynomial.aeval_monomial]
 have hQ_ne0:Q≠0:=by
  intro hQ0
  have hcoeff0:Q.coeff (e₀ 1)=0:=by rw[hQ0,Polynomial.coeff_zero]
  change Polynomial.lcoeff C (e₀ 1) Q=0 at hcoeff0
  dsimp only[Q] at hcoeff0
  rw[map_sum] at hcoeff0
  have hsingle:(∑e∈P.support.filter (fun e=>e 0+e 1=m),
     Polynomial.lcoeff C (e₀ 1) (Polynomial.monomial (e 1) (P.coeff e))) =
    Polynomial.lcoeff C (e₀ 1) (Polynomial.monomial (e₀ 1) (P.coeff e₀)):=
   Finset.sum_eq_single_of_mem e₀ (Finset.mem_filter.mpr ⟨he₀_mem,rfl⟩) fun e he hne=>by
    rw[Polynomial.lcoeff_apply,Polynomial.coeff_monomial]
    have h1ne:e 1≠e₀ 1:=fun h1=>hne (by
     ext i;fin_cases i
     · have hdeg:=(Finset.mem_filter.mp he).2;dsimp[m] at hdeg
       change e 0=e₀ 0;omega
     · exact h1)
    simp[h1ne]
  rw[hsingle,Polynomial.lcoeff_apply,Polynomial.coeff_monomial_same] at hcoeff0
  exact(MvPolynomial.mem_support_iff.mp he₀_mem) hcoeff0
 have ht_alg:IsAlgebraic C t:=⟨Q,hQ_ne0,hQ_eval⟩
 obtain⟨c,hc⟩:=exists_eq_algebraMap_of_isAlgebraic_field ht_alg
 exact ht_nc ⟨c,hc⟩
omit [IsAlgClosed C] in
theorem isSmoothLocal2D_locSubalgebra_uv{u v:K}(hind:AlgebraicIndependent C ![u,v]):
  let A0:Subalgebra C K:=Algebra.adjoin C ({u,v}:Set K)
  let uA:A0:=⟨u,Algebra.subset_adjoin (Set.mem_insert u {v})⟩
  let vA:A0:=⟨v,Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  let m0:Ideal A0:=Ideal.span ({uA,vA}:Set A0)
  ∃(hm0:m0.IsMaximal),
   letI:m0.IsPrime:=hm0.isPrime
   let Aloc:Subalgebra C K:=locSubalgebra A0 m0
   letI:IsLocalRing Aloc:=locSubalgebra_isLocalRing A0 m0
   LocalSurface2D7000.IsSmoothLocal2D Aloc ∧
   maximalIdeal Aloc=Ideal.span ({⟨u,le_locSubalgebra A0 m0 uA.2⟩,
    ⟨v,le_locSubalgebra A0 m0 vA.2⟩}:Set Aloc) ∧
   (∀z:Aloc, ∃c:C,z-algebraMap C Aloc c∈maximalIdeal Aloc) ∧
   (∀(K0:IntermediateField C K),K0=IntermediateField.adjoin C ({u,v}:Set K) →
    Aloc.toSubring≤K0.toSubring):=by
 intro A0 uA vA m0
 have hrange:(MvPolynomial.aeval (![u,v]:Fin 2→K)).range=A0:=by
  rw[MvPolynomial.aeval_range]
  congr 1
  rw[Set.range_eq_iff]
  refine⟨?_, ?_⟩
  · intro i;fin_cases i
    · exact Set.mem_insert u {v}
    · exact Set.mem_insert_of_mem u (Set.mem_singleton v)
  · rintro x (rfl | rfl)
    · exact⟨0,rfl⟩
    · exact⟨1,rfl⟩
 let ePoly:MvPolynomial (Fin 2) C ≃ₐ[C] A0:=
  (AlgEquiv.ofInjective (MvPolynomial.aeval (![u,v]:Fin 2→K))
   (algebraicIndependent_iff_injective_aeval.mp hind)).trans (Subalgebra.equivOfEq _ _ hrange)
 have hePoly_X0:ePoly (MvPolynomial.X 0)=uA:=Subtype.ext (by simp[ePoly,uA])
 have hePoly_X1:ePoly (MvPolynomial.X 1)=vA:=Subtype.ext (by simp[ePoly,vA])
 let ev0:A0 →ₐ[C] C:=(MvPolynomial.aeval (0:Fin 2→ C)).comp ePoly.symm.toAlgHom
 have hev0_ker:RingHom.ker ev0.toRingHom=m0:=by
  apply le_antisymm
  · intro a ha
    let P:=ePoly.symm a
    have ha_eq:a=ePoly P:=(ePoly.apply_symm_apply a).symm
    have hP0:MvPolynomial.aeval (0:Fin 2→ C) P=0:=ha
    have hconst0:P.coeff 0=0:=by
     rw[←MvPolynomial.constantCoeff_eq];simpa[MvPolynomial.aeval_zero] using hP0
    have hP_mem:P∈Ideal.span ({MvPolynomial.X 0,MvPolynomial.X 1}:Set (MvPolynomial (Fin 2) C)):=by
     rw[P.as_sum]
     refine Ideal.sum_mem _ fun e he=> ?_
     have he_ne0:e≠0:=fun h0=>by
      rw[h0] at he;exact(MvPolynomial.mem_support_iff.mp he) hconst0
     have hex:e 0≠0∨e 1≠0:=by
      by_contra h;push Not at h;apply he_ne0;ext i;fin_cases i
      · exact h.1
      · exact h.2
     rcases hex with h0 | h1
     · obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h0
       have hmul:MvPolynomial.monomial e (P.coeff e) =
         MvPolynomial.X 0*MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k,e 1]) (P.coeff e):=by
        rw[MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
        refine congr_arg (fun d=>MvPolynomial.monomial d (P.coeff e)) ?_
        ext i;fin_cases i
        · simp[hk,Nat.add_comm]
        · simp
       rw[hmul]
       exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
     · obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h1
       have hmul:MvPolynomial.monomial e (P.coeff e) =
         MvPolynomial.X 1*MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![e 0,k]) (P.coeff e):=by
        rw[MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
        refine congr_arg (fun d=>MvPolynomial.monomial d (P.coeff e)) ?_
        ext i;fin_cases i
        · simp
        · simp[hk,Nat.add_comm]
       rw[hmul]
       exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw[ha_eq]
    have hmap:Ideal.map ePoly.toRingHom (Ideal.span ({MvPolynomial.X 0,MvPolynomial.X 1}:Set _))=m0:=by
     rw[Ideal.map_span,Set.image_pair]
     change Ideal.span {ePoly (MvPolynomial.X 0),ePoly (MvPolynomial.X 1)}=m0
     rw[hePoly_X0,hePoly_X1]
    rw[←hmap]
    exact Ideal.mem_map_of_mem _ hP_mem
  · rw[Ideal.span_le]
    rintro a (rfl | rfl)
    · change MvPolynomial.aeval (0:Fin 2→ C) (ePoly.symm uA)=0
      rw[←hePoly_X0,ePoly.symm_apply_apply];simp
    · change MvPolynomial.aeval (0:Fin 2→ C) (ePoly.symm vA)=0
      rw[←hePoly_X1,ePoly.symm_apply_apply];simp
 have hev0_surj:Function.Surjective ev0.toRingHom:=fun c=>⟨algebraMap C A0 c,ev0.commutes c⟩
 have hm0:m0.IsMaximal:=by
  rw[←hev0_ker]
  exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hev0_surj
 have:m0.IsPrime:=hm0.isPrime
 let Aloc:Subalgebra C K:=locSubalgebra A0 m0
 let:Algebra A0 Aloc:=(Subalgebra.inclusion (le_locSubalgebra A0 m0)).toRingHom.toAlgebra
 have hnoethA0:IsNoetherianRing A0:=Algebra.FiniteType.isNoetherianRing C A0
 have hloc_isLoc:IsLocalization.AtPrime Aloc m0:=locSubalgebra_isLocalization A0 m0
 have:IsNoetherianRing Aloc:=locSubalgebra_isNoetherianRing A0 m0
 have:IsLocalRing Aloc:=locSubalgebra_isLocalRing A0 m0
 let uL:Aloc:=⟨u,le_locSubalgebra A0 m0 uA.2⟩
 let vL:Aloc:=⟨v,le_locSubalgebra A0 m0 vA.2⟩
 have hmax:maximalIdeal Aloc=Ideal.span ({uL,vL}:Set Aloc):=by
  have hmap:=IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ:=Aloc) m0
  rw[←hmap,Ideal.map_span,Set.image_pair];rfl
 have hresC:∀z:Aloc, ∃c:C,z-algebraMap C Aloc c∈maximalIdeal Aloc:=by
  intro z
  obtain⟨r,s,hs,hz⟩:=z.2
  have hsc0:ev0 s≠0:=fun h0=>hs (hev0_ker ▸ h0)
  let c:C:=ev0 r/ev0 s
  refine⟨c, ?_⟩
  have hnum_m0:r-algebraMap C A0 c*s∈m0:=by
   rw[←hev0_ker,RingHom.mem_ker]
   change ev0 (r-algebraMap C A0 c*s)=0
   rw[map_sub,map_mul,ev0.commutes,Algebra.algebraMap_self,RingHom.id_apply,
    div_mul_cancel₀ _ hsc0,sub_self]
  have hsub:z-algebraMap C Aloc c =
    (⟨(r-algebraMap C A0 c*s).1,le_locSubalgebra A0 m0 (r-algebraMap C A0 c*s).2⟩:Aloc) *
     ⟨(s.1)⁻¹,⟨1,s,hs,(one_div s.1).symm⟩⟩:=by
   apply Subtype.ext
   change z.1-algebraMap C K c=(r.1-algebraMap C K c*s.1)*s.1⁻¹
   have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact m0.zero_mem)
   rw[hz];field_simp [hs0]
  rw[hsub]
  have hmem_max:(⟨(r-algebraMap C A0 c*s).1,le_locSubalgebra A0 m0 (r-algebraMap C A0 c*s).2⟩:Aloc) ∈
    maximalIdeal Aloc:=by
   have hmap:=IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ:=Aloc) m0
   rw[←hmap]
   exact Ideal.mem_map_of_mem (algebraMap A0 Aloc) hnum_m0
  exact(maximalIdeal Aloc).mul_mem_right _ hmem_max
 let pX:Ideal C[X]:=Ideal.span ({Polynomial.X}:Set C[X])
 have hpX_prime:pX.IsPrime:=(Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
 have:pX.IsPrime:=hpX_prime
 let projV:A0 →+* C[X]:=(MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X])).toRingHom.comp ePoly.symm.toRingHom
 have hprojV_u:projV uA=0:=by
  change MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) (ePoly.symm uA)=0
  rw[←hePoly_X0,ePoly.symm_apply_apply];simp
 have hprojV_v:projV vA=Polynomial.X:=by
  change MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) (ePoly.symm vA)=Polynomial.X
  rw[←hePoly_X1,ePoly.symm_apply_apply];simp
 have hprojV_surj:Function.Surjective projV:=by
  intro q
  let P:MvPolynomial (Fin 2) C:=Polynomial.aeval (MvPolynomial.X 1) q
  refine⟨ePoly P, ?_⟩
  change MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) (ePoly.symm (ePoly P))=q
  rw[ePoly.symm_apply_apply]
  dsimp only[P]
  induction q using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add,map_add,ha,hb]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    map_mul,map_pow,AlgHom.commutes,MvPolynomial.aeval_X];rfl
 have hprojV_ker:RingHom.ker projV=Ideal.span ({uA}:Set A0):=by
  apply le_antisymm
  · intro a ha
    let P:=ePoly.symm a
    have ha_eq:a=ePoly P:=(ePoly.apply_symm_apply a).symm
    have hP0:MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) P=0:=ha
    have he0_pos:∀e∈P.support,e 0≠0:=by
     intro e he h0
     have hcoeff0:Polynomial.lcoeff C (e 1) (MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) P)=0:=by
      rw[hP0,map_zero]
     rw[MvPolynomial.aeval_def,MvPolynomial.eval₂_eq',map_sum] at hcoeff0
     rw[Finset.sum_eq_single e
      (fun e' he' hne=>by
       rw[Fin.prod_univ_two]
       simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Polynomial.lcoeff_apply]
       by_cases h0':e' 0=0
       · rw[h0',pow_zero,one_mul]
         change (Polynomial.C (P.coeff e')*Polynomial.X^e' 1).coeff (e 1)=0
         rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
         have h1ne:e' 1≠e 1:=fun h1=>hne (by ext i;fin_cases i<;>[exact h0'.trans h0.symm;exact h1])
         simp[h1ne]
       · rw[zero_pow h0',zero_mul,mul_zero,Polynomial.coeff_zero])
      (fun h=>absurd he h)] at hcoeff0
     rw[Fin.prod_univ_two] at hcoeff0
     simp only[Matrix.cons_val_zero,Matrix.cons_val_one,h0,pow_zero,one_mul,Polynomial.lcoeff_apply] at hcoeff0
     change (Polynomial.C (P.coeff e)*Polynomial.X^e 1).coeff (e 1)=0 at hcoeff0
     rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial_same] at hcoeff0
     exact(MvPolynomial.mem_support_iff.mp he) hcoeff0
    have hP_mem:P∈Ideal.span ({MvPolynomial.X 0}:Set (MvPolynomial (Fin 2) C)):=by
     rw[P.as_sum]
     refine Ideal.sum_mem _ fun e he=> ?_
     obtain⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (he0_pos e he)
     have hmul:MvPolynomial.monomial e (P.coeff e) =
       MvPolynomial.X 0*MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k,e 1]) (P.coeff e):=by
      rw[MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
      refine congr_arg (fun d=>MvPolynomial.monomial d (P.coeff e)) ?_
      ext i;fin_cases i
      · simp[hk,Nat.add_comm]
      · simp
     rw[hmul]
     exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw[ha_eq]
    have hmap:Ideal.map ePoly.toRingHom (Ideal.span ({MvPolynomial.X 0}:Set _))=Ideal.span ({uA}:Set A0):=by
     rw[Ideal.map_span,Set.image_singleton]
     change Ideal.span {ePoly (MvPolynomial.X 0)}=Ideal.span {uA}
     rw[hePoly_X0]
    rw[←hmap]
    exact Ideal.mem_map_of_mem _ hP_mem
  · rw[Ideal.span_singleton_le_iff_mem];exact hprojV_u
 have hprojV_m0:∀s:m0.primeCompl,IsUnit (algebraMap C[X] (Localization.AtPrime pX) (projV s.1)):=by
  intro ⟨s,hs⟩
  apply IsLocalization.map_units (Localization.AtPrime pX) (⟨projV s, ?_⟩:pX.primeCompl)
  intro hp
  have hp':projV s∈Ideal.span ({Polynomial.X}:Set C[X]):=hp
  rw[Ideal.mem_span_singleton] at hp'
  obtain⟨q,hq⟩:=hp'
  have hev_s:ev0 s=(projV s).coeff 0:=by
   let P:=ePoly.symm s
   have hs_eq:s=ePoly P:=(ePoly.apply_symm_apply s).symm
   rw[hs_eq]
   change MvPolynomial.aeval (0:Fin 2→ C) (ePoly.symm (ePoly P)) =
    (MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) (ePoly.symm (ePoly P))).coeff 0
   rw[ePoly.symm_apply_apply]
   induction P using MvPolynomial.induction_on' with
   | add a b ha hb=>rw[map_add,map_add,Polynomial.coeff_add,ha,hb]
   | monomial e c=>
    rw[MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
     Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
     Fin.prod_univ_two,Fin.prod_univ_two]
    simp only[Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.algebraMap_self,RingHom.id_apply]
    by_cases h0:e 0=0
    · by_cases h1:e 1=0
      · simp[h0,h1]
      · simp[h0,zero_pow h1,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Ne.symm h1]
    · simp[zero_pow h0]
  have hcoeff0:(projV s).coeff 0=0:=by rw[hq];simp
  exact hs (hev0_ker ▸ (hev_s.trans hcoeff0))
 let φLoc:Aloc →+* Localization.AtPrime pX:=
  IsLocalization.lift (M:=m0.primeCompl) (g:=(algebraMap C[X] (Localization.AtPrime pX)).comp projV) hprojV_m0
 have hφLoc_surj:Function.Surjective φLoc:=by
  intro y
  obtain⟨⟨a,⟨b,hb⟩⟩,hy⟩:=IsLocalization.mk'_surjective pX.primeCompl y
  dsimp only at hy;subst hy
  obtain⟨ra,rfl⟩:=hprojV_surj a
  obtain⟨rb,rfl⟩:=hprojV_surj b
  have hrb_notm0:rb∉m0:=fun hm=>by
   have h0:ev0 rb=0:=by change rb∈RingHom.ker ev0.toRingHom;rw[hev0_ker];exact hm
   have hcoeff:(projV rb).coeff 0=0:=by
    let P:=ePoly.symm rb
    have hrb_eq:rb=ePoly P:=(ePoly.apply_symm_apply rb).symm
    rw[hrb_eq] at h0 ⊢
    have h1:(MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) P).coeff 0 =
      MvPolynomial.aeval (0:Fin 2→ C) P:=by
     induction P using MvPolynomial.induction_on' with
     | add f g hf hg=>rw[map_add,map_add,Polynomial.coeff_add,hf,hg]
     | monomial e c=>
      rw[MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
       Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
       Fin.prod_univ_two,Fin.prod_univ_two]
      simp only[Pi.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.algebraMap_self,RingHom.id_apply]
      by_cases h0':e 0=0
      · by_cases h1':e 1=0
        · simp[h0',h1']
        · simp[h0',zero_pow h1',Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Ne.symm h1']
      · simp[zero_pow h0']
    change (MvPolynomial.aeval (![0,Polynomial.X]:Fin 2→ C[X]) (ePoly.symm (ePoly P))).coeff 0=0
    rw[ePoly.symm_apply_apply,h1]
    simpa[ev0] using h0
   exact hb (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hcoeff))
  refine⟨IsLocalization.mk' Aloc ra (⟨rb,hrb_notm0⟩:m0.primeCompl), ?_⟩
  rw[IsLocalization.lift_mk'_spec]
  change algebraMap C[X] (Localization.AtPrime pX) (projV ra) =
   algebraMap C[X] (Localization.AtPrime pX) (projV rb) *
    IsLocalization.mk' (Localization.AtPrime pX) (projV ra) ⟨projV rb,hb⟩
  exact(IsLocalization.mk'_spec' (Localization.AtPrime pX) (projV ra) ⟨projV rb,hb⟩).symm
 have hφLoc_ker:RingHom.ker φLoc=Ideal.span ({uL}:Set Aloc):=by
  apply le_antisymm
  · intro z hz
    obtain⟨⟨r,⟨s,hs⟩⟩,hzeq⟩:=IsLocalization.mk'_surjective m0.primeCompl z
    dsimp only at hzeq;subst hzeq
    have h0:algebraMap C[X] (Localization.AtPrime pX) (projV r)=0:=by
     have h1:=(IsLocalization.lift_mk'_spec (S:=Aloc) (M:=m0.primeCompl)
      (g:=(algebraMap C[X] (Localization.AtPrime pX)).comp projV) hprojV_m0
      r (φLoc (IsLocalization.mk' Aloc r ⟨s,hs⟩)) (⟨s,hs⟩:m0.primeCompl)).mp rfl
     rw[RingHom.mem_ker.mp hz,mul_zero] at h1
     exact h1
    have hpr0:projV r=0:=
     IsLocalization.injective (M:=pX.primeCompl) (Localization.AtPrime pX)
      (fun _ hx=>mem_nonZeroDivisors_of_ne_zero fun h=>hx (h ▸ pX.zero_mem))
      (h0.trans (map_zero _).symm)
    have hr_u:r∈Ideal.span ({uA}:Set A0):=hprojV_ker ▸ hpr0
    obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp hr_u
    have hz_eq:IsLocalization.mk' Aloc r ⟨s,hs⟩=uL*IsLocalization.mk' Aloc a ⟨s,hs⟩:=by
     rw[ha,show IsLocalization.mk' Aloc (uA*a) ⟨s,hs⟩ =
      algebraMap A0 Aloc uA*IsLocalization.mk' Aloc a ⟨s,hs⟩ from by
       rw[←IsLocalization.mk'_one (M:=m0.primeCompl) Aloc uA, ←IsLocalization.mk'_mul,one_mul]]
     rfl
    rw[hz_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change φLoc (algebraMap A0 Aloc uA)=0
    rw[IsLocalization.lift_eq,RingHom.comp_apply,hprojV_u,map_zero]
 let eQuot:(Aloc ⧸ Ideal.span ({uL}:Set Aloc)) ≃+* Localization.AtPrime pX:=
  (Ideal.quotEquivOfEq hφLoc_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφLoc_surj)
 have:IsDomain (Aloc ⧸ Ideal.span ({uL}:Set Aloc)):=eQuot.toMulEquiv.isDomain (Localization.AtPrime pX)
 have hDVR_pX:IsDiscreteValuationRing (Localization.AtPrime pX):=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C[X]
   (fun h=>Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)) (Localization.AtPrime pX)
 have hDVR_quot:IsDiscreteValuationRing (Aloc ⧸ Ideal.span ({uL}:Set Aloc)):=
  LocalSurface2D7000.IsSmoothLocal2D.dvr_of_ringEquiv eQuot.symm
 have huL_ne0:uL≠0:=fun h0=>by
  have hu0:u=0:=congr_arg Subtype.val h0
  have:=(algebraicIndependent_iff.mp hind) (MvPolynomial.X 0) (by simp[hu0])
  exact MvPolynomial.X_ne_zero 0 this
 have hsmooth:LocalSurface2D7000.IsSmoothLocal2D Aloc:=
  ⟨⟨uL,vL,huL_ne0,hmax,inferInstance,hDVR_quot⟩⟩
 refine⟨hm0,hsmooth,hmax,hresC,fun K0 hK0=> ?_⟩
 subst hK0
 rintro x ⟨r,s,_,rfl⟩
 have hA0_le:A0.toSubring≤(IntermediateField.adjoin C ({u,v}:Set K)).toSubring:=by
  intro y hy
  refine Algebra.adjoin_induction ?_ (fun c=>IntermediateField.algebraMap_mem _ c)
   (fun _ _ _ _ h1 h2=>add_mem h1 h2) (fun _ _ _ _ h1 h2=>mul_mem h1 h2) hy
  intro z hz;exact IntermediateField.subset_adjoin C _ hz
 exact IntermediateField.div_mem _ (hA0_le r.2) (hA0_le s.2)
end AlgIndepSmoothBase
section SeparabilityFromJac
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
omit [IsAlgClosed C] in
private lemma derivation_eq_linComb_derX_derZ(D:Derivation C K K)(x:K):
  D x=D (algebraMap (K0Field C) K (K0Field.X0 C))*SurfaceCanonical7000.derX C K x +
   D (algebraMap (K0Field C) K (K0Field.z0 C))*SurfaceCanonical7000.derZ C K x:=by
 let Δ:Derivation C K K:=
  D-D (algebraMap (K0Field C) K (K0Field.X0 C))•SurfaceCanonical7000.derX C K -
    D (algebraMap (K0Field C) K (K0Field.z0 C))•SurfaceCanonical7000.derZ C K
 suffices hΔ:∀y:K,Δ y=0 by
  have h:=hΔ x
  change D x-D (algebraMap (K0Field C) K (K0Field.X0 C))*SurfaceCanonical7000.derX C K x -
   D (algebraMap (K0Field C) K (K0Field.z0 C))*SurfaceCanonical7000.derZ C K x=0 at h
  linear_combination h
 have hΔX:Δ (algebraMap (K0Field C) K (K0Field.X0 C))=0:=by
  change D _-D _*SurfaceCanonical7000.derX C K _-D _*SurfaceCanonical7000.derZ C K _=0
  rw[SurfaceCanonical7000.derX_X0,SurfaceCanonical7000.derZ_X0];ring
 have hΔZ:Δ (algebraMap (K0Field C) K (K0Field.z0 C))=0:=by
  change D _-D _*SurfaceCanonical7000.derX C K _-D _*SurfaceCanonical7000.derZ C K _=0
  rw[SurfaceCanonical7000.derX_z0,SurfaceCanonical7000.derZ_z0];ring
 have hΔ_RatX:∀r:RatFunc C,Δ (algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) r))=0:=by
  have hpolyX:∀p:C[X],Δ (algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) p)))=0:=fun p=>by
   induction p using Polynomial.induction_on' with
   | add a b ha hb=>rw[map_add,map_add,map_add,map_add,ha,hb,add_zero]
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,
     Derivation.leibniz,Derivation.leibniz_pow]
    have hc:algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) (Polynomial.C c))) =
      algebraMap C K c:=by
     have h1:algebraMap C[X] (RatFunc C) (Polynomial.C c)=algebraMap C (RatFunc C) c:=rfl
     rw[h1, ←IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C),
      ←IsScalarTower.algebraMap_apply C (K0Field C) K]
    have hX:algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) Polynomial.X)) =
      algebraMap (K0Field C) K (K0Field.X0 C):=rfl
    rw[hc,Derivation.map_algebraMap,hX,hΔX];simp
  intro r
  obtain⟨num,den,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
  rw[map_div₀,map_div₀,Derivation.leibniz_div,hpolyX num,hpolyX den];simp
 have hΔ_K0:∀a:K0Field C,Δ (algebraMap (K0Field C) K a)=0:=by
  let φ:RatFunc (RatFunc C) →+* K:=(algebraMap (K0Field C) K).comp (K0Field.equivRatFunc C).symm.toRingHom
  have hpolyZ:∀p:(RatFunc C)[X],
    Δ (φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) p))=0:=fun p=>by
   induction p using Polynomial.induction_on' with
   | add a b ha hb=>rw[map_add,map_add,map_add,ha,hb,add_zero]
   | monomial n r=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,
     Derivation.leibniz,Derivation.leibniz_pow]
    have hr:φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C r)) =
      algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) r):=by
     change algebraMap (K0Field C) K ((K0Field.equivRatFunc C).symm (algebraMap (RatFunc C) (RatFunc (RatFunc C)) r))=_
     rw[(K0Field.equivRatFunc C).symm.commutes]
    have hZ:φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X) =
      algebraMap (K0Field C) K (K0Field.z0 C):=rfl
    rw[hr,hΔ_RatX r,hZ,hΔZ];simp
  intro a
  obtain⟨num,den,_,hdiv⟩:=IsFractionRing.div_surjective (A:=(RatFunc C)[X]) (K0Field.equivRatFunc C a)
  have ha_eq:algebraMap (K0Field C) K a =
    φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) num) /
    φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) den):=by
   rw[←map_div₀,hdiv]
   change algebraMap (K0Field C) K a=algebraMap (K0Field C) K ((K0Field.equivRatFunc C).symm (K0Field.equivRatFunc C a))
   rw[AlgEquiv.symm_apply_apply]
  rw[ha_eq,Derivation.leibniz_div,hpolyZ num,hpolyZ den];simp
 intro y
 let p:Polynomial (K0Field C):=minpoly (K0Field C) y
 have hp_sep:p.Separable:=Algebra.IsSeparable.isSeparable (K0Field C) y
 have hpy0:Polynomial.aeval y p=0:=minpoly.aeval (K0Field C) y
 have hΔ_aeval:∀q:Polynomial (K0Field C),
   Δ (Polynomial.aeval y q)=Polynomial.aeval y q.derivative*Δ y:=fun q=>by
  induction q using Polynomial.induction_on' with
  | add f g hf hg=>rw[map_add,map_add,Polynomial.derivative_add,map_add,hf,hg,add_mul]
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
    Derivation.leibniz,hΔ_K0 c,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    Derivation.leibniz_pow]
   cases n with
   | zero=>simp
   | succ k=>
    rw[Nat.add_sub_cancel,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
     map_mul,map_natCast]
    simp only[nsmul_eq_mul,smul_eq_mul];ring
 have hmul0:Polynomial.aeval y p.derivative*Δ y=0:=by
  rw[←hΔ_aeval p,hpy0,map_zero]
 have hder_ne0:Polynomial.aeval y p.derivative≠0:=by
  intro h0
  have hdvd:p∣p.derivative:=minpoly.dvd (K0Field C) y h0
  have hcop:IsCoprime p p.derivative:=hp_sep
  obtain⟨a,b,hab⟩:=hcop
  obtain⟨c,hc⟩:=hdvd
  have hunit:IsUnit p:=isUnit_iff_exists_inv.mpr ⟨a+b*c,by linear_combination hab-b*hc⟩
  exact(minpoly.irreducible (Algebra.IsIntegral.isIntegral y)).not_isUnit hunit
 exact(mul_eq_zero.mp hmul0).resolve_left hder_ne0
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma exists_p_power_step_of_not_isSeparable
  (K0:IntermediateField C K)[FiniteDimensional K0 K]
  (hnot:¬ Algebra.IsSeparable K0 K):
  let p:ℕ:=ringChar K
  ∃(_:Nat.Prime p) (_:CharP K p) (F:IntermediateField K0 K) (β:K) (hβp:β^p∈F),
   minpoly F β=(Polynomial.X:Polynomial F)^p-Polynomial.C (⟨β^p,hβp⟩:F) ∧
   IntermediateField.adjoin F ({β}:Set K)= ⊤ := by
 have hchar_pos:0<ringChar K:=by
  by_contra h0;push Not at h0
  have hrc0:ringChar K=0:=Nat.le_zero.mp h0
  have hcp0:CharP K 0:=hrc0 ▸ ringChar.charP K
  have hc0:CharZero K:=CharP.charP_to_charZero K
  have:CharZero K0:=charZero_of_injective_algebraMap (algebraMap ℚ K0).injective
  exact hnot inferInstance
 let p:ℕ:=ringChar K
 have hp_char:CharP K p:=ringChar.charP K
 have:NeZero p:=⟨Nat.ne_of_gt hchar_pos⟩
 have:Fact (Nat.Prime p):=CharP.char_is_prime_of_pos K p
 have hp_prime:Nat.Prime p:=Fact.out
 let Ks:=separableClosure K0 K
 have hKs_lt:Ks < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop=>hnot ⟨fun x=> ?_⟩
  have hx:x∈Ks:=htop.symm ▸ trivial
  exact mem_separableClosure_iff.mp hx
 let S_sub:Set ℕ:={n | ∃F:IntermediateField K0 K,Ks≤F∧F < ⊤ ∧ Module.finrank K0 F.toSubmodule=n}
 have hS_ne:S_sub.Nonempty:=⟨Module.finrank K0 Ks.toSubmodule,Ks,le_rfl,hKs_lt,rfl⟩
 have hS_bdd:BddAbove S_sub:=⟨Module.finrank K0 K,by
  rintro n ⟨F,_,_,rfl⟩;exact Submodule.finrank_le F.toSubmodule⟩
 let nmax:=sSup S_sub
 obtain⟨F,hKs_F,hF_lt,hF_dim⟩:
   ∃F:IntermediateField K0 K,Ks≤F∧F < ⊤ ∧ Module.finrank K0 F.toSubmodule=nmax:=
  Nat.sSup_mem hS_ne hS_bdd
 obtain⟨γ,hγ_notF⟩:∃γ:K,γ∉F:=by
  by_contra hall;push Not at hall
  exact hF_lt.ne (eq_top_iff.mpr fun x _=>hall x)
 have hγ_pinsep:∃k:ℕ,γ^(p^k)∈F:=by
  have:IsPurelyInseparable Ks K:=inferInstance
  obtain⟨k,⟨a,ha⟩⟩:=IsPurelyInseparable.pow_mem Ks p γ
  exact⟨k,hKs_F (ha ▸ a.2)⟩
 let kmin:=Nat.find hγ_pinsep
 have hkmin_spec:γ^(p^kmin)∈F:=Nat.find_spec hγ_pinsep
 have hkmin_pos:0<kmin:=by
  by_contra h0;push Not at h0
  have hk0:kmin=0:=Nat.le_zero.mp h0
  rw[hk0,pow_zero,pow_one] at hkmin_spec
  exact hγ_notF hkmin_spec
 let β:K:=γ^(p^(kmin-1))
 have hβ_notF:β∉F:=Nat.find_min hγ_pinsep (by omega)
 have hβp_memF:β^p∈F:=by
  have heq:β^p=γ^(p^kmin):=by
   dsimp only[β];rw[←pow_mul, ←pow_succ,Nat.sub_add_cancel hkmin_pos]
  rw[heq];exact hkmin_spec
 let Fβ:IntermediateField K0 K:=IntermediateField.adjoin K0 ((F:Set K) ∪ {β})
 have hF_le_Fβ:F≤Fβ:=fun x hx=>IntermediateField.subset_adjoin K0 _ (Set.mem_union_left _ hx)
 have hF_lt_Fβ:F.toSubmodule<Fβ.toSubmodule:=by
  refine lt_of_le_of_ne hF_le_Fβ fun hEq=>hβ_notF ?_
  have hβ_mem:β∈Fβ.toSubmodule:=IntermediateField.subset_adjoin K0 _ (Set.mem_union_right _ rfl)
  rw[←hEq] at hβ_mem;exact hβ_mem
 have hFβ_top:Fβ= ⊤ := by
  by_contra hne_top
  have hlt_top:Fβ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have hdim_gt:Module.finrank K0 F.toSubmodule<Module.finrank K0 Fβ.toSubmodule:=
   Submodule.finrank_lt_finrank_of_lt hF_lt_Fβ
  have hle_max:Module.finrank K0 Fβ.toSubmodule≤nmax:=
   le_csSup hS_bdd ⟨Fβ,le_trans hKs_F hF_le_Fβ,hlt_top,rfl⟩
  omega
 let aF:F:=⟨β^p,hβp_memF⟩
 let q:Polynomial F:=Polynomial.X^p-Polynomial.C aF
 have hq_mon:q.Monic:=Polynomial.monic_X_pow_sub_C aF hp_prime.ne_zero
 have hq_eval:Polynomial.aeval β q=0:=by simp[q,aF]
 have hq_irred:Irreducible q:=by
  by_contra hred
  have hmin_dvd:minpoly F β∣q:=minpoly.dvd F β hq_eval
  have hmin_mon:(minpoly F β).Monic:=minpoly.monic (Algebra.IsIntegral.isIntegral β)
  have hmin_lt:(minpoly F β).natDegree<p:=by
   have hle:=Polynomial.natDegree_le_of_dvd hmin_dvd hq_mon.ne_zero
   rw[Polynomial.natDegree_X_pow_sub_C] at hle
   refine lt_of_le_of_ne hle fun heq=>hred ?_
   have hEq:minpoly F β=q:=Polynomial.eq_of_monic_of_associated hmin_mon hq_mon
    (associated_of_dvd_dvd hmin_dvd (by
     obtain⟨r,hr⟩:=hmin_dvd
     have hr_deg:r.natDegree=0:=by
      have:=congr_arg Polynomial.natDegree hr
      rw[Polynomial.natDegree_X_pow_sub_C,Polynomial.natDegree_mul hmin_mon.ne_zero (fun h0=>hq_mon.ne_zero (by rw[hr,h0,mul_zero])),heq] at this
      omega
     have hr_mon:r.Monic:=by
      have:=congr_arg Polynomial.leadingCoeff hr
      rw[hq_mon.leadingCoeff,Polynomial.leadingCoeff_mul,hmin_mon.leadingCoeff,one_mul] at this
      exact this.symm
     have hr1:r=1:=Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg
     rw[hr,hr1,mul_one]))
   rw[←hEq];exact minpoly.irreducible (Algebra.IsIntegral.isIntegral β)
  have hq_map:q.map (algebraMap F K)=(Polynomial.X-Polynomial.C β)^p:=by
   rw[Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
   have hchar_pow:=sub_pow_char (R:=K[X]) Polynomial.X (Polynomial.C β)
   rw[hchar_pow]
   change Polynomial.X^p-Polynomial.C (β^p)=Polynomial.X^p-Polynomial.C β^p
   rw[map_pow]
  have hmin_map_dvd:(minpoly F β).map (algebraMap F K)∣(Polynomial.X-Polynomial.C β)^p:=by
   rw[←hq_map];exact Polynomial.map_dvd (algebraMap F K) hmin_dvd
  have hirr_lin:Irreducible (Polynomial.X-Polynomial.C β):=Polynomial.irreducible_X_sub_C β
  obtain⟨d,_,hassoc⟩:=(dvd_prime_pow hirr_lin.prime p).mp hmin_map_dvd
  have hEq_map:(minpoly F β).map (algebraMap F K)=(Polynomial.X-Polynomial.C β)^d:=
   Polynomial.eq_of_monic_of_associated (hmin_mon.map _) ((Polynomial.monic_X_sub_C β).pow d) hassoc
  have hd_eq:d=(minpoly F β).natDegree:=by
   have h1:=congr_arg Polynomial.natDegree hEq_map
   rw[Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective,
    Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at h1
   exact h1.symm
  have hd_pos:0<d:=by rw[hd_eq];exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
  have hd_lt_p:d<p:=by omega
  have hcoeff_mem:((minpoly F β).map (algebraMap F K)).coeff (d-1)∈F:=by
   rw[Polynomial.coeff_map];exact((minpoly F β).coeff (d-1)).2
  have hbinom:((Polynomial.X-Polynomial.C β)^d).coeff (d-1)= -((d:K)*β):=by
   change Polynomial.lcoeff K (d-1) ((Polynomial.X-Polynomial.C β)^d)= -((d:K)*β)
   rw[sub_eq_add_neg,add_pow,map_sum,Finset.sum_eq_single (d-1)
    (fun i _ hne=>by
     rw[Polynomial.lcoeff_apply,mul_assoc, ←Polynomial.C_neg, ←map_pow,mul_comm (Polynomial.X^i),
      ←Polynomial.C_eq_natCast, ←map_mul,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
     simp[hne])
    (fun h=>absurd (Finset.mem_range.mpr (by omega)) h)]
   rw[Polynomial.lcoeff_apply,mul_assoc, ←Polynomial.C_neg, ←map_pow,mul_comm (Polynomial.X^(d-1)),
    ←Polynomial.C_eq_natCast, ←map_mul,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial_same]
   have hsub:d-(d-1)=1:=by omega
   rw[←Nat.choose_symm (by omega:d-1≤d),hsub,pow_one,Nat.choose_one_right];ring
  rw[hEq_map,hbinom] at hcoeff_mem
  have hd_ne0:(d:K)≠0:=by
   intro h0
   have hdvd_p:p∣d:=(CharP.cast_eq_zero_iff K p d).mp h0
   exact Nat.not_lt.mpr (Nat.le_of_dvd hd_pos hdvd_p) hd_lt_p
  have hβ_eq:β=(-(d:K))⁻¹*(-((d:K)*β)):=by
   rw[show -((d:K)*β)= -(d:K)*β from by ring,inv_mul_cancel_left₀ (neg_ne_zero.mpr hd_ne0)]
  exact hβ_notF (hβ_eq ▸ F.mul_mem (F.inv_mem (F.neg_mem (F.natCast_mem d))) hcoeff_mem)
 have hmin_eq:minpoly F β=q:=Polynomial.eq_of_monic_of_associated
  (minpoly.monic (Algebra.IsIntegral.isIntegral β)) hq_mon
  (associated_of_dvd_dvd (minpoly.dvd F β hq_eval)
   ((minpoly.irreducible (Algebra.IsIntegral.isIntegral β)).dvd_symm hq_irred (minpoly.dvd F β hq_eval)))
 have hF_adjoin:IntermediateField.adjoin F ({β}:Set K)= ⊤ := by
  rw[eq_top_iff];intro x _
  have hx:x∈Fβ:=hFβ_top.symm ▸ trivial
  change x∈IntermediateField.adjoin K0 ((F:Set K) ∪ {β}) at hx
  let M:IntermediateField K0 K:=
   { carrier:=(IntermediateField.adjoin F ({β}:Set K):Set K)
     mul_mem':=fun {a b} ha hb=>IntermediateField.mul_mem _ ha hb
     add_mem':=fun {a b} ha hb=>IntermediateField.add_mem _ ha hb
     inv_mem':=fun {a} ha=>IntermediateField.inv_mem _ ha
     algebraMap_mem':=fun a=>IntermediateField.algebraMap_mem _ (algebraMap K0 F a) }
  have hFβ_le_M:Fβ≤M:=IntermediateField.adjoin_le_iff.mpr (by
   rintro z (hzF | rfl)
   · exact IntermediateField.algebraMap_mem _ (⟨z,hzF⟩:F)
   · exact IntermediateField.subset_adjoin F _ rfl)
  exact hFβ_le_M hx
 exact⟨hp_prime,hp_char,F,β,hβp_memF,hmin_eq,hF_adjoin⟩
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma exists_nontrivial_derivation_of_not_isSeparable
  (K0:IntermediateField C K)[FiniteDimensional K0 K]
  (hnot:¬ Algebra.IsSeparable K0 K):
  ∃D:Derivation C K K,(∀a:K0,D a.1=0)∧ ∃β:K,D β≠0:=by
 let p:ℕ:=ringChar K
 obtain⟨hp_prime,hp_char,F,β,hβp_memF,hmin_eq,hF_adjoin⟩:=
  exists_p_power_step_of_not_isSeparable K0 hnot
 let aF:F:=⟨β^p,hβp_memF⟩
 let q:Polynomial F:=Polynomial.X^p-Polynomial.C aF
 have hq_eval:Polynomial.aeval β q=0:=by simp[q,aF]
 let pb:PowerBasis F K:=
  (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R:=F) β)).map
   ((IntermediateField.equivOfEq hF_adjoin).trans IntermediateField.topEquiv)
 have hpb_gen:pb.gen=β:=rfl
 have hker_eval:∀r:Polynomial F,Polynomial.aeval β r=0→ Polynomial.aeval β r.derivative=0:=by
  intro r hr0
  obtain⟨s,rfl⟩:=minpoly.dvd F β hr0
  rw[hmin_eq,Polynomial.derivative_mul,map_add,map_mul,map_mul,hq_eval,zero_mul,add_zero]
  have hq_der:q.derivative=0:=by
   dsimp only[q]
   rw[Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_C,sub_zero]
   have hpF:(p:F)=0:=Subtype.ext (CharP.cast_eq_zero K p)
   rw[hpF,map_zero,zero_mul]
  rw[hq_der,map_zero,zero_mul]
 have hsurj_eval:Function.Surjective (Polynomial.aeval (R:=F) β):=fun x=>by
  have hrepr:=pb.basis.sum_repr x
  refine⟨∑i:Fin pb.dim,Polynomial.C (pb.basis.repr x i)*Polynomial.X^i.1, ?_⟩
  rw[map_sum]
  conv_rhs=>rw[←hrepr]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,PowerBasis.coe_basis,hpb_gen,Algebra.smul_def]
 let Dfun:K→K:=fun x=>Polynomial.aeval β (hsurj_eval x).choose.derivative
 have hDfun_aeval:∀r:Polynomial F,Dfun (Polynomial.aeval β r)=Polynomial.aeval β r.derivative:=fun r=>by
  dsimp only[Dfun]
  let r':=(hsurj_eval (Polynomial.aeval β r)).choose
  have hr':Polynomial.aeval β r'=Polynomial.aeval β r:=(hsurj_eval (Polynomial.aeval β r)).choose_spec
  have hdiff:Polynomial.aeval β (r'-r)=0:=by rw[map_sub,hr',sub_self]
  have hder:=hker_eval (r'-r) hdiff
  rw[Polynomial.derivative_sub,map_sub,sub_eq_zero] at hder
  exact hder
 let D:Derivation C K K:=
  { toFun:=Dfun
    map_add':=fun x y=>by
     obtain⟨rx,rfl⟩:=hsurj_eval x
     obtain⟨ry,rfl⟩:=hsurj_eval y
     rw[←map_add,hDfun_aeval,hDfun_aeval,hDfun_aeval,Polynomial.derivative_add,map_add]
    map_smul':=fun c x=>by
     obtain⟨rx,rfl⟩:=hsurj_eval x
     have hcF:algebraMap C K c=algebraMap F K (algebraMap C F c):=rfl
     have hsm:c•Polynomial.aeval β rx=Polynomial.aeval β (Polynomial.C (algebraMap C F c)*rx):=by
      rw[Algebra.smul_def,map_mul,Polynomial.aeval_C,hcF]
     rw[hsm,hDfun_aeval,hDfun_aeval,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
      map_mul,Polynomial.aeval_C, ←hcF, ←Algebra.smul_def];rfl
    map_one_eq_zero':=by
     change Dfun 1=0
     rw[show(1:K)=Polynomial.aeval β (1:Polynomial F) from (map_one _).symm,hDfun_aeval,
      Polynomial.derivative_one,map_zero]
    leibniz':=fun x y=>by
     change Dfun (x*y)=x*Dfun y+y*Dfun x
     obtain⟨rx,rfl⟩:=hsurj_eval x
     obtain⟨ry,rfl⟩:=hsurj_eval y
     rw[←map_mul,hDfun_aeval,hDfun_aeval,hDfun_aeval,Polynomial.derivative_mul,map_add,
      map_mul,map_mul];ring }
 refine⟨D,fun a=> ?_,β, ?_⟩
 · have haF:a.1=Polynomial.aeval β (Polynomial.C (algebraMap K0 F a)):=by simp
   change Dfun a.1=0
   rw[haF,hDfun_aeval,Polynomial.derivative_C,map_zero]
 · change Dfun β≠0
   rw[show β=Polynomial.aeval β (Polynomial.X:Polynomial F) from (Polynomial.aeval_X _).symm,
    hDfun_aeval,Polynomial.derivative_X,map_one]
   exact one_ne_zero
omit [IsAlgClosed C] in
theorem isSeparable_of_jac_ne_zero{u v:K}
  (hjac:SurfaceCanonical7000.jac (C:=C) u v≠0)
  (K0:IntermediateField C K)(huK0:u∈K0)(hvK0:v∈K0)
  [FiniteDimensional K0 K]:
  Algebra.IsSeparable K0 K:=by
 by_contra hnot
 obtain⟨D,hDK0,β,hDβ⟩:=exists_nontrivial_derivation_of_not_isSeparable K0 hnot
 have hDu:D u=0:=hDK0 ⟨u,huK0⟩
 have hDv:D v=0:=hDK0 ⟨v,hvK0⟩
 have heq_u:=derivation_eq_linComb_derX_derZ D u
 have heq_v:=derivation_eq_linComb_derX_derZ D v
 rw[hDu] at heq_u
 rw[hDv] at heq_v
 have hDX0:D (algebraMap (K0Field C) K (K0Field.X0 C))=0:=by
  have hmul:D (algebraMap (K0Field C) K (K0Field.X0 C))*SurfaceCanonical7000.jac (C:=C) u v=0:=by
   unfold SurfaceCanonical7000.jac
   linear_combination -(SurfaceCanonical7000.derZ C K v)*heq_u+(SurfaceCanonical7000.derZ C K u)*heq_v
  exact(mul_eq_zero.mp hmul).resolve_right hjac
 have hDZ0:D (algebraMap (K0Field C) K (K0Field.z0 C))=0:=by
  have hmul:D (algebraMap (K0Field C) K (K0Field.z0 C))*SurfaceCanonical7000.jac (C:=C) u v=0:=by
   unfold SurfaceCanonical7000.jac
   linear_combination (SurfaceCanonical7000.derX C K v)*heq_u-(SurfaceCanonical7000.derX C K u)*heq_v
  exact(mul_eq_zero.mp hmul).resolve_right hjac
 have hDβ0:D β=0:=by
  rw[derivation_eq_linComb_derX_derZ D β,hDX0,hDZ0,zero_mul,zero_mul,add_zero]
 exact hDβ hDβ0
theorem jac_uv_ne_zero_of_simple_zero(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {P:S.toProjModel.ClosedPt}{u v:K}(hu0:u≠0)
  (huP:u∈P.1)(htP:v/u∈P.1)
  (hu_span:Ideal.span ({⟨u,huP⟩}:Set P.1)=Ideal.span ({localEq S P E}:Set P.1))
  (hlen1:LocalSurface2D7000.localInterLength P.1 ⟨v/u,htP⟩ (localEq S P E)=1):
  SurfaceCanonical7000.jac (C:=C) u v≠0:=by
 let uP:P.1:=⟨u,huP⟩
 let tP:P.1:=⟨v/u,htP⟩
 have hspan_eq:Ideal.span ({uP,tP}:Set P.1)=Ideal.span ({tP,localEq S P E}:Set P.1):=by
  have h1:Ideal.span ({uP}:Set P.1)⊔Ideal.span ({tP}:Set P.1) =
    Ideal.span ({localEq S P E}:Set P.1)⊔Ideal.span ({tP}:Set P.1):=by rw[hu_span]
  rw[←Ideal.span_union, ←Ideal.span_union,Set.singleton_union,Set.singleton_union] at h1
  rw[h1,Set.pair_comm]
 have hmax:maximalIdeal P.1=Ideal.span ({uP,tP}:Set P.1):=by
  rw[hspan_eq]
  let I:Ideal P.1:=Ideal.span ({tP,localEq S P E}:Set P.1)
  have hlen_I:Module.length P.1 (P.1 ⧸ I)=1:=by
   have htoNat:(Module.length P.1 (P.1 ⧸ I)).toNat=1:=hlen1
   have hne_top:Module.length P.1 (P.1 ⧸ I)≠ ⊤ := by
    intro htop;rw[htop] at htoNat;simp at htoNat
   rw[←ENat.natCast_toNat hne_top,htoNat];rfl
  exact(eq_maximalIdeal_of_length_one hlen_I).symm
 have hjac_ut:SurfaceCanonical7000.jac (C:=C) u (v/u)≠0:=
  (SurfaceCanonical7000.jac_params_ne_zero_and_div_mem S P hmax).1
 have hv_eq:v=u*(v/u):=(mul_div_cancel₀ v hu0).symm
 have hjac_uv:SurfaceCanonical7000.jac (C:=C) u v=u*SurfaceCanonical7000.jac (C:=C) u (v/u):=by
  conv_lhs=>rw[hv_eq]
  unfold SurfaceCanonical7000.jac
  rw[Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring
 rw[hjac_uv]
 exact mul_ne_zero hu0 hjac_ut
end SeparabilityFromJac
section BlowupDVRAndNakayama
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
lemma div_localDivEq_mem_of_mem_divSpace(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (H':S.Div){f:K}(hf:f∈divSpace S H'):
  f/localDivEq S P H'∈P.1:=by
 refine mem_closedPt_of_ordVal_nonneg S P ?_
 by_cases hf0:f=0
 · left;rw[hf0,zero_div]
 · right;intro D' hPD'
   rw[div_eq_mul_inv,ordVal_mul S D' hf0 (inv_ne_zero (localDivEq_ne_zero S P H')),
    ordVal_inv S D' (localDivEq S P H'),ordVal_localDivEq S P H' D' hPD']
   have h1:=hf.resolve_left hf0 D'
   omega
theorem integral_chart0_of_empty_triple_inter(S:SmoothProjSurface C K)(S':ProjModel C K)
  (H':S.Div)(hcoords_mem:∀i,S'.coords i∈divSpace S H')
  (h_no_common:∀P:S.toProjModel.ClosedPt,
   IsUnit (⟨S'.coords 0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩:P.1) ∨
   IsUnit (⟨S'.coords 1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 1)⟩:P.1) ∨
   IsUnit (⟨S'.coords 2/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 2)⟩:P.1)):
  let A0:Subalgebra C K:=Algebra.adjoin C ({S'.coords 1/S'.coords 0,S'.coords 2/S'.coords 0}:Set K)
  ∀x∈S'.affineChart 0,IsIntegral A0 x:=by
 intro A0 x hx
 suffices hval:∀V:ValuationSubring K,A0.toSubring≤V.toSubring→x∈V by
  have hmem_inf:x∈(⨅ V:{V:ValuationSubring K // (A0:Set K)⊆V.toSubring},V.1.toSubring):=by
   rw[Subring.mem_iInf]
   rintro ⟨V,hV⟩
   exact hval V (fun y hy=>hV hy)
  rw[iInf_valuationSubring_superset] at hmem_inf
  have hcl:Subring.closure (A0:Set K)=A0.toSubring:=Subring.closure_eq A0.toSubring
  rw[hcl] at hmem_inf
  exact hmem_inf
 intro V hAV
 have hC_V:∀c:C,algebraMap C K c∈V:=fun c=>hAV (A0.algebraMap_mem c)
 have hcenter_mem:∀(P:S.toProjModel.ClosedPt) (O:Subalgebra C K) [IsLocalRing O]
   (hPO:P.1≤O)(hOV:O.toSubring≤V.toSubring)
   (hloc:IsLocalHom (Subring.inclusion hOV)),
   (S'.affineChart 0).toSubring≤V.toSubring:=by
  intro P O _ hPO hOV hloc
  let hP:=localDivEq S P H'
  have hP0:hP≠0:=localDivEq_ne_zero S P H'
  have hmem_P:∀i,S'.coords i/hP∈P.1:=fun i=>
   div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem i)
  have h0_unit:IsUnit (⟨S'.coords 0/hP,hPO (hmem_P 0)⟩:O):=by
   by_contra hnu
   have h0_mO:(⟨S'.coords 0/hP,hPO (hmem_P 0)⟩:O)∈maximalIdeal O:=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
   have h0_mV:(⟨S'.coords 0/hP,hOV (hPO (hmem_P 0))⟩:V)∈maximalIdeal V:=
    (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
     hnu (IsLocalHom.map_nonunit (f:=Subring.inclusion hOV) (⟨S'.coords 0/hP,hPO (hmem_P 0)⟩:O) hu)
   have hnu_P:¬ IsUnit (⟨S'.coords 0/hP,hmem_P 0⟩:P.1):=fun hu=>
    hnu (hu.map (Subalgebra.inclusion hPO).toRingHom)
   have hor:=(h_no_common P).resolve_left hnu_P
   have hcontra:∀(a:Fin (S'.numCoords+1)),
     S'.coords a/S'.coords 0∈V →
     IsUnit (⟨S'.coords a/hP,hmem_P a⟩:P.1)→False:=fun a haV haU=>by
    have haU_V:IsUnit (⟨S'.coords a/hP,hOV (hPO (hmem_P a))⟩:V):=
     (haU.map (Subalgebra.inclusion hPO).toRingHom).map (Subring.inclusion hOV)
    obtain⟨w,hw⟩:=haU_V
    have ha0:S'.coords a/hP≠0:=div_ne_zero (S'.coords_ne_zero a) hP0
    have hw1:(w⁻¹:Vˣ).1.1=(S'.coords a/hP)⁻¹:=by
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=S'.coords a/hP:=congr_arg Subtype.val hw
     apply mul_left_cancel₀ ha0
     rw[mul_inv_cancel₀ ha0, ←h2];exact h1
    have hinv_mem:S'.coords 0/S'.coords a∈V:=by
     have heq:S'.coords 0/S'.coords a=(S'.coords 0/hP)*(w⁻¹:Vˣ).1.1:=by
      rw[hw1];field_simp [hP0,S'.coords_ne_zero a]
     rw[heq];exact V.toSubring.mul_mem (hOV (hPO (hmem_P 0))) (w⁻¹:Vˣ).1.2
    have hinv_mV:(⟨S'.coords 0/S'.coords a,hinv_mem⟩:V)∈maximalIdeal V:=by
     have heq:(⟨S'.coords 0/S'.coords a,hinv_mem⟩:V) =
       ⟨S'.coords 0/hP,hOV (hPO (hmem_P 0))⟩*(w⁻¹:Vˣ).1:=by
      apply Subtype.ext
      change S'.coords 0/S'.coords a=(S'.coords 0/hP)*(w⁻¹:Vˣ).1.1
      rw[hw1];field_simp [hP0,S'.coords_ne_zero a]
     rw[heq];exact(maximalIdeal V).mul_mem_right _ h0_mV
    have hprod1:(⟨S'.coords 0/S'.coords a,hinv_mem⟩:V)*⟨S'.coords a/S'.coords 0,haV⟩=1:=by
     apply Subtype.ext;change (S'.coords 0/S'.coords a)*(S'.coords a/S'.coords 0)=1
     field_simp [S'.coords_ne_zero 0,S'.coords_ne_zero a]
    exact(maximalIdeal.isMaximal V).ne_top
     (Ideal.eq_top_of_isUnit_mem _ (hprod1 ▸ (maximalIdeal V).mul_mem_right _ hinv_mV) isUnit_one)
   rcases hor with h1U | h2U
   · exact hcontra 1 (hAV (Algebra.subset_adjoin (Set.mem_insert _ _))) h1U
   · exact hcontra 2 (hAV (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))) h2U
  intro y hy
  refine Algebra.adjoin_induction ?_ hC_V
   (fun _ _ _ _ h1 h2=>V.toSubring.add_mem h1 h2)
   (fun _ _ _ _ h1 h2=>V.toSubring.mul_mem h1 h2) hy
  rintro _ ⟨i,rfl⟩
  obtain⟨w,hw⟩:=h0_unit
  have h0ne:S'.coords 0/hP≠0:=div_ne_zero (S'.coords_ne_zero 0) hP0
  have hw_inv:(w⁻¹:Oˣ).1.1=(S'.coords 0/hP)⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=S'.coords 0/hP:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ h0ne;rw[mul_inv_cancel₀ h0ne, ←h2];exact h1
  have hmemO:S'.coords i/S'.coords 0∈O:=by
   have heq:S'.coords i/S'.coords 0=(S'.coords i/hP)*(w⁻¹:Oˣ).1.1:=by
    rw[hw_inv];field_simp [hP0,S'.coords_ne_zero 0]
   rw[heq];exact O.mul_mem (hPO (hmem_P i)) (w⁻¹:Oˣ).1.2
  exact hOV hmemO
 obtain⟨i₀,_,hi₀_max⟩:=Finset.exists_max_image Finset.univ (fun i=>V.valuation (S.coords i))
  ⟨0,Finset.mem_univ 0⟩
 have hAi0_V:(S.affineChart i₀).toSubring≤V.toSubring:=by
  intro y hy
  refine Algebra.adjoin_induction ?_ hC_V
   (fun _ _ _ _ h1 h2=>V.toSubring.add_mem h1 h2)
   (fun _ _ _ _ h1 h2=>V.toSubring.mul_mem h1 h2) hy
  rintro _ ⟨j,rfl⟩
  change S.coords j/S.coords i₀∈V
  rw[←ValuationSubring.valuation_le_one_iff,map_div₀]
  exact div_le_one_of_le₀ (hi₀_max j (Finset.mem_univ j)) zero_le
 let pV:Ideal (S.affineChart i₀):=(maximalIdeal V).comap (Subring.inclusion hAi0_V)
 have hpV_prime:pV.IsPrime:=Ideal.IsPrime.comap _
 by_cases hpV_bot:pV= ⊥
 ·
  have hV_top:∀y:K,y∈V:=fun y=>by
   have:IsFractionRing (S.affineChart i₀) K:=S.affineChart_isFractionRing i₀
   obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=S.affineChart i₀) y
   have hb0:b≠0:=nonZeroDivisors.ne_zero hb
   have hb_unit:IsUnit (⟨b.1,hAi0_V b.2⟩:V):=by
    by_contra hnu
    have:b∈pV:=(IsLocalRing.mem_maximalIdeal _).mpr hnu
    rw[hpV_bot,Ideal.mem_bot] at this
    exact hb0 this
   obtain⟨w,hw⟩:=hb_unit
   have hwinv:(w⁻¹:Vˣ).1.1=b.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=b.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ (Subtype.coe_ne_coe.mpr hb0)
    rw[mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hb0), ←h2];exact h1
   change a.1/b.1∈V
   rw[div_eq_mul_inv, ←hwinv]
   exact V.toSubring.mul_mem (hAi0_V a.2) (w⁻¹:Vˣ).1.2
  exact hV_top x
 · by_cases hpV_max:pV.IsMaximal
   ·
    let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart i₀) pV,i₀,pV,hpV_max,rfl⟩
    have:IsLocalRing P.1:=locSubalgebra_isLocalRing (S.affineChart i₀) pV
    have hPV:P.1.toSubring≤V.toSubring:=by
     rintro y ⟨r,s,hs,rfl⟩
     have hs_unit:IsUnit (⟨s.1,hAi0_V s.2⟩:V):=by
      by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
     obtain⟨w,hw⟩:=hs_unit
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem)
     have hwinv:(w⁻¹:Vˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     rw[div_eq_mul_inv, ←hwinv];exact V.toSubring.mul_mem (hAi0_V r.2) (w⁻¹:Vˣ).1.2
    have hloc:IsLocalHom (Subring.inclusion hPV):=⟨fun ⟨y,hy⟩ hyU=>by
     obtain⟨r,s,hs,rfl⟩:=hy
     have hr_not:r∉pV:=fun hrp=>by
      have hs_unit:IsUnit (⟨s.1,hAi0_V s.2⟩:V):=by
       by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hr_mV:(⟨r.1,hAi0_V r.2⟩:V)∈maximalIdeal V:=hrp
      have hmul:(⟨r.1/s.1,hPV ⟨r,s,hs,rfl⟩⟩:V)*⟨s.1,hAi0_V s.2⟩=⟨r.1,hAi0_V r.2⟩:=by
       apply Subtype.ext;exact div_mul_cancel₀ r.1 (fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem))
      exact(maximalIdeal.isMaximal V).ne_top
       (Ideal.eq_top_of_isUnit_mem _ (hmul ▸ hr_mV) (hyU.mul hs_unit))
     exact isUnit_iff_exists_inv.mpr ⟨⟨s.1/r.1,⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
      have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact pV.zero_mem)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem)
      change (r.1/s.1)*(s.1/r.1)=1;field_simp [hr0,hs0])⟩⟩
    exact hcenter_mem P P.1 le_rfl hPV hloc hx
   ·
    let D:S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart i₀) pV,i₀,pV,hpV_prime,hpV_bot,hpV_max,rfl⟩
    have:IsLocalRing D.1:=locSubalgebra_isLocalRing (S.affineChart i₀) pV
    obtain⟨m,hm_max,hpV_m⟩:=Ideal.exists_le_maximal pV hpV_prime.ne_top
    have:m.IsPrime:=hm_max.isPrime
    let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart i₀) m,i₀,m,hm_max,rfl⟩
    have hPD:P.1≤D.1:=by
     rintro y ⟨r,s,hs,rfl⟩;exact⟨r,s,fun h=>hs (hpV_m h),rfl⟩
    have hDV:D.1.toSubring≤V.toSubring:=by
     rintro y ⟨r,s,hs,rfl⟩
     have hs_unit:IsUnit (⟨s.1,hAi0_V s.2⟩:V):=by
      by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
     obtain⟨w,hw⟩:=hs_unit
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem)
     have hwinv:(w⁻¹:Vˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     rw[div_eq_mul_inv, ←hwinv];exact V.toSubring.mul_mem (hAi0_V r.2) (w⁻¹:Vˣ).1.2
    have hloc:IsLocalHom (Subring.inclusion hDV):=⟨fun ⟨y,hy⟩ hyU=>by
     obtain⟨r,s,hs,rfl⟩:=hy
     have hr_not:r∉pV:=fun hrp=>by
      have hs_unit:IsUnit (⟨s.1,hAi0_V s.2⟩:V):=by
       by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      have hmul:(⟨r.1/s.1,hDV ⟨r,s,hs,rfl⟩⟩:V)*⟨s.1,hAi0_V s.2⟩=⟨r.1,hAi0_V r.2⟩:=by
       apply Subtype.ext;exact div_mul_cancel₀ r.1 (fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem))
      exact(maximalIdeal.isMaximal V).ne_top
       (Ideal.eq_top_of_isUnit_mem _ (hmul ▸ hrp) (hyU.mul hs_unit))
     exact isUnit_iff_exists_inv.mpr ⟨⟨s.1/r.1,⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
      have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact pV.zero_mem)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pV.zero_mem)
      change (r.1/s.1)*(s.1/r.1)=1;field_simp [hr0,hs0])⟩⟩
    exact hcenter_mem P D.1 hPD hDV hloc hx
structure BlowupDVRData(S:SmoothProjSurface C K) (E:S.toProjModel.PrimeDiv)
  (u v:K)(Aloc:Subalgebra C K) where
 K0:IntermediateField C K
 Kt:IntermediateField C K
 hK0:K0=IntermediateField.adjoin C ({u,v}:Set K)
 hKt:Kt=IntermediateField.adjoin C ({v/u}:Set K)
 V0:Subalgebra C K
 hDVR:IsDiscreteValuationRing V0
 hAloc_le:Aloc≤V0
 hV0_le_E:V0≤E.1
 hKt_le_V0:Kt.toSubalgebra≤V0
 hV0_le_K0:V0.toSubring≤K0.toSubring
 hu_mem:u∈V0
 hfrac:∀x:K0, ∃(a b:V0),b≠0∧x.1=a.1/b.1
 hmax_eq:maximalIdeal V0=Ideal.span ({⟨u,hu_mem⟩}:Set V0)
 hres_Kt:∀z:V0, ∃c:Kt,z-⟨c.1,hKt_le_V0 c.2⟩∈Ideal.span ({⟨u,hu_mem⟩}:Set V0)
 hdenom_Kt:∀z:V0, ∃(f g:Polynomial Kt),
  g.coeff 0≠0∧z.1=Polynomial.aeval u f/Polynomial.aeval u g
omit [IsAlgClosed C] in
private lemma aeval_u_injective_over_Kt{u v:K}(hu0:u≠0)
  (hind:AlgebraicIndependent C ![u,v]):
  let Kt:IntermediateField C K:=IntermediateField.adjoin C ({v/u}:Set K)
  Function.Injective (Polynomial.aeval (R:=Kt) u):=by
 intro Kt
 have ht_inj:Function.Injective (Polynomial.aeval (R:=C) (v/u)):=by
  rw[injective_iff_map_eq_zero]
  intro p hp0
  by_contra hp_ne0
  let N:=p.natDegree
  let F:MvPolynomial (Fin 2) C:=
   ∑j∈p.support,MvPolynomial.monomial (Finsupp.single 0 (N-j)+Finsupp.single 1 j) (p.coeff j)
  have hF_ev:MvPolynomial.aeval (![u,v]:Fin 2→K) F=0:=by
   dsimp only[F]
   rw[map_sum]
   have hmul:u^N*Polynomial.aeval (v/u) p=0:=by rw[hp0,mul_zero]
   rw[←hmul,Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
   refine Finset.sum_congr rfl fun j hj=> ?_
   rw[MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
   simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide:(0:Fin 2)≠1),
    Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),add_zero,zero_add]
   have hjle:j≤N:=Polynomial.le_natDegree_of_mem_supp j hj
   rw[div_pow,mul_left_comm (u^N), ←mul_div_assoc,mul_comm (u^N),mul_div_assoc]
   have hpow:u^N/u^j=u^(N-j):=by
    rw[div_eq_mul_inv, ←pow_sub₀ u hu0 hjle]
   rw[hpow];ring
  have hF0:F=0:=(algebraicIndependent_iff.mp hind) F hF_ev
  obtain⟨j₀,hj₀⟩:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hp_ne0)
  have hcoeff:=congr_arg (fun G:MvPolynomial (Fin 2) C=>
   G.coeff (Finsupp.single 0 (N-j₀)+Finsupp.single 1 j₀)) hF0
  rw[AddMonoidAlgebra.coeff_zero] at hcoeff
  dsimp only[F] at hcoeff
  rw[MvPolynomial.coeff_sum,Finset.sum_eq_single j₀
   (fun j _ hne=>by
    rw[MvPolynomial.coeff_monomial,ite_eq_right_iff]
    intro heq
    have h1:=congr_arg (fun e:Fin 2 →₀ ℕ=>e 1) heq
    simp only[Finsupp.add_apply,Finsupp.single_apply] at h1
    norm_num at h1
    exact absurd h1 hne)
   (fun h=>absurd hj₀ h),MvPolynomial.coeff_monomial] at hcoeff
  simp only[↓reduceIte,Finsupp.zero_apply] at hcoeff
  exact(Polynomial.mem_support_iff.mp hj₀) hcoeff
 have hKt_frac:∀c:Kt, ∃p q:C[X],Polynomial.aeval (v/u) q≠0 ∧
   c.1=Polynomial.aeval (v/u) p/Polynomial.aeval (v/u) q:=by
  let S_frac:IntermediateField C K:=
   { carrier:={x:K | ∃p q:C[X],Polynomial.aeval (v/u) q≠0 ∧
      x=Polynomial.aeval (v/u) p/Polynomial.aeval (v/u) q}
     zero_mem':=⟨0,1,by simp,by simp⟩
     one_mem':=⟨1,1,by simp,by simp⟩
     add_mem':=by
      rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
      refine⟨p1*q2+p2*q1,q1*q2, ?_, ?_⟩
      · rw[map_mul];exact mul_ne_zero hq1 hq2
      · rw[map_add,map_mul,map_mul,map_mul];field_simp [hq1,hq2]
     mul_mem':=by
      rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
      refine⟨p1*p2,q1*q2, ?_, ?_⟩
      · rw[map_mul];exact mul_ne_zero hq1 hq2
      · rw[map_mul,map_mul];ring
     inv_mem':=by
      rintro x ⟨p,q,hq,rfl⟩
      by_cases hp:Polynomial.aeval (v/u) p=0
      · rw[hp,zero_div,inv_zero];exact⟨0,1,by simp,by simp⟩
      · exact⟨q,p,hp,by rw[inv_div]⟩
     algebraMap_mem':=fun c=>⟨Polynomial.C c,1,by simp,by simp⟩ }
  have hle:Kt≤S_frac:=IntermediateField.adjoin_le_iff.mpr (by
   rintro _ rfl;exact⟨Polynomial.X,1,by simp,by simp⟩)
  intro c;exact hle c.2
 rw[injective_iff_map_eq_zero]
 intro P hP0
 by_contra hP_ne0
 choose numP denP hden_ne hcoeff_eq using fun i:ℕ=>hKt_frac (P.coeff i)
 let D:C[X]:= ∏i∈P.support,denP i
 have hD_ne0:Polynomial.aeval (v/u) D≠0:=by
  dsimp only[D];rw[map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _=>hden_ne i
 let H:ℕ→ C[X]:=fun i=>numP i * ∏k∈P.support.erase i,denP k
 have hH_ev:∀i∈P.support,
   Polynomial.aeval (v/u) (H i)=Polynomial.aeval (v/u) D*(P.coeff i).1:=fun i hi=>by
  dsimp only[H,D]
  rw[map_mul,map_prod,map_prod, ←Finset.mul_prod_erase P.support (fun k=>Polynomial.aeval (v/u) (denP k)) hi,
   hcoeff_eq i]
  field_simp [hden_ne i]
 have hH_ne0:∀i∈P.support,H i≠0:=fun i hi h0=>by
  have hev:=hH_ev i hi
  rw[h0,map_zero] at hev
  have hc0:(P.coeff i).1=0:=(mul_eq_zero.mp hev.symm).resolve_left hD_ne0
  exact(Polynomial.mem_support_iff.mp hi) (Subtype.ext hc0)
 let N:ℕ:=P.support.sup (fun i=>(H i).natDegree)
 let F:MvPolynomial (Fin 2) C:=
  ∑i∈P.support, ∑j∈(H i).support,
   MvPolynomial.monomial (Finsupp.single 0 (N-j+i)+Finsupp.single 1 j) ((H i).coeff j)
 have hF_ev:MvPolynomial.aeval (![u,v]:Fin 2→K) F=0:=by
  have hmul:(u^N*Polynomial.aeval (v/u) D)*Polynomial.aeval u P=0:=by rw[hP0,mul_zero]
  rw[←hmul]
  rw[Polynomial.aeval_def (x:=u),Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
  dsimp only[F];rw[map_sum]
  refine Finset.sum_congr rfl fun i hi=> ?_
  rw[map_sum]
  have hterm:u^N*Polynomial.aeval (v/u) D*(algebraMap Kt K (P.coeff i)*u^i) =
    u^N*Polynomial.aeval (v/u) (H i)*u^i:=by
   change u^N*Polynomial.aeval (v/u) D*((P.coeff i).1*u^i)=_
   rw[hH_ev i hi];ring
  rw[hterm,Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def,
   Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj=> ?_
  rw[MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_two]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Finsupp.add_apply,Finsupp.single_eq_same,
   Finsupp.single_eq_of_ne (by decide:(0:Fin 2)≠1),
   Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),add_zero,zero_add]
  have hjle:j≤N:=le_trans (Polynomial.le_natDegree_of_mem_supp j hj)
   (Finset.le_sup (f:=fun k=>(H k).natDegree) hi)
  rw[pow_add,div_pow]
  have hpow:u^N/u^j=u^(N-j):=by rw[div_eq_mul_inv, ←pow_sub₀ u hu0 hjle]
  calc algebraMap C K ((H i).coeff j)*(u^(N-j)*u^i*v^j)
    = algebraMap C K ((H i).coeff j)*((u^N/u^j)*u^i*v^j):=by rw[hpow]
   _=u^N*(algebraMap C K ((H i).coeff j)*(v^j/u^j))*u^i:=by ring
 have hF0:F=0:=(algebraicIndependent_iff.mp hind) F hF_ev
 obtain⟨i₀,hi₀⟩:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hP_ne0)
 obtain⟨j₀,hj₀⟩:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp (hH_ne0 i₀ hi₀))
 let e₀:Fin 2 →₀ ℕ:=Finsupp.single 0 (N-j₀+i₀)+Finsupp.single 1 j₀
 have hcoeff:=congr_arg (fun G:MvPolynomial (Fin 2) C=>G.coeff e₀) hF0
 rw[AddMonoidAlgebra.coeff_zero] at hcoeff
 dsimp only[F] at hcoeff
 rw[MvPolynomial.coeff_sum,Finset.sum_eq_single i₀
  (fun i hi hne=>by
   rw[MvPolynomial.coeff_sum]
   refine Finset.sum_eq_zero fun j hj=> ?_
   rw[MvPolynomial.coeff_monomial,ite_eq_right_iff]
   intro heq
   have h1:j=j₀:=by
    have:=congr_arg (fun e:Fin 2 →₀ ℕ=>e 1) heq
    simp only[e₀,Finsupp.add_apply,Finsupp.single_apply] at this
    norm_num at this;exact this
   have h0:N-j+i=N-j₀+i₀:=by
    have:=congr_arg (fun e:Fin 2 →₀ ℕ=>e 0) heq
    simp only[e₀,Finsupp.add_apply,Finsupp.single_apply] at this
    norm_num at this;exact this
   rw[h1] at h0;exact absurd (Nat.add_left_cancel h0) hne)
  (fun h=>absurd hi₀ h),
  MvPolynomial.coeff_sum,Finset.sum_eq_single j₀
  (fun j _ hne=>by
   rw[MvPolynomial.coeff_monomial,ite_eq_right_iff]
   intro heq
   have h1:j=j₀:=by
    have:=congr_arg (fun e:Fin 2 →₀ ℕ=>e 1) heq
    simp only[e₀,Finsupp.add_apply,Finsupp.single_apply] at this
    norm_num at this;exact this
   exact absurd h1 hne)
  (fun h=>absurd hj₀ h),
  MvPolynomial.coeff_monomial] at hcoeff
 simp only[e₀, ↓reduceIte,Finsupp.zero_apply] at hcoeff
 exact(Polynomial.mem_support_iff.mp hj₀) hcoeff
private lemma blowupDVR_Kt_le_E(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {u v:K}(hu0:u≠0)(hv0:v≠0)
  (hu1:S.ordVal E u=1)(hv1:S.ordVal E v=1)
  (ht_nc:IsLocalRing.residue E.1 ⟨v/u,(ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
   rw[SurfaceCanonical7000.ordVal_div S E hv0 hu0,hv1,hu1];omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField E.1))):
  (IntermediateField.adjoin C ({v/u}:Set K)).toSubalgebra≤E.1:=by
 have ht_mem_E:v/u∈E.1:=(ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
  rw[SurfaceCanonical7000.ordVal_div S E hv0 hu0,hv1,hu1];omega)
 have ht_poly_mem_E:∀f:C[X],Polynomial.aeval (v/u) f∈E.1:=fun f=>by
  induction f using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact E.1.add_mem ha hb
  | monomial n c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   exact E.1.mul_mem (E.1.algebraMap_mem c) (E.1.pow_mem ht_mem_E n)
 have hres_aeval:∀g:C[X],IsLocalRing.residue E.1 ⟨Polynomial.aeval (v/u) g,ht_poly_mem_E g⟩ =
   Polynomial.aeval (IsLocalRing.residue E.1 ⟨v/u,ht_mem_E⟩) g:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>
   have h1:(⟨Polynomial.aeval (v/u) (a+b),ht_poly_mem_E (a+b)⟩:E.1) =
     ⟨Polynomial.aeval (v/u) a,ht_poly_mem_E a⟩+⟨Polynomial.aeval (v/u) b,ht_poly_mem_E b⟩:=
    Subtype.ext (map_add _ a b)
   rw[h1,map_add,map_add,ha,hb]
  | monomial n c=>
   have h1:(⟨Polynomial.aeval (v/u) (Polynomial.monomial n c),ht_poly_mem_E _⟩:E.1) =
     algebraMap C E.1 c*⟨v/u,ht_mem_E⟩^n:=by
    apply Subtype.ext
    change Polynomial.aeval (v/u) (Polynomial.monomial n c)=algebraMap C K c*(v/u)^n
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   rw[h1,map_mul,map_pow, ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X];rfl
 have ht_poly_unit:∀f:C[X],f≠0→IsUnit (⟨Polynomial.aeval (v/u) f,ht_poly_mem_E f⟩:E.1):=by
  intro f hf0
  rw[←IsLocalRing.notMem_maximalIdeal]
  intro hmem
  have hres0:IsLocalRing.residue E.1 ⟨Polynomial.aeval (v/u) f,ht_poly_mem_E f⟩=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw[hres_aeval f] at hres0
  obtain⟨c,hc⟩:=exists_eq_algebraMap_of_isAlgebraic_field ⟨f,hf0,hres0⟩
  exact ht_nc ⟨c,hc⟩
 let S_frac:IntermediateField C K:=
  { carrier:={x:K | ∃p q:C[X],q≠0 ∧
     x=Polynomial.aeval (v/u) p/Polynomial.aeval (v/u) q}
    zero_mem':=⟨0,1,one_ne_zero,by simp⟩
    one_mem':=⟨1,1,one_ne_zero,by simp⟩
    add_mem':=by
     rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
     have hq1_ev:Polynomial.aeval (v/u) q1≠0:=
      Subtype.coe_ne_coe.mpr (ht_poly_unit q1 hq1).ne_zero
     have hq2_ev:Polynomial.aeval (v/u) q2≠0:=
      Subtype.coe_ne_coe.mpr (ht_poly_unit q2 hq2).ne_zero
     refine⟨p1*q2+p2*q1,q1*q2,mul_ne_zero hq1 hq2, ?_⟩
     rw[map_add,map_mul,map_mul,map_mul];field_simp [hq1_ev,hq2_ev]
    mul_mem':=by
     rintro _ _ ⟨p1,q1,hq1,rfl⟩ ⟨p2,q2,hq2,rfl⟩
     exact⟨p1*p2,q1*q2,mul_ne_zero hq1 hq2,by rw[map_mul,map_mul];ring⟩
    inv_mem':=by
     rintro x ⟨p,q,hq,rfl⟩
     by_cases hp:p=0
     · rw[hp,map_zero,zero_div,inv_zero];exact⟨0,1,one_ne_zero,by simp⟩
     · exact⟨q,p,hp,by rw[inv_div]⟩
    algebraMap_mem':=fun c=>⟨Polynomial.C c,1,one_ne_zero,by simp⟩ }
 have hle:IntermediateField.adjoin C ({v/u}:Set K)≤S_frac:=IntermediateField.adjoin_le_iff.mpr (by
  rintro x hx;rw[Set.mem_singleton_iff.mp hx];exact⟨Polynomial.X,1,one_ne_zero,by simp⟩)
 intro x hx
 obtain⟨p,q,hq0,rfl⟩:=hle hx
 obtain⟨w,hw⟩:=ht_poly_unit q hq0
 have hq_ev:Polynomial.aeval (v/u) q≠0:=Subtype.coe_ne_coe.mpr (ht_poly_unit q hq0).ne_zero
 have hwinv:(w⁻¹:E.1ˣ).1.1=(Polynomial.aeval (v/u) q)⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=Polynomial.aeval (v/u) q:=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hq_ev;rw[mul_inv_cancel₀ hq_ev, ←h2];exact h1
 rw[div_eq_mul_inv, ←hwinv]
 exact E.1.mul_mem (ht_poly_mem_E p) (w⁻¹:E.1ˣ).1.2
def mkBlowupDVRData(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {u v:K}(hu0:u≠0)(hv0:v≠0)
  (hu1:S.ordVal E u=1)(hv1:S.ordVal E v=1)
  (ht_nc:IsLocalRing.residue E.1 ⟨v/u,(ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
   rw[SurfaceCanonical7000.ordVal_div S E hv0 hu0,hv1,hu1];omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField E.1)))
  (hind:AlgebraicIndependent C ![u,v])
  (hm0:(Ideal.span ({⟨u,Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
   ⟨v,Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩}:
   Set (Algebra.adjoin C ({u,v}:Set K)))).IsMaximal):
  letI:(Ideal.span ({⟨u,Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
   ⟨v,Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩}:
   Set (Algebra.adjoin C ({u,v}:Set K)))).IsPrime:=hm0.isPrime
  BlowupDVRData S E u v (locSubalgebra (Algebra.adjoin C ({u,v}:Set K))
   (Ideal.span ({⟨u,Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
    ⟨v,Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩}:
    Set (Algebra.adjoin C ({u,v}:Set K))))):=by
 let A0:Subalgebra C K:=Algebra.adjoin C ({u,v}:Set K)
 let uA:A0:=⟨u,Algebra.subset_adjoin (Set.mem_insert u {v})⟩
 let vA:A0:=⟨v,Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
 let m0:Ideal A0:=Ideal.span ({uA,vA}:Set A0)
 have:m0.IsPrime:=hm0.isPrime
 let Aloc:Subalgebra C K:=locSubalgebra A0 m0
 let K0:IntermediateField C K:=IntermediateField.adjoin C ({u,v}:Set K)
 let Kt:IntermediateField C K:=IntermediateField.adjoin C ({v/u}:Set K)
 let Rtu_Kt:Subalgebra Kt K:=Algebra.adjoin Kt ({u}:Set K)
 let Rtu:Subalgebra C K:=Rtu_Kt.restrictScalars C
 have hinj_u:Function.Injective (Polynomial.aeval (R:=Kt) u):=aeval_u_injective_over_Kt hu0 hind
 have hrange_u:(Polynomial.aeval (R:=Kt) u).range=Rtu_Kt:=
  (Algebra.adjoin_singleton_eq_range_aeval Kt u).symm
 let ePolyU:Polynomial Kt ≃ₐ[Kt] Rtu_Kt:=
  (AlgEquiv.ofInjective (Polynomial.aeval (R:=Kt) u) hinj_u).trans (Subalgebra.equivOfEq _ _ hrange_u)
 have hePolyU_X:(ePolyU Polynomial.X).1=u:=by simp[ePolyU]
 have hePolyU_val:∀f:Polynomial Kt,(ePolyU f).1=Polynomial.aeval u f:=fun f=>rfl
 let eRingU:Polynomial Kt ≃+* Rtu:=
  ePolyU.toRingEquiv.trans
   { toFun:=fun x=>⟨x.1,x.2⟩
     invFun:=fun x=>⟨x.1,x.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_mul':=fun _ _=>rfl
     map_add':=fun _ _=>rfl }
 have hu_Rtu:u∈Rtu:=Algebra.subset_adjoin (R:=Kt) (s:=({u}:Set K)) rfl
 let uR:Rtu:=⟨u,hu_Rtu⟩
 have heRingU_X:eRingU Polynomial.X=uR:=Subtype.ext hePolyU_X
 let pu:Ideal Rtu:=Ideal.span ({uR}:Set Rtu)
 have hpu_map:Ideal.map eRingU.toRingHom (Ideal.span ({Polynomial.X}:Set (Polynomial Kt)))=pu:=by
  rw[Ideal.map_span,Set.image_singleton]
  change Ideal.span {eRingU Polynomial.X}=pu
  rw[heRingU_X]
 have hpX_prime:(Ideal.span ({Polynomial.X}:Set (Polynomial Kt))).IsPrime:=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
 have hpu_prime:pu.IsPrime:=by
  rw[←hpu_map]
  exact Ideal.map_isPrime_of_equiv eRingU
 have:pu.IsPrime:=hpu_prime
 let V0:Subalgebra C K:=locSubalgebra Rtu pu
 let:Algebra Rtu V0:=(Subalgebra.inclusion (le_locSubalgebra Rtu pu)).toRingHom.toAlgebra
 have hV0_isLoc:IsLocalization.AtPrime V0 pu:=locSubalgebra_isLocalization Rtu pu
 let pX:Ideal (Polynomial Kt):=Ideal.span ({Polynomial.X}:Set (Polynomial Kt))
 have:pX.IsPrime:=hpX_prime
 have hDVR_pX:IsDiscreteValuationRing (Localization.AtPrime pX):=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial Kt)
   (fun h=>Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)) (Localization.AtPrime pX)
 have hmap_units:∀s:pX.primeCompl,IsUnit ((algebraMap Rtu V0).comp eRingU.toRingHom s.1):=by
  rintro ⟨s,hs⟩
  apply IsLocalization.map_units V0 (⟨eRingU s, ?_⟩:pu.primeCompl)
  intro hmem
  have hmem':eRingU s∈Ideal.map eRingU.toRingHom pX:=hpu_map.symm ▸ hmem
  rw[Ideal.mem_map_iff_of_surjective eRingU.toRingHom eRingU.surjective] at hmem'
  obtain⟨s',hs',heq⟩:=hmem'
  exact hs ((eRingU.injective heq) ▸ hs')
 let φ_fwd:Localization.AtPrime pX →+* V0:=IsLocalization.lift hmap_units
 have hmap_units_inv:∀s:pu.primeCompl,
   IsUnit ((algebraMap (Polynomial Kt) (Localization.AtPrime pX)).comp eRingU.symm.toRingHom s.1):=by
  rintro ⟨s,hs⟩
  apply IsLocalization.map_units (Localization.AtPrime pX) (⟨eRingU.symm s, ?_⟩:pX.primeCompl)
  intro hmem
  have:s∈pu:=by
   rw[←hpu_map];exact(eRingU.apply_symm_apply s) ▸ Ideal.mem_map_of_mem _ hmem
  exact hs this
 let φ_bwd:V0 →+* Localization.AtPrime pX:=IsLocalization.lift hmap_units_inv
 have hcomp_left:φ_bwd.comp φ_fwd=RingHom.id (Localization.AtPrime pX):=
  IsLocalization.ringHom_ext pX.primeCompl (RingHom.ext fun x=>by
   simp[φ_fwd,φ_bwd])
 have hcomp_right:φ_fwd.comp φ_bwd=RingHom.id V0:=
  IsLocalization.ringHom_ext pu.primeCompl (RingHom.ext fun x=>by
   simp[φ_fwd,φ_bwd])
 let eLoc:Localization.AtPrime pX ≃+* V0:=
  { toFun:=φ_fwd
    invFun:=φ_bwd
    left_inv:=fun x=>DFunLike.congr_fun hcomp_left x
    right_inv:=fun x=>DFunLike.congr_fun hcomp_right x
    map_mul':=φ_fwd.map_mul
    map_add':=φ_fwd.map_add }
 have hDVR_V0:IsDiscreteValuationRing V0:=
  LocalSurface2D7000.IsSmoothLocal2D.dvr_of_ringEquiv (A:=Localization.AtPrime pX) (B:=V0) eLoc
 have:IsDiscreteValuationRing V0:=hDVR_V0
 have hKt_le_Rtu:Kt.toSubalgebra≤Rtu:=fun x hx=>Rtu_Kt.algebraMap_mem ⟨x,hx⟩
 have hKt_le_V0:Kt.toSubalgebra≤V0:=fun x hx=>le_locSubalgebra Rtu pu (hKt_le_Rtu hx)
 have hA0_le_Rtu:A0≤Rtu:=by
  rw[Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · rw[hx];exact hu_Rtu
  · rw[Set.mem_singleton_iff.mp hx]
    have hv_eq:v=(v/u)*u:=(div_mul_cancel₀ v hu0).symm
    rw[hv_eq]
    exact Rtu.mul_mem (hKt_le_Rtu (IntermediateField.subset_adjoin C _ rfl)) hu_Rtu
 have hm0_le_pu:∀a:A0,a∈m0→(⟨a.1,hA0_le_Rtu a.2⟩:Rtu)∈pu:=by
  intro a ha
  have hm0_sub:Ideal.map (Subalgebra.inclusion hA0_le_Rtu).toRingHom m0≤pu:=by
   rw[Ideal.map_span,Ideal.span_le]
   rintro _ ⟨x,hx,rfl⟩
   rcases hx with hx | hx
   · rw[hx];exact Ideal.subset_span rfl
   · rw[Set.mem_singleton_iff.mp hx]
     have hveq:(⟨v,hA0_le_Rtu vA.2⟩:Rtu) =
       ⟨v/u,hKt_le_Rtu (IntermediateField.subset_adjoin C _ rfl)⟩*uR:=
      Subtype.ext (div_mul_cancel₀ v hu0).symm
     change (⟨v,hA0_le_Rtu vA.2⟩:Rtu)∈pu
     rw[hveq];exact pu.mul_mem_left _ (Ideal.subset_span rfl)
  exact hm0_sub (Ideal.mem_map_of_mem _ ha)
 have hAloc_le_V0:Aloc≤V0:=by
  rintro x ⟨r,s,hs,rfl⟩
  refine⟨⟨r.1,hA0_le_Rtu r.2⟩,⟨s.1,hA0_le_Rtu s.2⟩, ?_,rfl⟩
  intro hs_pu
  have hex_c:∃c:C,s-algebraMap C A0 c∈m0:=by
   have hsub:A0≤{z:K | ∃(hz:z∈A0) (c:C),(⟨z,hz⟩:A0)-algebraMap C A0 c∈m0}:=by
    intro z hz
    refine Algebra.adjoin_induction ?_ (fun c=>⟨A0.algebraMap_mem c,c,by simp⟩)
     (fun x y hx hy ⟨_,c1,h1⟩ ⟨_,c2,h2⟩=>⟨A0.add_mem hx hy,c1+c2,by
      have heq:(⟨x+y,A0.add_mem hx hy⟩:A0)-algebraMap C A0 (c1+c2) =
        (⟨x,hx⟩-algebraMap C A0 c1)+(⟨y,hy⟩-algebraMap C A0 c2):=by
       apply Subtype.ext;simp;ring
      rw[heq];exact m0.add_mem h1 h2⟩)
     (fun x y hx hy ⟨_,c1,h1⟩ ⟨_,c2,h2⟩=>⟨A0.mul_mem hx hy,c1*c2,by
      have heq:(⟨x*y,A0.mul_mem hx hy⟩:A0)-algebraMap C A0 (c1*c2) =
        (⟨x,hx⟩-algebraMap C A0 c1)*⟨y,hy⟩+algebraMap C A0 c1*(⟨y,hy⟩-algebraMap C A0 c2):=by
       apply Subtype.ext;simp;ring
      rw[heq];exact m0.add_mem (m0.mul_mem_right _ h1) (m0.mul_mem_left _ h2)⟩) hz
    rintro z (hz | hz)
    · rw[hz];exact⟨uA.2,0,by simp[m0,uA];exact Ideal.subset_span (Set.mem_insert uA {vA})⟩
    · rw[Set.mem_singleton_iff.mp hz]
      exact⟨vA.2,0,by simp[m0,vA];exact Ideal.subset_span (Set.mem_insert_of_mem uA rfl)⟩
   obtain⟨_,c,hc⟩:=hsub s.2
   exact⟨c,hc⟩
  obtain⟨c,hc⟩:=hex_c
  have hc0:c≠0:=fun h0=>hs (by simpa[h0] using hc)
  have hdiff_pu:(⟨s.1,hA0_le_Rtu s.2⟩:Rtu)-algebraMap C Rtu c∈pu:=hm0_le_pu _ hc
  have hc_pu:algebraMap C Rtu c∈pu:=by
   have heq:algebraMap C Rtu c=⟨s.1,hA0_le_Rtu s.2⟩-(⟨s.1,hA0_le_Rtu s.2⟩-algebraMap C Rtu c):=by ring
   rw[heq];exact pu.sub_mem hs_pu hdiff_pu
  exact hpu_prime.ne_top (Ideal.eq_top_of_isUnit_mem pu hc_pu ((IsUnit.mk0 c hc0).map (algebraMap C Rtu)))
 have hu_mem_E:u∈E.1:=(ordVal_nonneg_iff S E hu0).mp (by omega)
 have hu_mE:(⟨u,hu_mem_E⟩:E.1)∈maximalIdeal E.1:=
  ((dvrOrd_pos_iff E.1 hu0).mp (show 0<S.ordVal E u by omega)).2
 have hKt_le_E:Kt.toSubalgebra≤E.1:=blowupDVR_Kt_le_E S E hu0 hv0 hu1 hv1 ht_nc
 have hRtu_le_E:Rtu≤E.1:=by
  intro x hx
  change x∈Algebra.adjoin Kt ({u}:Set K) at hx
  refine Algebra.adjoin_induction ?_ (fun c=>hKt_le_E c.2)
   (fun _ _ _ _ h1 h2=>E.1.add_mem h1 h2) (fun _ _ _ _ h1 h2=>E.1.mul_mem h1 h2) hx
  rintro z hz;rw[Set.mem_singleton_iff.mp hz];exact hu_mem_E
 have hV0_le_E:V0≤E.1:=by
  rintro x ⟨r,s,hs,rfl⟩
  let q:Polynomial Kt:=eRingU.symm s
  have hsq:s=eRingU q:=(eRingU.apply_symm_apply s).symm
  have hq0:q.coeff 0≠0:=fun h0=>hs (by
   rw[hsq, ←hpu_map]
   exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
  have hdivX:q-Polynomial.C (q.coeff 0)∈pX:=
   Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by simp))
  obtain⟨g,hg⟩:=Ideal.mem_span_singleton.mp hdivX
  have hs_eq:s.1=(q.coeff 0).1+u*(eRingU g).1:=by
   have h1:q=Polynomial.C (q.coeff 0)+Polynomial.X*g:=by linear_combination hg
   have h2:=congr_arg (fun f=>(eRingU f).1) h1
   rw[←hsq,map_add,map_mul,Subalgebra.coe_add,Subalgebra.coe_mul,heRingU_X] at h2
   simpa[eRingU,ePolyU] using h2
  have hq0_unit:IsUnit (⟨(q.coeff 0).1,hKt_le_E (q.coeff 0).2⟩:E.1):=
   isUnit_iff_exists_inv.mpr ⟨⟨((q.coeff 0)⁻¹).1,hKt_le_E ((q.coeff 0)⁻¹).2⟩,
    Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hq0))⟩
  have hs_unit:IsUnit (⟨s.1,hRtu_le_E s.2⟩:E.1):=by
   rw[←IsLocalRing.notMem_maximalIdeal]
   intro hs_mE
   have hu_term:(⟨u*(eRingU g).1,E.1.mul_mem hu_mem_E (hRtu_le_E (eRingU g).2)⟩:E.1)∈maximalIdeal E.1:=
    (maximalIdeal E.1).mul_mem_right ⟨(eRingU g).1,hRtu_le_E (eRingU g).2⟩ hu_mE
   have hc_mE:(⟨(q.coeff 0).1,hKt_le_E (q.coeff 0).2⟩:E.1)∈maximalIdeal E.1:=by
    have heq:(⟨(q.coeff 0).1,hKt_le_E (q.coeff 0).2⟩:E.1) =
      ⟨s.1,hRtu_le_E s.2⟩-⟨u*(eRingU g).1,E.1.mul_mem hu_mem_E (hRtu_le_E (eRingU g).2)⟩:=by
     apply Subtype.ext
     change (q.coeff 0).1=s.1-u*(eRingU g).1
     linear_combination -hs_eq
    rw[heq];exact(maximalIdeal E.1).sub_mem hs_mE hu_term
   exact(IsLocalRing.notMem_maximalIdeal.mpr hq0_unit) hc_mE
  have hs0:s.1≠0:=Subtype.coe_ne_coe.mpr hs_unit.ne_zero
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (hRtu_le_E r.2) (w⁻¹:E.1ˣ).1.2
 have hKt_le_K0:Kt≤K0:=IntermediateField.adjoin_le_iff.mpr (by
  rintro z hz;rw[Set.mem_singleton_iff.mp hz]
  exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem u rfl))
   (IntermediateField.subset_adjoin C _ (Set.mem_insert u {v})))
 have hRtu_le_K0:Rtu.toSubring≤K0.toSubring:=by
  intro x hx
  change x∈Algebra.adjoin Kt ({u}:Set K) at hx
  refine Algebra.adjoin_induction ?_ (fun c=>hKt_le_K0 c.2)
   (fun _ _ _ _ h1 h2=>add_mem h1 h2) (fun _ _ _ _ h1 h2=>mul_mem h1 h2) hx
  rintro z hz;rw[Set.mem_singleton_iff.mp hz]
  exact IntermediateField.subset_adjoin C _ (Set.mem_insert u {v})
 have hV0_le_K0:V0.toSubring≤K0.toSubring:=by
  rintro x ⟨r,s,_,rfl⟩;exact IntermediateField.div_mem _ (hRtu_le_K0 r.2) (hRtu_le_K0 s.2)
 have hfrac:∀x:K0, ∃(a b:V0),b≠0∧x.1=a.1/b.1:=by
  let F_frac:IntermediateField C K:=
   { carrier:={x:K | ∃a b:V0,b≠0∧x=a.1/b.1}
     zero_mem':=⟨0,1,one_ne_zero,by simp⟩
     one_mem':=⟨1,1,one_ne_zero,by simp⟩
     add_mem':=by
      rintro _ _ ⟨a1,b1,hb1,rfl⟩ ⟨a2,b2,hb2,rfl⟩
      have hb10:b1.1≠0:=Subtype.coe_ne_coe.mpr hb1
      have hb20:b2.1≠0:=Subtype.coe_ne_coe.mpr hb2
      refine⟨a1*b2+a2*b1,b1*b2,mul_ne_zero hb1 hb2, ?_⟩
      simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [hb10,hb20]
     mul_mem':=by
      rintro _ _ ⟨a1,b1,hb1,rfl⟩ ⟨a2,b2,hb2,rfl⟩
      exact⟨a1*a2,b1*b2,mul_ne_zero hb1 hb2,by simp only[Subalgebra.coe_mul];ring⟩
     inv_mem':=by
      rintro _ ⟨a,b,hb,rfl⟩
      by_cases ha:a=0
      · rw[ha];exact⟨0,1,one_ne_zero,by simp⟩
      · exact⟨b,a,ha,by rw[inv_div]⟩
     algebraMap_mem':=fun c=>⟨algebraMap C V0 c,1,one_ne_zero,by simp⟩ }
  have hK0_le:K0≤F_frac:=IntermediateField.adjoin_le_iff.mpr (by
   rintro z (hz | hz)
   · rw[hz];exact⟨⟨u,le_locSubalgebra Rtu pu hu_Rtu⟩,1,one_ne_zero,by simp⟩
   · rw[Set.mem_singleton_iff.mp hz]
     exact⟨⟨v,le_locSubalgebra Rtu pu (hA0_le_Rtu vA.2)⟩,1,one_ne_zero,by simp⟩)
  intro x;exact hK0_le x.2
 have hu_V0:u∈V0:=le_locSubalgebra Rtu pu hu_Rtu
 have hmax_V0:maximalIdeal V0=Ideal.span ({⟨u,hu_V0⟩}:Set V0):=by
  have hmap:=IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ:=V0) pu
  rw[←hmap,Ideal.map_span,Set.image_singleton];rfl
 have hres_Kt:∀z:V0, ∃c:Kt,z-⟨c.1,hKt_le_V0 c.2⟩∈Ideal.span ({⟨u,hu_V0⟩}:Set V0):=by
  intro z
  obtain⟨r,s,hs,hz⟩:=z.2
  let fr:=eRingU.symm r
  let fs:=eRingU.symm s
  have hfr:r=eRingU fr:=(eRingU.apply_symm_apply r).symm
  have hfs:s=eRingU fs:=(eRingU.apply_symm_apply s).symm
  have hfs0:fs.coeff 0≠0:=fun h0=>hs (by
   rw[hfs, ←hpu_map]
   exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
  let c:Kt:=fr.coeff 0/fs.coeff 0
  refine⟨c, ?_⟩
  have hsub_pX:fr-Polynomial.C c*fs∈pX:=by
   rw[Ideal.mem_span_singleton,Polynomial.X_dvd_iff]
   simp[c,div_mul_cancel₀ _ hfs0]
  have hsub_pu:r-⟨c.1,hKt_le_Rtu c.2⟩*s∈pu:=by
   rw[←hpu_map]
   have h1:eRingU (fr-Polynomial.C c*fs)=r-⟨c.1,hKt_le_Rtu c.2⟩*s:=by
    rw[map_sub,map_mul, ←hfr, ←hfs]
    congr 1;apply Subtype.ext;simp[eRingU,ePolyU]
   rw[←h1]
   exact Ideal.mem_map_of_mem _ hsub_pX
  obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp hsub_pu
  have hz_sub:z-⟨c.1,hKt_le_V0 c.2⟩ =
    ⟨u,hu_V0⟩*⟨a.1/s.1,⟨a,s,hs,rfl⟩⟩:=by
   apply Subtype.ext
   change z.1-c.1=u*(a.1/s.1)
   have haval:r.1-c.1*s.1=u*a.1:=congr_arg Subtype.val ha
   have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact pu.zero_mem)
   rw[hz];field_simp [hs0];linear_combination haval
  rw[hz_sub]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
 have hdenom_Kt:∀z:V0, ∃(f g:Polynomial Kt),
   g.coeff 0≠0∧z.1=Polynomial.aeval u f/Polynomial.aeval u g:=by
  intro z
  obtain⟨r,s,hs,hz⟩:=z.2
  refine⟨eRingU.symm r,eRingU.symm s, ?_, ?_⟩
  · intro h0
    exact hs (by
     rw[←eRingU.apply_symm_apply s, ←hpu_map]
     exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
  · rw[hz, ←hePolyU_val, ←hePolyU_val]
    have hr:(ePolyU (eRingU.symm r)).1=r.1:=congr_arg Subtype.val (eRingU.apply_symm_apply r)
    have hs':(ePolyU (eRingU.symm s)).1=s.1:=congr_arg Subtype.val (eRingU.apply_symm_apply s)
    rw[hr,hs']
 exact
  { K0:=K0
    Kt:=Kt
    hK0:=rfl
    hKt:=rfl
    V0:=V0
    hDVR:=hDVR_V0
    hAloc_le:=hAloc_le_V0
    hV0_le_E:=hV0_le_E
    hKt_le_V0:=hKt_le_V0
    hV0_le_K0:=hV0_le_K0
    hu_mem:=hu_V0
    hfrac:=hfrac
    hmax_eq:=hmax_V0
    hres_Kt:=hres_Kt
    hdenom_Kt:=hdenom_Kt }
end BlowupDVRAndNakayama
end
end CastelnuovoLocal7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace CastelnuovoContract7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 P2CechSerre7000 SurfaceAsympRR7000 CastelnuovoLocal7000
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section ContractedData
structure ContractedPtData(S:SmoothProjSurface C K) (E:S.toProjModel.PrimeDiv)
  (S':ProjModel C K)(H':S.Div) where
 hE_smooth:SmoothAdjunction7000.IsSmoothCurve S E
 hnum:2≤S'.numCoords
 hcoords_mem:∀i,S'.coords i∈divSpace S H'
 h0_ordE:S.ordVal E (S'.coords 0)= -H' E
 h1_ordE:S.ordVal E (S'.coords 1)= -H' E+1
 h2_ordE:S.ordVal E (S'.coords 2)= -H' E+1
 h_i_ordE:∀i:Fin (S'.numCoords+1),i≠0→ -H' E+1≤S.ordVal E (S'.coords i)
 h_no_common:∀P:S.toProjModel.ClosedPt,
  IsUnit (⟨S'.coords 0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩:P.1) ∨
  IsUnit (⟨S'.coords 1/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 1)⟩:P.1) ∨
  IsUnit (⟨S'.coords 2/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 2)⟩:P.1)
 h_s0_E:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  IsUnit (⟨S'.coords 0/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩:P.1)
 P_u:S.toProjModel.ClosedPt
 P_v:S.toProjModel.ClosedPt
 hPuE:P_u.onDiv E
 hPvE:P_v.onDiv E
 hPuv:P_u≠P_v
 h_s1_mem:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  S'.coords 1/(localDivEq S P H'*(localEq S P E).1)∈P.1
 h_s2_mem:∀P:S.toProjModel.ClosedPt,P.onDiv E →
  S'.coords 2/(localDivEq S P H'*(localEq S P E).1)∈P.1
 h_s1_E:∀P:S.toProjModel.ClosedPt,(hPE:P.onDiv E)→ P≠P_u →
  IsUnit (⟨S'.coords 1/(localDivEq S P H'*(localEq S P E).1),h_s1_mem P hPE⟩:P.1)
 h_s1_Pu:LocalSurface2D7000.localInterLength P_u.1
  ⟨S'.coords 1/(localDivEq S P_u H'*(localEq S P_u E).1),h_s1_mem P_u hPuE⟩ (localEq S P_u E)=1
 h_s2_Pv:LocalSurface2D7000.localInterLength P_v.1
  ⟨S'.coords 2/(localDivEq S P_v H'*(localEq S P_v E).1),h_s2_mem P_v hPvE⟩ (localEq S P_v E)=1
 h_s2_Pu:IsUnit (⟨S'.coords 2/(localDivEq S P_u H'*(localEq S P_u E).1),h_s2_mem P_u hPuE⟩:P_u.1)
 h_bpf_off_E:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E →
  ∃α:Fin (S'.numCoords+1),α≠0 ∧
   IsUnit (⟨S'.coords α/localDivEq S P H',div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem α)⟩:P.1)
namespace ContractedPtData
variable{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
variable{S':ProjModel C K}{H':S.Div}
def u(_D:ContractedPtData S E S' H'):K:=S'.coords 1/S'.coords 0
def v(_D:ContractedPtData S E S' H'):K:=S'.coords 2/S'.coords 0
def t(D:ContractedPtData S E S' H'):K:=D.v/D.u
lemma u_ne_zero(D:ContractedPtData S E S' H'):D.u≠0:=
 div_ne_zero (S'.coords_ne_zero 1) (S'.coords_ne_zero 0)
lemma v_ne_zero(D:ContractedPtData S E S' H'):D.v≠0:=
 div_ne_zero (S'.coords_ne_zero 2) (S'.coords_ne_zero 0)
lemma neq7(D:ContractedPtData S E S' H'):D.t=S'.coords 2/S'.coords 1:=by
 unfold t v u;field_simp [S'.coords_ne_zero 0,S'.coords_ne_zero 1]
lemma ordVal_u(D:ContractedPtData S E S' H'):S.ordVal E D.u=1:=by
 unfold u
 rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 1) (S'.coords_ne_zero 0),
  D.h1_ordE,D.h0_ordE];omega
lemma ordVal_v(D:ContractedPtData S E S' H'):S.ordVal E D.v=1:=by
 unfold v
 rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 2) (S'.coords_ne_zero 0),
  D.h2_ordE,D.h0_ordE];omega
lemma ordVal_t(D:ContractedPtData S E S' H'):S.ordVal E D.t=0:=by
 unfold t
 rw[SurfaceCanonical7000.ordVal_div S E D.v_ne_zero D.u_ne_zero,D.ordVal_v,D.ordVal_u];omega
lemma t_mem_E(D:ContractedPtData S E S' H'):D.t∈E.1:=by
 have ht0:D.t≠0:=div_ne_zero D.v_ne_zero D.u_ne_zero
 exact(ordVal_nonneg_iff S E ht0).mp (by rw[D.ordVal_t])
lemma u_mem_E(D:ContractedPtData S E S' H'):D.u∈E.1:=
 (ordVal_nonneg_iff S E D.u_ne_zero).mp (by rw[D.ordVal_u];omega)
lemma v_mem_E(D:ContractedPtData S E S' H'):D.v∈E.1:=
 (ordVal_nonneg_iff S E D.v_ne_zero).mp (by rw[D.ordVal_v];omega)
lemma t_mem_closedPt(D:ContractedPtData S E S' H'){P:S.toProjModel.ClosedPt}
  (hPE:P.onDiv E)(hne:P≠D.P_u):D.t∈P.1:=by
 have hu1:=D.h_s1_E P hPE hne
 obtain⟨w,hw⟩:=hu1
 have hden0:S'.coords 1/(localDivEq S P H'*(localEq S P E).1)≠0:=
  div_ne_zero (S'.coords_ne_zero 1) (mul_ne_zero (localDivEq_ne_zero S P H') (localEq_val_ne_zero S P E))
 have hwinv:(w⁻¹:P.1ˣ).1.1=(S'.coords 1/(localDivEq S P H'*(localEq S P E).1))⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=S'.coords 1/(localDivEq S P H'*(localEq S P E).1):=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hden0;rw[mul_inv_cancel₀ hden0, ←h2];exact h1
 have hteq:D.t=(S'.coords 2/(localDivEq S P H'*(localEq S P E).1))*(w⁻¹:P.1ˣ).1.1:=by
  rw[hwinv,D.neq7]
  field_simp [localDivEq_ne_zero S P H',localEq_val_ne_zero S P E,S'.coords_ne_zero 1]
 rw[hteq]
 exact P.1.mul_mem (D.h_s2_mem P hPE) (w⁻¹:P.1ˣ).1.2
private lemma coprime_localEq_of_ordVal_zero(S:SmoothProjSurface C K)(E:S.toProjModel.PrimeDiv)
  {P:S.toProjModel.ClosedPt}(hPE:P.onDiv E)
  {a:P.1}(ha0:a≠0)(ha_ordE:S.ordVal E a.1=0):
  ∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ (a∈p∧localEq S P E∈p):=by
 intro p hp hht ⟨hap,heP⟩
 have hq:=primeDiv_comap_height_one S P E hPE
 have hq_span:=localEq_span_of_onDiv S P E hPE
 have hpr:(Ideal.span ({localEq S P E}:Set P.1)).IsPrime:=hq_span ▸ hq.1
 have hne_bot:Ideal.span ({localEq S P E}:Set P.1)≠ ⊥ := hq_span ▸ hq.2.1
 have hspan_lt_max:Ideal.span ({localEq S P E}:Set P.1)< maximalIdeal P.1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpr.ne_top) (hq_span ▸ hq.2.2.1)
 have hle:Ideal.span ({localEq S P E}:Set P.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr heP
 have hp_lt_max:p< maximalIdeal P.1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((IsSmoothLocal2D.height_eq_one_iff p).mp hht).2
 have hEq_p:p=Ideal.span ({localEq S P E}:Set P.1):=
  (IsSmoothLocal2D.eq_of_prime_lt_prime hne_bot hp_lt_max hle).symm
 rw[hEq_p] at hap
 obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
 have hq0:q.1≠0:=fun h0=>ha0 (by
  have hq_zero:q=0:=Subtype.ext h0
  rw[hq_zero,mul_zero] at hq_eq;exact hq_eq)
 have hval:a.1=(localEq S P E).1*q.1:=congr_arg Subtype.val hq_eq
 rw[hval,ordVal_mul S E (localEq_val_ne_zero S P E) hq0,ordVal_localEq_self S P E hPE] at ha_ordE
 have hq_nn:0≤S.ordVal E q.1:=(ordVal_nonneg_iff S E hq0).mpr (hPE q.2)
 omega
lemma tInv_mem_Pu_and_len_one(D:ContractedPtData S E S' H'):
  ∃hmem:D.t⁻¹∈D.P_u.1,
   LocalSurface2D7000.localInterLength D.P_u.1 ⟨D.t⁻¹,hmem⟩ (localEq S D.P_u E)=1:=by
 have hu2:=D.h_s2_Pu
 obtain⟨w,hw⟩:=hu2
 have hden0:S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)≠0:=
  div_ne_zero (S'.coords_ne_zero 2) (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E))
 have hwinv:(w⁻¹:D.P_u.1ˣ).1.1=(S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1))⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1):=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hden0;rw[mul_inv_cancel₀ hden0, ←h2];exact h1
 have hteq:D.t⁻¹=(S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1))*(w⁻¹:D.P_u.1ˣ).1.1:=by
  rw[hwinv,D.neq7,inv_div]
  field_simp [localDivEq_ne_zero S D.P_u H',localEq_val_ne_zero S D.P_u E,S'.coords_ne_zero 2]
 have hmem:D.t⁻¹∈D.P_u.1:=hteq ▸ D.P_u.1.mul_mem (D.h_s1_mem D.P_u D.hPuE) (w⁻¹:D.P_u.1ˣ).1.2
 refine⟨hmem, ?_⟩
 let f1:D.P_u.1:=⟨S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1),D.h_s1_mem D.P_u D.hPuE⟩
 have hprod:(⟨D.t⁻¹,hmem⟩:D.P_u.1)=f1*(w⁻¹:D.P_u.1ˣ).1:=Subtype.ext hteq
 rw[hprod]
 have hf1_ne0:f1≠0:=fun h0=>by
  have:S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)=0:=congr_arg Subtype.val h0
  exact div_ne_zero (S'.coords_ne_zero 1)
   (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E)) this
 have hord_f1:S.ordVal E f1.1=0:=by
  change S.ordVal E (S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1))=0
  rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 1)
   (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E)),
   ordVal_mul S E (localDivEq_ne_zero S D.P_u H') (localEq_val_ne_zero S D.P_u E),
   ordVal_localDivEq S D.P_u H' E D.hPuE,ordVal_localEq_self S D.P_u E D.hPuE,D.h1_ordE];omega
 have hcop_f1:=coprime_localEq_of_ordVal_zero S E D.hPuE hf1_ne0 hord_f1
 have hcop_w:∀(p:Ideal D.P_u.1) [p.IsPrime],p.height=1→ ¬ ((w⁻¹:D.P_u.1ˣ).1∈p∧localEq S D.P_u E∈p):=
  fun p hp _ ⟨hwm,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hwm (w⁻¹:D.P_u.1ˣ).isUnit)
 rw[LocalSurface2D7000.localInterLength_mul_left hf1_ne0 (w⁻¹:D.P_u.1ˣ).ne_zero (localEq_ne_zero S D.P_u E)
  hcop_f1 hcop_w,LocalSurface2D7000.localInterLength_unit_left D.P_u.1 (w⁻¹:D.P_u.1ˣ).isUnit,add_zero]
 exact D.h_s1_Pu
omit [IsAlgClosed C] in
private lemma place_ord_pow{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (v:CurveRR7000.Place C L){x:L}(hx:x≠0)(m:ℕ):
  CurveRR7000.Place.ord C L v (x^m)=(m:ℤ)*CurveRR7000.Place.ord C L v x:=by
 induction m with
 | zero=>simp[CurveRR7000.Place.ord_one]
 | succ m ih=>
  rw[pow_succ,CurveRR7000.Place.ord_mul C L v (pow_ne_zero m hx) hx,ih]
  push_cast;ring
private lemma rrSpace_v0_span_powers{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  [CurveRR7000.IsConstantField C L]
  (v0:CurveRR7000.Place C L)(tRes:L)(htRes_ne0:tRes≠0)
  (hord_v0:CurveRR7000.Place.ord C L v0 tRes= -1)
  (hord_nn:∀v,v≠v0→0≤CurveRR7000.Place.ord C L v tRes)
  (n:ℕ)(f:L)(hf:f∈CurveRR7000.rrSpace C L (Finsupp.single v0 (n:ℤ))):
  ∃p:C[X],f=Polynomial.aeval tRes p:=by
 let Dn:CurveRR7000.Divisor C L:=Finsupp.single v0 (n:ℤ)
 have hDn_nn:(0:CurveRR7000.Divisor C L)≤Dn:=by
  intro v;dsimp only[Dn];by_cases hv:v=v0
  · subst hv;simp
  · rw[Finsupp.single_eq_of_ne hv];rfl
 have hspec_le:CurveRR7000.speciality C L Dn≤CurveRR7000.genus C L:=by
  have hle:CurveRR7000.Adele.sumDiag C L 0≤CurveRR7000.Adele.sumDiag C L Dn:=
   sup_le_sup_right (CurveRR7000.Adele.ofDiv_mono C L hDn_nn) _
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
 have hrr_le:CurveRR7000.rrDim C L Dn≤n+1:=by
  have hrr:=CurveRR7000.riemannRoch_weak C L Dn
  have hdeg:CurveRR7000.Divisor.deg C L Dn=(n:ℤ):=by
   rw[CurveRR7000.Divisor.deg_single,CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L,Nat.cast_one,mul_one]
  rw[hdeg] at hrr
  omega
 have hval_t0:CurveRR7000.Place.val C L v0 tRes=WithZero.exp (1:ℤ):=by
  have:=CurveRR7000.Place.val_eq_exp_neg_ord C L v0 htRes_ne0
  rw[hord_v0] at this;simpa using this
 have hpow_mem:∀k:Fin (n+1),tRes^k.1∈CurveRR7000.rrSpace C L Dn:=fun k v=>by
  rw[map_pow]
  by_cases hv:v=v0
  · subst hv
    rw[hval_t0, ←WithZero.exp_nsmul]
    dsimp only[Dn];rw[Finsupp.single_eq_same]
    exact WithZero.exp_le_exp.mpr (by simp;omega)
  · have hval_le1:CurveRR7000.Place.val C L v tRes≤1:=by
     rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v htRes_ne0]
     exact WithZero.exp_le_exp.mpr (by have:=hord_nn v hv;omega)
    calc (CurveRR7000.Place.val C L v tRes)^k.1≤1^k.1:=pow_le_pow_left' hval_le1 k.1
     _=1:=one_pow k.1
     _=WithZero.exp (Dn v):=by
      dsimp only[Dn];rw[Finsupp.single_eq_of_ne hv];rfl
 let φ:(Fin (n+1)→ C) →ₗ[C] CurveRR7000.rrSpace C L Dn:=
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
  have hval_lhs:CurveRR7000.Place.val C L v0 (algebraMap C L (c kmax)*tRes^kmax.1) =
    WithZero.exp (kmax.1:ℤ):=by
   rw[map_mul,map_pow,CurveRR7000.Place.val_algebraMap_F C L v0 hkmax_ne0,one_mul,
    hval_t0, ←WithZero.exp_nsmul];simp
  have hval_rhs:CurveRR7000.Place.val C L v0
    (-(∑k∈Finset.univ.erase kmax,algebraMap C L (c k)*tRes^k.1)) <
    WithZero.exp (kmax.1:ℤ):=by
   rw[Valuation.map_neg]
   have hlt_all:∀k∈Finset.univ.erase kmax,
     CurveRR7000.Place.val C L v0 (algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ):=by
    intro k hk
    by_cases hck:c k=0
    · rw[hck,map_zero,zero_mul,map_zero];exact WithZero.zero_lt_coe _
    · have hk_lt:k<kmax:=lt_of_le_of_ne
       (Finset.le_max' S_nz k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hck⟩))
       (Finset.mem_erase.mp hk).1
      rw[map_mul,map_pow,CurveRR7000.Place.val_algebraMap_F C L v0 hck,one_mul,
       hval_t0, ←WithZero.exp_nsmul]
      exact WithZero.exp_lt_exp.mpr (by simp;exact hk_lt)
   have hsum_lt:∀(T:Finset (Fin (n+1))),
     (∀k∈T,CurveRR7000.Place.val C L v0 (algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ)) →
     CurveRR7000.Place.val C L v0 (∑k∈T,algebraMap C L (c k)*tRes^k.1)<WithZero.exp (kmax.1:ℤ):=by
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
  have hdim_eq:Module.finrank C (Fin (n+1)→ C)=Module.finrank C (CurveRR7000.rrSpace C L Dn):=by
   have hle1:Module.finrank C (Fin (n+1)→ C)≤Module.finrank C (CurveRR7000.rrSpace C L Dn):=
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
private lemma exists_poly_rat_of_simple_pole{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  [CurveRR7000.IsConstantField C L]
  (v0:CurveRR7000.Place C L)(tRes:L)(htRes_ne0:tRes≠0)
  (ht_nc:tRes∉Set.range (algebraMap C L))
  (hord_v0:CurveRR7000.Place.ord C L v0 tRes= -1)
  (hord_ne_v0:∀v:CurveRR7000.Place C L,v≠v0 →
   0≤CurveRR7000.Place.ord C L v tRes ∧
   ∃c:C,1≤CurveRR7000.Place.ord C L v (tRes-algebraMap C L c))
  (y:L):
  ∃p q:C[X],Polynomial.aeval tRes q≠0∧y=Polynomial.aeval tRes p/Polynomial.aeval tRes q:=by
 by_cases hy0:y=0
 · exact⟨0,1,by simp,by simp[hy0]⟩
 let Sp:=(CurveRR7000.principalDiv C L y).support.filter (fun v=>v≠v0∧CurveRR7000.Place.ord C L v y<0)
 choose cv hcv using fun v:{v:CurveRR7000.Place C L // v≠v0}=>(hord_ne_v0 v.1 v.2).2
 let q:C[X]:= ∏v∈Sp.attach,
  (Polynomial.X-Polynomial.C (cv ⟨v.1,(Finset.mem_filter.mp v.2).2.1⟩)) ^
   (-CurveRR7000.Place.ord C L v.1 y).toNat
 let qL:L:=Polynomial.aeval tRes q
 have hqL_eq:qL= ∏v∈Sp.attach,
   (tRes-algebraMap C L (cv ⟨v.1,(Finset.mem_filter.mp v.2).2.1⟩)) ^
    (-CurveRR7000.Place.ord C L v.1 y).toNat:=by
  dsimp only[qL,q];rw[map_prod]
  refine Finset.prod_congr rfl fun v _=>by simp
 have hqL_ne0:qL≠0:=by
  rw[hqL_eq]
  exact Finset.prod_ne_zero_iff.mpr fun v _=>
   pow_ne_zero _ (fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩)
 let n:ℕ:=(-CurveRR7000.Place.ord C L v0 (qL*y)).toNat
 have hqy_mem:qL*y∈CurveRR7000.rrSpace C L (Finsupp.single v0 (n:ℤ)):=by
  intro v
  have hqy0:qL*y≠0:=mul_ne_zero hqL_ne0 hy0
  rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hqy0]
  refine WithZero.exp_le_exp.mpr ?_
  by_cases hv0:v=v0
  · subst hv0;rw[Finsupp.single_eq_same];dsimp only[n];omega
  · rw[Finsupp.single_eq_of_ne hv0,neg_le,neg_zero,CurveRR7000.Place.ord_mul C L v hqL_ne0 hy0]
    have hord_fac_nn:∀w:{x // x∈Sp},
      0≤CurveRR7000.Place.ord C L v
       ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
        (-CurveRR7000.Place.ord C L w.1 y).toNat):=fun w=>by
     have hne_w:tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)≠0:=
      fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩
     rw[place_ord_pow v hne_w]
     refine mul_nonneg (Nat.cast_nonneg _) ?_
     have hval_le:CurveRR7000.Place.val C L v
       (tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩))≤1:=by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v htRes_ne0]
        exact WithZero.exp_le_exp.mpr (by have:=(hord_ne_v0 v hv0).1;omega)
      · by_cases hcw:cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩=0
        · simp[hcw]
        · rw[CurveRR7000.Place.val_algebraMap_F C L v hcw]
     rw[CurveRR7000.Place.val_eq_exp_neg_ord C L v hne_w] at hval_le
     have:=WithZero.exp_le_exp.mp hval_le;omega
    have hord_qL:CurveRR7000.Place.ord C L v qL =
      ∑w∈Sp.attach,CurveRR7000.Place.ord C L v
       ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
        (-CurveRR7000.Place.ord C L w.1 y).toNat):=by
     rw[hqL_eq]
     have hprod:∀(T:Finset {x // x∈Sp}) (g:{x // x∈Sp}→ L),
       (∀w∈T,g w≠0) →
       CurveRR7000.Place.ord C L v (∏w∈T,g w)= ∑w∈T,CurveRR7000.Place.ord C L v (g w):=by
      intro T g hg
      induction T using Finset.induction_on with
      | empty=>simp[CurveRR7000.Place.ord_one]
      | insert w T hwT ih=>
       rw[Finset.prod_insert hwT,Finset.sum_insert hwT,
        CurveRR7000.Place.ord_mul C L v (hg w (Finset.mem_insert_self _ _))
         (Finset.prod_ne_zero_iff.mpr fun w' hw'=>hg w' (Finset.mem_insert_of_mem hw')),
        ih fun w' hw'=>hg w' (Finset.mem_insert_of_mem hw')]
     exact hprod Sp.attach _ fun w _=>
      pow_ne_zero _ (fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩)
    rw[hord_qL]
    by_cases hneg:CurveRR7000.Place.ord C L v y<0
    · have hv_mem:v∈Sp:=Finset.mem_filter.mpr
       ⟨Finsupp.mem_support_iff.mpr (by rw[CurveRR7000.principalDiv_apply C L hy0 v];omega),hv0,hneg⟩
      let gTerm:{x // x∈Sp}→ℤ:=fun w=>
       CurveRR7000.Place.ord C L v
        ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
         (-CurveRR7000.Place.ord C L w.1 y).toNat)
      have hterm_ge: -CurveRR7000.Place.ord C L v y≤gTerm ⟨v,hv_mem⟩:=by
       dsimp only[gTerm]
       have hne_w:tRes-algebraMap C L (cv ⟨v,hv0⟩)≠0:=
        fun h0=>ht_nc ⟨_,(sub_eq_zero.mp h0).symm⟩
       rw[place_ord_pow v hne_w]
       have hge1:=hcv ⟨v,hv0⟩
       have htoNat:((-CurveRR7000.Place.ord C L v y).toNat:ℤ)= -CurveRR7000.Place.ord C L v y:=
        Int.toNat_of_nonneg (by omega)
       rw[htoNat];nlinarith
      have hsum_ge:gTerm ⟨v,hv_mem⟩≤ ∑w∈Sp.attach,gTerm w:=
       Finset.single_le_sum (fun w _=>hord_fac_nn w) (Finset.mem_attach Sp ⟨v,hv_mem⟩)
      change 0≤(∑w∈Sp.attach,gTerm w)+CurveRR7000.Place.ord C L v y
      omega
    · have hsum_nn:0≤ ∑w∈Sp.attach,CurveRR7000.Place.ord C L v
        ((tRes-algebraMap C L (cv ⟨w.1,(Finset.mem_filter.mp w.2).2.1⟩)) ^
         (-CurveRR7000.Place.ord C L w.1 y).toNat):=
       Finset.sum_nonneg fun w _=>hord_fac_nn w
      omega
 obtain⟨p,hp⟩:=rrSpace_v0_span_powers v0 tRes htRes_ne0 hord_v0 (fun v hv=>(hord_ne_v0 v hv).1) n (qL*y) hqy_mem
 exact⟨p,q,hqL_ne0,eq_div_of_mul_eq hqL_ne0 (by rw[mul_comm,hp])⟩
theorem residueField_E_eq_Kt(D:ContractedPtData S E S' H'):
  let Kt:IntermediateField C K:=IntermediateField.adjoin C ({D.t}:Set K)
  (IsLocalRing.residue E.1 ⟨D.t,D.t_mem_E⟩∉Set.range (algebraMap C (IsLocalRing.ResidueField E.1))) ∧
  (∀z:E.1, ∃(c:Kt)(hc:c.1∈E.1),z-⟨c.1,hc⟩∈Ideal.span ({⟨D.u,D.u_mem_E⟩}:Set E.1)):=by
 intro Kt
 let L:=IsLocalRing.ResidueField E.1
 let tRes:L:=IsLocalRing.residue E.1 ⟨D.t,D.t_mem_E⟩
 obtain⟨ψ,hfinL,hsepL⟩:=SmoothAdjunction7000.exists_separating_curve_basis S E
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap C (RatFunc C) c);exact(ψ.commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap C[X] (RatFunc C) (Polynomial.C c))
  exact(ψ.commutes c).symm
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=ψ (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
  exact(ψ.commutes c).symm
 have:FiniteDimensional (RatFunc C) L:=hfinL
 have:Algebra.IsSeparable (RatFunc C) L:=hsepL
 have:CurveRR7000.IsConstantField C L:=CurveRR7000.IsConstantField.of_isAlgClosed C L
 obtain⟨e,_,he_len⟩:=SmoothAdjunction7000.smooth_place_bijection S E D.hE_smooth
 let v0:CurveRR7000.Place C L:=e ⟨D.P_u,D.hPuE⟩
 have htRes_ne0:tRes≠0:=fun h0=>by
  have hpos:0<S.ordVal E D.t:=
   (dvrOrd_pos_iff E.1 (div_ne_zero D.v_ne_zero D.u_ne_zero)).mpr
    ⟨D.t_mem_E,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
  rw[D.ordVal_t] at hpos;omega
 have hord_v0:CurveRR7000.Place.ord C L v0 tRes= -1:=by
  obtain⟨htInv_mem,hlen1⟩:=D.tInv_mem_Pu_and_len_one
  have htInv_ne0:(⟨D.t⁻¹,htInv_mem⟩:D.P_u.1)≠0:=
   fun h0=>inv_ne_zero (div_ne_zero D.v_ne_zero D.u_ne_zero) (congr_arg Subtype.val h0)
  have htInv_ordE:S.ordVal E D.t⁻¹=0:=by rw[ordVal_inv S E D.t,D.ordVal_t,neg_zero]
  have hord_inv:=he_len ⟨D.P_u,D.hPuE⟩ ⟨D.t⁻¹,htInv_mem⟩ htInv_ne0 htInv_ordE
  rw[hlen1] at hord_inv
  have hres_inv:IsLocalRing.residue E.1 ⟨D.t⁻¹,D.hPuE htInv_mem⟩=tRes⁻¹:=by
   apply mul_left_cancel₀ htRes_ne0
   rw[mul_inv_cancel₀ htRes_ne0, ←map_mul]
   have h1:(⟨D.t,D.t_mem_E⟩:E.1)*⟨D.t⁻¹,D.hPuE htInv_mem⟩=1:=
    Subtype.ext (mul_inv_cancel₀ (div_ne_zero D.v_ne_zero D.u_ne_zero))
   rw[h1,map_one]
  rw[hres_inv,CurveRR7000.Place.ord_inv C L v0 htRes_ne0] at hord_inv
  omega
 have ht_nc:tRes∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hc0:c≠0:=fun h0=>htRes_ne0 (by rw[←hc,h0,map_zero])
  have hval1:CurveRR7000.Place.val C L v0 tRes=1:=by
   rw[←hc];exact CurveRR7000.Place.val_algebraMap_F C L v0 hc0
  have hval_exp:=CurveRR7000.Place.val_eq_exp_neg_ord C L v0 htRes_ne0
  rw[hval1,hord_v0] at hval_exp
  have:(0:ℤ)= -(-1:ℤ):=WithZero.exp_injective (by simpa using hval_exp)
  omega
 have hord_ne_v0:∀v:CurveRR7000.Place C L,v≠v0 →
   0≤CurveRR7000.Place.ord C L v tRes ∧
   ∃c:C,1≤CurveRR7000.Place.ord C L v (tRes-algebraMap C L c):=by
  intro v hne
  let P:=e.symm v
  have hPv:e P=v:=e.apply_symm_apply v
  have hPne:P.1≠D.P_u:=fun hEq=>hne (by rw[←hPv];exact congr_arg e (Subtype.ext hEq))
  have htP:D.t∈P.1.1:=D.t_mem_closedPt P.2 hPne
  have hord_nn:0≤CurveRR7000.Place.ord C L v tRes:=by
   rw[←hPv, ←he_len P ⟨D.t,htP⟩ (fun h0=>(div_ne_zero D.v_ne_zero D.u_ne_zero) (congr_arg Subtype.val h0)) D.ordVal_t]
   exact Nat.cast_nonneg _
  let c:C:=P.1.ev ⟨D.t,htP⟩
  refine⟨hord_nn,c, ?_⟩
  have hsub_mP:(⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c∈maximalIdeal P.1.1:=
   P.1.sub_ev_mem_maximalIdeal ⟨D.t,htP⟩
  have hsub_ne0:D.t-algebraMap C K c≠0:=fun h0=>ht_nc ⟨c,by
   have h1:(⟨D.t,D.t_mem_E⟩:E.1)=algebraMap C E.1 c:=Subtype.ext (sub_eq_zero.mp h0)
   change algebraMap C L c=IsLocalRing.residue E.1 ⟨D.t,D.t_mem_E⟩
   rw[h1];rfl⟩
  have hsub_ordE:S.ordVal E (D.t-algebraMap C K c)=0:=by
   have hnn:0≤S.ordVal E (D.t-algebraMap C K c):=
    (ordVal_nonneg_iff S E hsub_ne0).mpr (E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c))
   by_contra hne0
   have hpos:0<S.ordVal E (D.t-algebraMap C K c):=by omega
   have hres0:IsLocalRing.residue E.1 ⟨D.t-algebraMap C K c,E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hsub_ne0).mp hpos).2
   have heq:IsLocalRing.residue E.1 ⟨D.t-algebraMap C K c,E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩ =
     tRes-algebraMap C L c:=by
    have h2:(⟨D.t-algebraMap C K c,E.1.sub_mem D.t_mem_E (E.1.algebraMap_mem c)⟩:E.1) =
      ⟨D.t,D.t_mem_E⟩-algebraMap C E.1 c:=rfl
    rw[h2,map_sub];rfl
   rw[heq] at hres0
   exact ht_nc ⟨c,(sub_eq_zero.mp hres0).symm⟩
  have hlen_pos:1≤LocalSurface2D7000.localInterLength P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (localEq S P.1 E):=by
   by_contra hlt
   have hlen0:LocalSurface2D7000.localInterLength P.1.1
     (⟨D.t,htP⟩-algebraMap C P.1.1 c) (localEq S P.1 E)=0:=by omega
   let I:Ideal P.1.1:=Ideal.span ({(⟨D.t,htP⟩:P.1.1)-algebraMap C P.1.1 c,localEq S P.1 E}:Set P.1.1)
   have hI_le:I≤ maximalIdeal P.1.1:=by
    rw[Ideal.span_le];rintro x (rfl | rfl)
    · exact hsub_mP
    · exact(IsLocalRing.mem_maximalIdeal _).mpr fun hu=>by
       have hord:=ordVal_localEq_self S P.1 E P.2
       have hinv_E:((localEq S P.1 E).1)⁻¹∈E.1:=by
        obtain⟨w,hw⟩:=hu
        have h1:=congr_arg Subtype.val w.mul_inv
        have h2:w.1.1=(localEq S P.1 E).1:=congr_arg Subtype.val hw
        have heq:((localEq S P.1 E).1)⁻¹=(w⁻¹:P.1.1ˣ).1.1:=by
         apply mul_left_cancel₀ (localEq_val_ne_zero S P.1 E)
         rw[mul_inv_cancel₀ (localEq_val_ne_zero S P.1 E), ←h2];exact h1.symm
        rw[heq];exact P.2 (w⁻¹:P.1.1ˣ).1.2
       have hord_neg:0≤S.ordVal E ((localEq S P.1 E).1)⁻¹:=
        (ordVal_nonneg_iff S E (inv_ne_zero (localEq_val_ne_zero S P.1 E))).mpr hinv_E
       rw[ordVal_inv S E (localEq S P.1 E).1,hord] at hord_neg;omega
   have hnt:Nontrivial (P.1.1 ⧸ I):=
    Ideal.Quotient.nontrivial_iff.mpr fun htop=>
     (maximalIdeal.isMaximal P.1.1).ne_top (top_le_iff.mp (htop ▸ hI_le))
   have hpos_len:0<Module.length P.1.1 (P.1.1 ⧸ I):=Module.length_pos_iff.mpr hnt
   have hfin:Module.length P.1.1 (P.1.1 ⧸ I)≠ ⊤ :=
    LocalSurface2D7000.length_quotient_span_pair_ne_top
     (fun h0=>hsub_ne0 (congr_arg Subtype.val h0))
     (coprime_localEq_of_ordVal_zero S E P.2 (fun h0=>hsub_ne0 (congr_arg Subtype.val h0)) hsub_ordE)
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
     ⟨D.t,D.t_mem_E⟩-algebraMap C E.1 c:=rfl
   rw[h1,map_sub];rfl
  rw[hPv,hres_sub] at hord_eq
  have hle_int:(1:ℤ)≤(LocalSurface2D7000.localInterLength P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (localEq S P.1 E):ℤ):=by exact_mod_cast hlen_pos
  change (LocalSurface2D7000.localInterLength P.1.1
    (⟨D.t,htP⟩-algebraMap C P.1.1 c) (localEq S P.1 E):ℤ) =
    CurveRR7000.Place.ord C L v (tRes-algebraMap C L c) at hord_eq
  omega
 refine⟨ht_nc,fun z=> ?_⟩
 let y:L:=IsLocalRing.residue E.1 z
 obtain⟨p,q,hqL_ne0,hy_eq⟩:=
  exists_poly_rat_of_simple_pole v0 tRes htRes_ne0 ht_nc hord_v0 hord_ne_v0 y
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
   exact E.1.mul_mem (E.1.algebraMap_mem c) (E.1.pow_mem D.t_mem_E k)
 have hpoly_res:∀g:C[X],
   IsLocalRing.residue E.1 ⟨Polynomial.aeval D.t g,hpoly_E g⟩=Polynomial.aeval tRes g:=fun g=>by
  induction g using Polynomial.induction_on' with
  | add a b ha hb=>
   have h1:(⟨Polynomial.aeval D.t (a+b),hpoly_E (a+b)⟩:E.1) =
     ⟨Polynomial.aeval D.t a,hpoly_E a⟩+⟨Polynomial.aeval D.t b,hpoly_E b⟩:=Subtype.ext (map_add _ a b)
   rw[h1,map_add,map_add,ha,hb]
  | monomial k c=>
   have h1:(⟨Polynomial.aeval D.t (Polynomial.monomial k c),hpoly_E (Polynomial.monomial k c)⟩:E.1) =
     algebraMap C E.1 c*⟨D.t,D.t_mem_E⟩^k:=Subtype.ext (by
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
 have hmax_E:maximalIdeal E.1=Ideal.span ({⟨D.u,D.u_mem_E⟩}:Set E.1):=by
  have hu_ne:(⟨D.u,D.u_mem_E⟩:E.1)≠0:=fun h0=>D.u_ne_zero (congr_arg Subtype.val h0)
  have hu_nat:dvrOrdNat (⟨D.u,D.u_mem_E⟩:E.1)=1:=by
   have h1:dvrOrd E.1 D.u=(dvrOrdNat (⟨D.u,D.u_mem_E⟩:E.1):ℤ):=dvrOrd_of_mem E.1 hu_ne
   have h2:dvrOrd E.1 D.u=1:=D.ordVal_u
   omega
  obtain⟨wu,hwu⟩:=dvrOrdNat_spec hu_ne
  rw[hu_nat,pow_one] at hwu
  apply le_antisymm
  · intro x hx
    rw[Ideal.mem_span_singleton]
    by_cases hx0:x=0
    · subst hx0;exact dvd_zero _
    · let m:=dvrOrdNat x
      have hx_pos:0< m:=(dvrOrdNat_pos_iff_mem_maximalIdeal hx0).mpr hx
      obtain⟨wx,hwx⟩:=dvrOrdNat_spec hx0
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
    exact(dvrOrdNat_pos_iff_mem_maximalIdeal hu_ne).mp (by omega)
 exact hmax_E ▸ hsub_mE
end ContractedPtData
end ContractedData
section BlowupNorm
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
lemma eq_of_dvr_le_dvr_local{V₁ V₂:Subalgebra C K}
  [IsDiscreteValuationRing V₁][IsFractionRing V₁ K]
  [IsDiscreteValuationRing V₂][IsFractionRing V₂ K]
  (hdom:ProjModel.IsDominatedBy V₁ V₂):V₁=V₂:=by
 apply le_antisymm hdom.1
 intro x hx2
 by_contra hx1
 have hx0:x≠0:=fun h0=>hx1 (h0 ▸ V₁.zero_mem)
 have hord_neg:dvrOrd V₁ x<0:=by
  by_contra hge
  exact hx1 ((dvrOrd_nonneg_iff V₁ hx0).mp (not_lt.mp hge))
 have hinv_pos:0<dvrOrd V₁ x⁻¹:=by rw[dvrOrd_inv V₁ x];omega
 have hinv_m1:=(dvrOrd_pos_iff V₁ (inv_ne_zero hx0)).mp hinv_pos
 have hinv_m2:(⟨x⁻¹,hdom.1 hinv_m1.1⟩:V₂)∈maximalIdeal V₂:=
  hdom.2 ⟨x⁻¹,hinv_m1.1⟩ hinv_m1.2
 have h1_m2:(1:V₂)∈maximalIdeal V₂:=by
  have hprod:(1:V₂)=⟨x,hx2⟩*⟨x⁻¹,hdom.1 hinv_m1.1⟩:=
   Subtype.ext (mul_inv_cancel₀ hx0).symm
  rw[hprod]
  exact(maximalIdeal V₂).mul_mem_left _ hinv_m2
 exact(maximalIdeal.isMaximal V₂).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m2 isUnit_one)
structure BlowupNormContext(S:SmoothProjSurface C K) (E:S.toProjModel.PrimeDiv)
  (S':ProjModel C K)(H':S.Div)(D:ContractedPtData S E S' H') where
 R0:Subalgebra C K
 hR0:R0=S'.affineChart 0
 A0:Subalgebra C K
 hA0:A0=Algebra.adjoin C ({D.u,D.v}:Set K)
 hA0_le_R0:A0≤R0
 hind:AlgebraicIndependent C ![D.u,D.v]
 m0:Ideal A0
 hm0_eq:m0=Ideal.span ({⟨D.u,hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
  ⟨D.v,hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set A0)
 hm0_max:m0.IsMaximal
 Aloc:Subalgebra C K
 hAloc:Aloc= @locSubalgebra C K _ _ _ A0 m0 hm0_max.isPrime
 hAloc_smooth:IsSmoothLocal2D Aloc
 bd:BlowupDVRData S E D.u D.v Aloc
 hFin_K0:FiniteDimensional bd.K0 K
 hSep_K0:Algebra.IsSeparable bd.K0 K
 hR0_le_E:R0≤E.1
 qE:Ideal R0
 hqE_eq:qE=(maximalIdeal E.1).comap (Subalgebra.inclusion hR0_le_E).toRingHom
 hqE_max:qE.IsMaximal
 O_QE:Subalgebra C K
 hOQE:O_QE= @locSubalgebra C K _ _ _ R0 qE hqE_max.isPrime
 hAloc_le_OQE:Aloc≤O_QE
 hOQE_le_E:O_QE≤E.1
 R_norm:Subalgebra C K
 hRnorm_iff:∀x:K,x∈R_norm↔IsIntegral Aloc x
 hAloc_le_Rnorm:Aloc≤R_norm
 hR0_le_Rnorm:R0≤R_norm
 hRnorm_le_E:R_norm≤E.1
 hRnorm_noeth:IsNoetherianRing R_norm
 hRnorm_ic:IsIntegrallyClosed R_norm
 r:ℕ
 b:Fin r→R_norm
 hb_span:∀x:R_norm, ∃c:Fin r→ Aloc,x.1= ∑i,(c i).1*(b i).1
 hb_linIndep:∀c:Fin r→ bd.K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0
 hb_spanK:∀x:K, ∃c:Fin r→ bd.K0,x= ∑i,(c i).1*(b i).1
 M1:Ideal R_norm
 hM1_eq:M1=(maximalIdeal E.1).comap (Subalgebra.inclusion hRnorm_le_E).toRingHom
 hM1_max:M1.IsMaximal
 R1:Subalgebra C K
 hR1:R1= @locSubalgebra C K _ _ _ R_norm M1 hM1_max.isPrime
 hOQE_le_R1:O_QE≤R1
 hR1_le_E:R1≤E.1
 C0:Subalgebra C K
 hC0_iff:∀x:K,x∈C0↔ ∃c:Fin r→ bd.V0,x= ∑i,(c i).1*(b i).1
 hV0_le_C0:bd.V0≤C0
 hRnorm_le_C0:R_norm≤C0
 hC0_le_E:C0≤E.1
 B0:Subalgebra C K
 hB0_iff:∀x:K,x∈B0↔IsIntegral bd.V0 x
 hV0_le_B0:bd.V0≤B0
 hC0_le_B0:C0≤B0
 hB0_le_E:B0≤E.1
 hB0_ded:IsDedekindDomain B0
 hB0_fin_gen:∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→ bd.V0,x.1= ∑g:S_gen,(c g).1*g.1.1
 wE:Ideal B0
 hwE_eq:wE=(maximalIdeal E.1).comap (Subalgebra.inclusion hB0_le_E).toRingHom
 hwE_ne_bot:wE≠ ⊥
 hwE_max:wE.IsMaximal
 N1:Ideal C0
 hN1_eq:N1=(maximalIdeal E.1).comap (Subalgebra.inclusion hC0_le_E).toRingHom
 hN1_max:N1.IsMaximal
 C01:Subalgebra C K
 hC01:C01= @locSubalgebra C K _ _ _ C0 N1 hN1_max.isPrime
 hC01_le_E:C01≤E.1
private lemma mkBlowupNorm_finSep
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  {S':ProjModel C K}{H':S.Div}(D:ContractedPtData S E S' H'):
  let K0:IntermediateField C K:=IntermediateField.adjoin C ({D.u,D.v}:Set K)
  FiniteDimensional K0 K∧Algebra.IsSeparable K0 K:=by
 intro K0
 let R0:Subalgebra C K:=S'.affineChart 0
 let A0:Subalgebra C K:=Algebra.adjoin C ({D.u,D.v}:Set K)
 have hR0_int:∀x∈R0,IsIntegral A0 x:=
  integral_chart0_of_empty_triple_inter S S' H' D.hcoords_mem D.h_no_common
 have hFin_K0:FiniteDimensional K0 K:=by
  let gen:Fin (S'.numCoords+1)→K:=fun i=>S'.coords i/S'.coords 0
  have hK_eq:IntermediateField.adjoin K0 (Set.range gen)= ⊤ := by
   rw[eq_top_iff];intro x _
   have hfrac_R0:IsFractionRing R0 K:=S'.affineChart_isFractionRing 0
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
   obtain⟨p,hp_mon,hp_ev⟩:=hR0_int (gen i) (S'.ratio_mem_affineChart i 0)
   refine⟨p.map (Subring.inclusion hA0_le_K0),hp_mon.map _, ?_⟩
   rw[Polynomial.eval₂_map];exact hp_ev
  have:Finite (Set.range gen):=(Set.finite_range gen).to_subtype
  have hfd_adj:FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range gen)):=
   IntermediateField.finiteDimensional_adjoin (K:=K0) (L:=K) halg
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hK_eq).trans IntermediateField.topEquiv).toLinearEquiv
 have hSep_K0:Algebra.IsSeparable K0 K:=by
  have hu1_Pv:=D.h_s1_E D.P_v D.hPvE D.hPuv.symm
  have hu0_Pv:=D.h_s0_E D.P_v D.hPvE
  obtain⟨w1,hw1⟩:=hu1_Pv
  obtain⟨w0,hw0⟩:=hu0_Pv
  have hs0_ne0:S'.coords 0/localDivEq S D.P_v H'≠0:=
   div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S D.P_v H')
  have hw0_inv:(w0⁻¹:D.P_v.1ˣ).1.1=(S'.coords 0/localDivEq S D.P_v H')⁻¹:=by
   have h1:=congr_arg Subtype.val w0.mul_inv
   have h2:w0.1.1=S'.coords 0/localDivEq S D.P_v H':=congr_arg Subtype.val hw0
   apply mul_left_cancel₀ hs0_ne0;rw[mul_inv_cancel₀ hs0_ne0, ←h2];exact h1
  have hu_eq_Pv:D.u=(w1:D.P_v.1).1*(w0⁻¹:D.P_v.1ˣ).1.1*(localEq S D.P_v E).1:=by
   have hw1v:(w1:D.P_v.1).1=S'.coords 1/(localDivEq S D.P_v H'*(localEq S D.P_v E).1):=
    congr_arg Subtype.val hw1
   rw[hw1v,hw0_inv];unfold ContractedPtData.u
   field_simp [localDivEq_ne_zero S D.P_v H',localEq_val_ne_zero S D.P_v E,S'.coords_ne_zero 0]
  have hu_mem_Pv:D.u∈D.P_v.1:=
   hu_eq_Pv ▸ D.P_v.1.mul_mem (D.P_v.1.mul_mem (w1:D.P_v.1).2 (w0⁻¹:D.P_v.1ˣ).1.2) (localEq S D.P_v E).2
  have hu_span_Pv:Ideal.span ({⟨D.u,hu_mem_Pv⟩}:Set D.P_v.1)=Ideal.span ({localEq S D.P_v E}:Set D.P_v.1):=by
   have hprod:(⟨D.u,hu_mem_Pv⟩:D.P_v.1)=((w1*w0⁻¹:D.P_v.1ˣ):D.P_v.1)*localEq S D.P_v E:=
    Subtype.ext hu_eq_Pv
   rw[hprod]
   exact Ideal.span_singleton_mul_left_unit (w1*w0⁻¹).isUnit _
  have ht_mem_Pv:D.v/D.u∈D.P_v.1:=D.t_mem_closedPt D.hPvE D.hPuv.symm
  have hlen1_Pv:LocalSurface2D7000.localInterLength D.P_v.1 ⟨D.v/D.u,ht_mem_Pv⟩ (localEq S D.P_v E)=1:=by
   have hs1_ne0:S'.coords 1/(localDivEq S D.P_v H'*(localEq S D.P_v E).1)≠0:=
    div_ne_zero (S'.coords_ne_zero 1) (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E))
   have hw1_inv:(w1⁻¹:D.P_v.1ˣ).1.1=(S'.coords 1/(localDivEq S D.P_v H'*(localEq S D.P_v E).1))⁻¹:=by
    have h1:=congr_arg Subtype.val w1.mul_inv
    have h2:w1.1.1=S'.coords 1/(localDivEq S D.P_v H'*(localEq S D.P_v E).1):=congr_arg Subtype.val hw1
    apply mul_left_cancel₀ hs1_ne0;rw[mul_inv_cancel₀ hs1_ne0, ←h2];exact h1
   let f2:D.P_v.1:=⟨S'.coords 2/(localDivEq S D.P_v H'*(localEq S D.P_v E).1),D.h_s2_mem D.P_v D.hPvE⟩
   have ht_eq:(⟨D.v/D.u,ht_mem_Pv⟩:D.P_v.1)=f2*(w1⁻¹:D.P_v.1ˣ).1:=Subtype.ext (by
    change D.v/D.u=(S'.coords 2/(localDivEq S D.P_v H'*(localEq S D.P_v E).1))*(w1⁻¹:D.P_v.1ˣ).1.1
    rw[hw1_inv];unfold ContractedPtData.v ContractedPtData.u
    field_simp [localDivEq_ne_zero S D.P_v H',localEq_val_ne_zero S D.P_v E,S'.coords_ne_zero 0,S'.coords_ne_zero 1])
   rw[ht_eq]
   have hf2_ne0:f2≠0:=fun h0=>
    div_ne_zero (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E))
     (congr_arg Subtype.val h0)
   have hf2_ord:S.ordVal E f2.1=0:=by
    change S.ordVal E (S'.coords 2/(localDivEq S D.P_v H'*(localEq S D.P_v E).1))=0
    rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E)),
     ordVal_mul S E (localDivEq_ne_zero S D.P_v H') (localEq_val_ne_zero S D.P_v E),
     ordVal_localDivEq S D.P_v H' E D.hPvE,ordVal_localEq_self S D.P_v E D.hPvE,D.h2_ordE];omega
   have hcop_f2:=ContractedPtData.coprime_localEq_of_ordVal_zero S E D.hPvE hf2_ne0 hf2_ord
   have hcop_w1:∀(p:Ideal D.P_v.1) [p.IsPrime],p.height=1 →
     ¬ ((w1⁻¹:D.P_v.1ˣ).1∈p∧localEq S D.P_v E∈p):=
    fun p hp _ ⟨hm,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hm (w1⁻¹:D.P_v.1ˣ).isUnit)
   rw[LocalSurface2D7000.localInterLength_mul_left hf2_ne0 (w1⁻¹:D.P_v.1ˣ).ne_zero (localEq_ne_zero S D.P_v E)
    hcop_f2 hcop_w1,LocalSurface2D7000.localInterLength_unit_left D.P_v.1 (w1⁻¹:D.P_v.1ˣ).isUnit,add_zero]
   exact D.h_s2_Pv
  have hjac:SurfaceCanonical7000.jac (C:=C) D.u D.v≠0:=
   jac_uv_ne_zero_of_simple_zero S E D.u_ne_zero hu_mem_Pv ht_mem_Pv hu_span_Pv hlen1_Pv
  have huK0:D.u∈K0:=IntermediateField.subset_adjoin C _ (Set.mem_insert D.u {D.v})
  have hvK0:D.v∈K0:=IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
  exact isSeparable_of_jac_ne_zero hjac K0 huK0 hvK0
 exact⟨hFin_K0,hSep_K0⟩
omit [IsAlgClosed C] in
private lemma mkBlowupNorm_basis
  {u v:K}{A0 Aloc:Subalgebra C K}{m0:Ideal A0} [m0.IsPrime]
  (hA0:A0=Algebra.adjoin C ({u,v}:Set K))
  (hAloc:Aloc=locSubalgebra A0 m0)
  (hAloc_smooth:IsSmoothLocal2D Aloc)
  (K0:IntermediateField C K)(hK0:K0=IntermediateField.adjoin C ({u,v}:Set K))
  (hAloc_le_K0:Aloc.toSubring≤K0.toSubring)
  [FiniteDimensional K0 K][Algebra.IsSeparable K0 K]:
  let R_norm:Subalgebra C K:=(integralClosure Aloc K).restrictScalars C
  IsNoetherianRing R_norm∧IsIntegrallyClosed R_norm ∧
   ∃(r:ℕ) (b:Fin r→R_norm),
    (∀x:R_norm, ∃c:Fin r→ Aloc,x.1= ∑i,(c i).1*(b i).1) ∧
    (∀c:Fin r→K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0) ∧
    (∀x:K, ∃c:Fin r→K0,x= ∑i,(c i).1*(b i).1):=by
 intro R_norm
 let:Algebra Aloc K0:=(Subring.inclusion hAloc_le_K0).toAlgebra
 have:IsScalarTower Aloc K0 K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsFractionRing Aloc K0:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero hs
    (Subtype.ext (show s.1=0 from Subtype.ext_iff.mp h0))),
   fun x=> ?_,fun {a b} hab=>⟨1,by
    simp only[OneMemClass.coe_one,one_mul]
    exact Subtype.ext (congr_arg (fun z:K0=>z.1) hab)⟩⟩
  let F_frac:IntermediateField C K:=
   { carrier:={y:K | ∃p q:Aloc,q≠0∧y=p.1/q.1}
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
     algebraMap_mem':=fun c=>⟨algebraMap C Aloc c,1,one_ne_zero,by simp⟩ }
  have hK0_le:K0≤F_frac:=by
   rw[hK0];refine IntermediateField.adjoin_le_iff.mpr ?_
   rintro y (hy | hy)
   · rw[hy];exact⟨⟨u,hAloc ▸ le_locSubalgebra A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert u {v}))⟩,1,one_ne_zero,by simp⟩
   · rw[Set.mem_singleton_iff.mp hy]
     exact⟨⟨v,hAloc ▸ le_locSubalgebra A0 m0 (hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v)))⟩,
      1,one_ne_zero,by simp⟩
  obtain⟨p,q,hq0,hxpq⟩:=hK0_le x.2
  refine⟨⟨p,⟨q,mem_nonZeroDivisors_of_ne_zero hq0⟩⟩,Subtype.ext ?_⟩
  change x.1*q.1=p.1
  rw[hxpq,div_mul_cancel₀ _ (Subtype.coe_ne_coe.mpr hq0)]
 have:UniqueFactorizationMonoid Aloc:=IsSmoothLocal2D.ufd_of_smoothLocal2D
 have:IsIntegrallyClosed Aloc:=inferInstance
 let R_norm_A:Subalgebra Aloc K:=integralClosure Aloc K
 have hRnorm_fin:Module.Finite Aloc R_norm_A:=IsIntegralClosure.finite Aloc K0 K R_norm_A
 have hRnorm_ic_A:IsIntegrallyClosed R_norm_A:=integralClosure.isIntegrallyClosedOfFiniteExtension K0
 have hRnorm_tf_A:Module.IsTorsionFree Aloc R_norm_A:=IsIntegralClosure.isTorsionFree Aloc K
 have hRnorm_free_A:Module.Free Aloc R_norm_A:=
  IsSmoothLocal2D.free_of_finite_normal_over_smoothLocal2D
 have hRnorm_noeth_A:IsNoetherianRing R_norm_A:=
  isNoetherian_of_tower Aloc (inferInstance:IsNoetherian Aloc R_norm_A)
 let ι:=Module.Free.ChooseBasisIndex Aloc R_norm_A
 let:Fintype ι:=Fintype.ofFinite ι
 let r:ℕ:=Fintype.card ι
 let bas:Module.Basis (Fin r) Aloc R_norm_A:=
  (Module.Free.chooseBasis Aloc R_norm_A).reindex (Fintype.equivFin ι)
 let b:Fin r→R_norm:=fun i=>⟨(bas i).1,(bas i).2⟩
 refine⟨hRnorm_noeth_A,hRnorm_ic_A,r,b, ?_, ?_, ?_⟩
 · intro x
   let xA:R_norm_A:=⟨x.1,x.2⟩
   refine⟨fun i=>bas.repr xA i, ?_⟩
   have hval:(Subalgebra.val R_norm_A) xA=(Subalgebra.val R_norm_A) (∑i:Fin r,bas.repr xA i•bas i):=
    congr_arg (Subalgebra.val R_norm_A) (bas.sum_repr xA).symm
   rw[map_sum] at hval
   exact hval
 · intro c hsum
   choose pair hpair_spec using fun i=>IsLocalization.surj (nonZeroDivisors Aloc) (c i)
   let num:Fin r→ Aloc:=fun i=>(pair i).1
   let den:Fin r→nonZeroDivisors Aloc:=fun i=>(pair i).2
   let d:Aloc:= ∏i:Fin r,(den i).1
   have hd_ne0:d≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>nonZeroDivisors.ne_zero (den i).2
   let a:Fin r→ Aloc:=fun i=>num i * ∏j∈Finset.univ.erase i,(den j).1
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
   obtain⟨d,hd_int⟩:=IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors Aloc) x hint_K0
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
private lemma mkBlowupNorm_B0
  {V0:Subalgebra C K} [IsDiscreteValuationRing V0]
  (K0:IntermediateField C K)(hV0_le_K0:V0.toSubring≤K0.toSubring)
  (hfrac:∀x:K0, ∃p q:V0,q≠0∧x.1=p.1/q.1)
  [FiniteDimensional K0 K][Algebra.IsSeparable K0 K]:
  let B0:Subalgebra C K:=(integralClosure V0 K).restrictScalars C
  IsDedekindDomain B0 ∧
   ∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→V0,x.1= ∑g:S_gen,(c g).1*g.1.1:=by
 let:Algebra V0 K0:=(Subring.inclusion hV0_le_K0).toAlgebra
 have:IsScalarTower V0 K0 K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsFractionRing V0 K0:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero hs
    (Subtype.ext (show s.1=0 from Subtype.ext_iff.mp h0))),
   fun x=> ?_,fun {a b} hab=>⟨1,by
    simp only[OneMemClass.coe_one,one_mul]
    exact Subtype.ext (congr_arg (fun z:K0=>z.1) hab)⟩⟩
  obtain⟨p,q,hq0,hx⟩:=hfrac x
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
private def mkBlowupNorm_C0
    {Aloc V0 R_norm : Subalgebra C K} (hAloc_le : Aloc ≤ V0)
    {r : ℕ} (b : Fin r → R_norm)
    (hb_span : ∀ x : R_norm, ∃ c : Fin r → Aloc, x.1 = ∑ i, (c i).1 * (b i).1) :
    Subalgebra C K where
  carrier := {x : K | ∃ c : Fin r → V0, x = ∑ i, (c i).1 * (b i).1}
  zero_mem' := ⟨0, by simp⟩
  one_mem' :=
    let hc1_ex := hb_span (1 : R_norm)
    ⟨fun i => ⟨(hc1_ex.choose i).1, hAloc_le (hc1_ex.choose i).2⟩, hc1_ex.choose_spec⟩
  add_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    exact ⟨ca + cb, by simp [add_mul, Finset.sum_add_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
    choose m hm using fun i j : Fin r => hb_span (b i * b j)
    refine ⟨fun k => ∑ i : Fin r, ∑ j : Fin r, ca i * cb j * ⟨(m i j k).1, hAloc_le (m i j k).2⟩, ?_⟩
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
    let hc1_ex := hb_span (1 : R_norm)
    ⟨fun i => algebraMap C V0 a * ⟨(hc1_ex.choose i).1, hAloc_le (hc1_ex.choose i).2⟩, by
      simp only [Subalgebra.coe_mul, mul_assoc]
      rw [← Finset.mul_sum]
      change algebraMap C K a = algebraMap C K a * ∑ i, (hc1_ex.choose i).1 * (b i).1
      rw [← hc1_ex.choose_spec, OneMemClass.coe_one, mul_one]⟩
def mkBlowupNormContext
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  {S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
  {S':ProjModel C K}{H':S.Div}(D:ContractedPtData S E S' H'):
  BlowupNormContext S E S' H' D:=by
 let R0:Subalgebra C K:=S'.affineChart 0
 let A0:Subalgebra C K:=Algebra.adjoin C ({D.u,D.v}:Set K)
 have hA0_le_R0:A0≤R0:=Algebra.adjoin_le (by
  rintro x (rfl | hx)
  · exact S'.ratio_mem_affineChart 1 0
  · rw[Set.mem_singleton_iff.mp hx];exact S'.ratio_mem_affineChart 2 0)
 have hresE:=D.residueField_E_eq_Kt
 have hind:AlgebraicIndependent C ![D.u,D.v]:=
  algIndep_uv_of_blowup_dvr S E D.u_ne_zero D.v_ne_zero D.ordVal_u D.ordVal_v hresE.1
 let uA:A0:=⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩
 let vA:A0:=⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩
 let m0:Ideal A0:=Ideal.span ({uA,vA}:Set A0)
 have hsm:=isSmoothLocal2D_locSubalgebra_uv hind
 have hm0_max:m0.IsMaximal:=hsm.choose
 have:m0.IsPrime:=hm0_max.isPrime
 have hAloc_smooth:IsSmoothLocal2D (locSubalgebra A0 m0):=hsm.choose_spec.1
 let Aloc:Subalgebra C K:=locSubalgebra A0 m0
 let bd:BlowupDVRData S E D.u D.v Aloc:=
  mkBlowupDVRData S E D.u_ne_zero D.v_ne_zero D.ordVal_u D.ordVal_v hresE.1 hind hm0_max
 have hR0_int:∀x∈R0,IsIntegral A0 x:=
  integral_chart0_of_empty_triple_inter S S' H' D.hcoords_mem D.h_no_common
 have hFS:=mkBlowupNorm_finSep D
 have hFin_K0:FiniteDimensional bd.K0 K:=by rw[bd.hK0];exact hFS.1
 have hSep_K0:Algebra.IsSeparable bd.K0 K:=by rw[bd.hK0];exact hFS.2
 have hR0_le_E:R0≤E.1:=Algebra.adjoin_le (by
  rintro _ ⟨i,rfl⟩
  have hord:0≤S.ordVal E (S'.coords i/S'.coords 0):=by
   rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero i) (S'.coords_ne_zero 0),D.h0_ordE]
   by_cases hi0:i=0
   · subst hi0;rw[D.h0_ordE];omega
   · have:=D.h_i_ordE i hi0;omega
  exact(ordVal_nonneg_iff S E (div_ne_zero (S'.coords_ne_zero i) (S'.coords_ne_zero 0))).mp hord)
 let qE:Ideal R0:=(maximalIdeal E.1).comap (Subalgebra.inclusion hR0_le_E).toRingHom
 have hqE_max:qE.IsMaximal:=by
  have hratio_qE:∀i:Fin (S'.numCoords+1),i≠0 →
    (⟨S'.coords i/S'.coords 0,S'.ratio_mem_affineChart i 0⟩:R0)∈qE:=fun i hi0=>by
   have hpos:0<S.ordVal E (S'.coords i/S'.coords 0):=by
    rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero i) (S'.coords_ne_zero 0),D.h0_ordE]
    have:=D.h_i_ordE i hi0;omega
   exact((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero i) (S'.coords_ne_zero 0))).mp hpos).2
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
     have h1:(⟨S'.coords 0/S'.coords 0,S'.ratio_mem_affineChart 0 0⟩:R0)-algebraMap C R0 1=0:=
      Subtype.ext (by simp[div_self (S'.coords_ne_zero 0)])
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
 have:qE.IsPrime:=hqE_max.isPrime
 let O_QE:Subalgebra C K:=locSubalgebra R0 qE
 have hm0_le_qE:m0≤qE.comap (Subalgebra.inclusion hA0_le_R0).toRingHom:=by
  rw[Ideal.span_le];rintro y (rfl | rfl)
  · exact((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
  · exact((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
 have hm0_eq_qE:m0=qE.comap (Subalgebra.inclusion hA0_le_R0).toRingHom:=
  hm0_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hm0_le_qE
 have hAloc_le_OQE:Aloc≤O_QE:=by
  rintro x ⟨a,s,hs,rfl⟩
  exact⟨⟨a.1,hA0_le_R0 a.2⟩,⟨s.1,hA0_le_R0 s.2⟩,fun hs_qE=>hs (hm0_eq_qE.symm ▸ hs_qE),rfl⟩
 have hOQE_le_E:O_QE≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,hR0_le_E s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,hR0_le_E s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (hR0_le_E a.2) (w⁻¹:E.1ˣ).1.2
 let R_norm:Subalgebra C K:=(integralClosure Aloc K).restrictScalars C
 have hAloc_le_K0:Aloc.toSubring≤bd.K0.toSubring:=fun x hx=>bd.hV0_le_K0 (bd.hAloc_le hx)
 have hbas:=mkBlowupNorm_basis (u:=D.u) (v:=D.v) rfl rfl hAloc_smooth bd.K0 bd.hK0 hAloc_le_K0
 have hRnorm_noeth:IsNoetherianRing R_norm:=hbas.1
 have hRnorm_ic:IsIntegrallyClosed R_norm:=hbas.2.1
 let r:ℕ:=hbas.2.2.choose
 let b:Fin r→R_norm:=hbas.2.2.choose_spec.choose
 have hb_span:∀x:R_norm, ∃c:Fin r→ Aloc,x.1= ∑i,(c i).1*(b i).1:=
  hbas.2.2.choose_spec.choose_spec.1
 have hb_linIndep:∀c:Fin r→ bd.K0,(∑i,(c i).1*(b i).1=0)→ ∀i,c i=0:=
  hbas.2.2.choose_spec.choose_spec.2.1
 have hb_spanK:∀x:K, ∃c:Fin r→ bd.K0,x= ∑i,(c i).1*(b i).1:=
  hbas.2.2.choose_spec.choose_spec.2.2
 have hRnorm_iff:∀x:K,x∈R_norm↔IsIntegral Aloc x:=fun _=>Iff.rfl
 have hAloc_le_Rnorm:Aloc≤R_norm:=fun x hx=>isIntegral_algebraMap (x:=(⟨x,hx⟩:Aloc))
 have hR0_le_Rnorm:R0≤R_norm:=fun x hx=>by
  obtain⟨p,hp_mon,hp_ev⟩:=hR0_int x hx
  refine⟨p.map (Subalgebra.inclusion (le_locSubalgebra A0 m0)).toRingHom,hp_mon.map _, ?_⟩
  rw[Polynomial.eval₂_map];exact hp_ev
 have hRnorm_le_E:R_norm≤E.1:=fun x hx=>by
  have hE_ic:IsIntegrallyClosed E.1:=inferInstance
  obtain⟨p,hp_mon,hp_ev⟩:=hx
  have hintE:IsIntegral E.1 x:=
   ⟨p.map (Subalgebra.inclusion (le_trans bd.hAloc_le bd.hV0_le_E)).toRingHom,hp_mon.map _,by
    rw[Polynomial.eval₂_map];exact hp_ev⟩
  exact(IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy=>hy ▸ y.2
 let M1:Ideal R_norm:=(maximalIdeal E.1).comap (Subalgebra.inclusion hRnorm_le_E).toRingHom
 have hM1_prime:M1.IsPrime:=Ideal.IsPrime.comap _
 have hM1_max:M1.IsMaximal:=by
  have hf_int:(Subalgebra.inclusion hAloc_le_Rnorm).toRingHom.IsIntegral:=fun x=>by
   obtain⟨p,hp_mon,hp_ev⟩:=x.2
   refine⟨p,hp_mon,Subtype.ext ?_⟩
   change (Subalgebra.val R_norm).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion hAloc_le_Rnorm).toRingHom x p)=0
   rw[Polynomial.hom_eval₂];exact hp_ev
  have hM1_over_mAloc:M1.comap (Subalgebra.inclusion hAloc_le_Rnorm).toRingHom=maximalIdeal Aloc:=by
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
   have ha_mE:(⟨a.1,hR0_le_E (hA0_le_R0 a.2)⟩:E.1)∈maximalIdeal E.1:=hm0_le_qE ha_m0
   have hs_unitE:IsUnit (⟨s.1,hR0_le_E (hA0_le_R0 s.2)⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs (hm0_eq_qE.symm ▸ hm)
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,hR0_le_E (hA0_le_R0 s.2)⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unitE)
   obtain⟨w,hw⟩:=hs_unitE
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   change (⟨x.1,hRnorm_le_E (hAloc_le_Rnorm x.2)⟩:E.1)∈maximalIdeal E.1
   have hprod:(⟨x.1,hRnorm_le_E (hAloc_le_Rnorm x.2)⟩:E.1) =
     ⟨a.1,hR0_le_E (hA0_le_R0 a.2)⟩*(w⁻¹:E.1ˣ).1:=Subtype.ext (by
    change x.1=a.1*(w⁻¹:E.1ˣ).1.1;rw[hxs,hwinv,div_eq_mul_inv])
   rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ ha_mE
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hf_int M1
   (hM1_over_mAloc ▸ maximalIdeal.isMaximal Aloc)
 let R1:Subalgebra C K:=locSubalgebra R_norm M1
 have hOQE_le_R1:O_QE≤R1:=by
  rintro x ⟨a,s,hs,rfl⟩
  exact⟨⟨a.1,hR0_le_Rnorm a.2⟩,⟨s.1,hR0_le_Rnorm s.2⟩,fun hm=>hs hm,rfl⟩
 have hR1_le_E:R1≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,hRnorm_le_E s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,hRnorm_le_E s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (hRnorm_le_E a.2) (w⁻¹:E.1ˣ).1.2
 have hc1_ex:=hb_span (1:R_norm)
 let c1:Fin r→ Aloc:=hc1_ex.choose
 have hc1:(1:K)= ∑i,(c1 i).1*(b i).1:=hc1_ex.choose_spec
 let C0:Subalgebra C K:=mkBlowupNorm_C0 bd.hAloc_le b hb_span
 have hV0_le_C0:bd.V0≤C0:=fun x hx=>
  ⟨fun i=>⟨x,hx⟩*⟨(c1 i).1,bd.hAloc_le (c1 i).2⟩,by
   simp only[Subalgebra.coe_mul,mul_assoc, ←Finset.mul_sum]
   rw[←hc1];simp⟩
 have hRnorm_le_C0:R_norm≤C0:=fun x hx=>by
  obtain⟨c,hc⟩:=hb_span ⟨x,hx⟩
  exact⟨fun i=>⟨(c i).1,bd.hAloc_le (c i).2⟩,hc⟩
 have hC0_le_E:C0≤E.1:=by
  rintro x ⟨c,rfl⟩
  exact E.1.sum_mem fun i _=>E.1.mul_mem (bd.hV0_le_E (c i).2) (hRnorm_le_E (b i).2)
 have:IsDiscreteValuationRing bd.V0:=bd.hDVR
 let B0:Subalgebra C K:=(integralClosure bd.V0 K).restrictScalars C
 have hB0_pair:=mkBlowupNorm_B0 bd.K0 bd.hV0_le_K0 bd.hfrac
 have hB0_ded_V:IsDedekindDomain B0:=hB0_pair.1
 have hB0_fin_gen:∃(S_gen:Finset B0), ∀x:B0, ∃c:S_gen→ bd.V0,x.1= ∑g:S_gen,(c g).1*g.1.1:=
  hB0_pair.2
 have hV0_le_B0:bd.V0≤B0:=fun x hx=>isIntegral_algebraMap (x:=(⟨x,hx⟩:bd.V0))
 have hC0_le_B0:C0≤B0:=by
  rintro x ⟨c,rfl⟩
  refine B0.sum_mem fun i _=>B0.mul_mem (hV0_le_B0 (c i).2) ?_
  obtain⟨p,hp_mon,hp_ev⟩:=(b i).2
  exact⟨p.map (Subalgebra.inclusion bd.hAloc_le).toRingHom,hp_mon.map _,by
   rw[Polynomial.eval₂_map];exact hp_ev⟩
 have hB0_le_E:B0≤E.1:=fun x hx=>by
  have hE_ic:IsIntegrallyClosed E.1:=inferInstance
  obtain⟨p,hp_mon,hp_ev⟩:=hx
  have hintE:IsIntegral E.1 x:=
   ⟨p.map (Subalgebra.inclusion bd.hV0_le_E).toRingHom,hp_mon.map _,by
    rw[Polynomial.eval₂_map];exact hp_ev⟩
  exact(IsIntegrallyClosed.isIntegral_iff.mp hintE).elim fun y hy=>hy ▸ y.2
 let wE:Ideal B0:=(maximalIdeal E.1).comap (Subalgebra.inclusion hB0_le_E).toRingHom
 have hwE_prime:wE.IsPrime:=Ideal.IsPrime.comap _
 have hwE_ne_bot:wE≠ ⊥ := fun hbot=>by
  have hu_wE:(⟨D.u,hV0_le_B0 bd.hu_mem⟩:B0)∈wE:=
   ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
  rw[hbot,Ideal.mem_bot] at hu_wE
  exact D.u_ne_zero (congr_arg Subtype.val hu_wE)
 have:IsDedekindDomain B0:=hB0_ded_V
 have hwE_max:wE.IsMaximal:=hwE_prime.isMaximal hwE_ne_bot
 let N1:Ideal C0:=(maximalIdeal E.1).comap (Subalgebra.inclusion hC0_le_E).toRingHom
 have hN1_max:N1.IsMaximal:=by
  have hf_int:(Subalgebra.inclusion hC0_le_B0).toRingHom.IsIntegral:=fun x=>by
   obtain⟨p,hp_mon,hp_ev⟩:=x.2
   refine⟨p.map (Subalgebra.inclusion hV0_le_C0).toRingHom,hp_mon.map _,Subtype.ext ?_⟩
   change (Subalgebra.val B0).toRingHom (Polynomial.eval₂ (Subalgebra.inclusion hC0_le_B0).toRingHom x
    (p.map (Subalgebra.inclusion hV0_le_C0).toRingHom))=0
   rw[Polynomial.hom_eval₂,Polynomial.eval₂_map];exact hp_ev
  have hN1_eq_comap:N1=wE.comap (Subalgebra.inclusion hC0_le_B0).toRingHom:=by ext x;rfl
  rw[hN1_eq_comap]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int wE
 have:N1.IsPrime:=hN1_max.isPrime
 let C01:Subalgebra C K:=locSubalgebra C0 N1
 have hC01_le_E:C01≤E.1:=by
  rintro x ⟨a,s,hs,rfl⟩
  have hs_unit:IsUnit (⟨s.1,hC0_le_E s.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hs
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,hC0_le_E s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact E.1.mul_mem (hC0_le_E a.2) (w⁻¹:E.1ˣ).1.2
 exact
  { R0:=R0,hR0:=rfl,A0:=A0,hA0:=rfl,hA0_le_R0:=hA0_le_R0,hind:=hind,
    m0:=m0,hm0_eq:=rfl,hm0_max:=hm0_max,Aloc:=Aloc,hAloc:=rfl,
    hAloc_smooth:=hAloc_smooth,bd:=bd,hFin_K0:=hFin_K0,hSep_K0:=hSep_K0,
    hR0_le_E:=hR0_le_E,qE:=qE,hqE_eq:=rfl,hqE_max:=hqE_max,
    O_QE:=O_QE,hOQE:=rfl,hAloc_le_OQE:=hAloc_le_OQE,hOQE_le_E:=hOQE_le_E,
    R_norm:=R_norm,hRnorm_iff:=hRnorm_iff,hAloc_le_Rnorm:=hAloc_le_Rnorm,
    hR0_le_Rnorm:=hR0_le_Rnorm,hRnorm_le_E:=hRnorm_le_E,
    hRnorm_noeth:=hRnorm_noeth,hRnorm_ic:=hRnorm_ic,
    r:=r,b:=b,hb_span:=hb_span,hb_linIndep:=hb_linIndep,hb_spanK:=hb_spanK,
    M1:=M1,hM1_eq:=rfl,hM1_max:=hM1_max,R1:=R1,hR1:=rfl,
    hOQE_le_R1:=hOQE_le_R1,hR1_le_E:=hR1_le_E,
    C0:=C0,hC0_iff:=fun _=>Iff.rfl,hV0_le_C0:=hV0_le_C0,
    hRnorm_le_C0:=hRnorm_le_C0,hC0_le_E:=hC0_le_E,
    B0:=B0,hB0_iff:=fun _=>Iff.rfl,hV0_le_B0:=hV0_le_B0,
    hC0_le_B0:=hC0_le_B0,hB0_le_E:=hB0_le_E,
    hB0_ded:=hB0_ded_V,hB0_fin_gen:=hB0_fin_gen,
    wE:=wE,hwE_eq:=rfl,hwE_ne_bot:=hwE_ne_bot,hwE_max:=hwE_max,
    N1:=N1,hN1_eq:=rfl,hN1_max:=hN1_max,
    C01:=C01,hC01:=rfl,hC01_le_E:=hC01_le_E }
namespace BlowupNormContext
variable{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
variable{S':ProjModel C K}{H':S.Div}{D:ContractedPtData S E S' H'}
lemma na8E(ctx:BlowupNormContext S E S' H' D):ctx.R0≤ctx.B0:=
 le_trans ctx.hR0_le_Rnorm (le_trans ctx.hRnorm_le_C0 ctx.hC0_le_B0)
lemma u_mem_A0(ctx:BlowupNormContext S E S' H' D):D.u∈ctx.A0:=
 ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v})
lemma v_mem_A0(ctx:BlowupNormContext S E S' H' D):D.v∈ctx.A0:=
 ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))
lemma u_mem_Aloc(ctx:BlowupNormContext S E S' H' D):D.u∈ctx.Aloc:=by
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 rw[ctx.hAloc];exact le_locSubalgebra ctx.A0 ctx.m0 ctx.u_mem_A0
lemma v_mem_Aloc(ctx:BlowupNormContext S E S' H' D):D.v∈ctx.Aloc:=by
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 rw[ctx.hAloc];exact le_locSubalgebra ctx.A0 ctx.m0 ctx.v_mem_A0
lemma u_mem_Rnorm(ctx:BlowupNormContext S E S' H' D):D.u∈ctx.R_norm:=
 ctx.hAloc_le_Rnorm ctx.u_mem_Aloc
lemma v_mem_Rnorm(ctx:BlowupNormContext S E S' H' D):D.v∈ctx.R_norm:=
 ctx.hAloc_le_Rnorm ctx.v_mem_Aloc
lemma u_mem_R1(ctx:BlowupNormContext S E S' H' D):D.u∈ctx.R1:=
 ctx.hOQE_le_R1 (ctx.hAloc_le_OQE ctx.u_mem_Aloc)
lemma v_mem_R1(ctx:BlowupNormContext S E S' H' D):D.v∈ctx.R1:=
 ctx.hOQE_le_R1 (ctx.hAloc_le_OQE ctx.v_mem_Aloc)
lemma hR1_isLocalRing(ctx:BlowupNormContext S E S' H' D):IsLocalRing ctx.R1:=by
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 rw[ctx.hR1];exact locSubalgebra_isLocalRing ctx.R_norm ctx.M1
lemma hB0_isFrac(ctx:BlowupNormContext S E S' H' D):IsFractionRing ctx.B0 K:=by
 refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
  fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
 have hfrac_R0:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.affineChart_isFractionRing 0
 obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.R0) x
 refine⟨⟨⟨a.1,ctx.na8E a.2⟩,
  ⟨⟨s.1.1,ctx.na8E s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
   (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
theorem unique_B0_ext_eq_E(ctx:BlowupNormContext S E S' H' D)
  (w:Ideal ctx.B0) [hw_prime:w.IsPrime](hw_ne_bot:w≠ ⊥)
  (hqE_le:ctx.qE≤w.comap (Subalgebra.inclusion ctx.na8E).toRingHom):
  w=ctx.wE:=by
 have:IsDedekindDomain ctx.B0:=ctx.hB0_ded
 let W:Subalgebra C K:=locSubalgebra ctx.B0 w
 have hB0_le_W:ctx.B0≤W:=le_locSubalgebra ctx.B0 w
 let:Algebra ctx.B0 W:=(Subalgebra.inclusion hB0_le_W).toRingHom.toAlgebra
 have:IsLocalization.AtPrime W w:=locSubalgebra_isLocalization ctx.B0 w
 have:IsLocalRing W:=locSubalgebra_isLocalRing ctx.B0 w
 have:IsDiscreteValuationRing W:=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 hw_ne_bot W
 have:IsFractionRing ctx.B0 K:=ctx.hB0_isFrac
 have:IsFractionRing W K:=by
  refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
   fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
  obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.B0) x
  refine⟨⟨⟨a.1,hB0_le_W a.2⟩,
   ⟨⟨s.1.1,hB0_le_W s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
    (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
 have hV0_le_W:ctx.bd.V0≤W:=le_trans ctx.hV0_le_B0 hB0_le_W
 have hKt_le_W:ctx.bd.Kt.toSubalgebra≤W:=le_trans ctx.bd.hKt_le_V0 hV0_le_W
 have hR0_le_W:ctx.R0≤W:=le_trans ctx.na8E hB0_le_W
 have hratio_mW:∀α:Fin (S'.numCoords+1),α≠0 →
   (⟨S'.coords α/S'.coords 0,hR0_le_W (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩:W)∈maximalIdeal W:=by
  intro α hα0
  have hpos:0<S.ordVal E (S'.coords α/S'.coords 0):=by
   rw[SurfaceCanonical7000.ordVal_div S E (S'.coords_ne_zero α) (S'.coords_ne_zero 0),D.h0_ordE]
   have:=D.h_i_ordE α hα0;omega
  have hmem_qE:(⟨S'.coords α/S'.coords 0,ctx.hR0 ▸ S'.ratio_mem_affineChart α 0⟩:ctx.R0)∈ctx.qE:=
   ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero α) (S'.coords_ne_zero 0))).mp hpos).2
  have hmem_w:(⟨S'.coords α/S'.coords 0,ctx.na8E (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩:ctx.B0)∈w:=
   hqE_le hmem_qE
  have hmap:=IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ:=W) w
  rw[←hmap]
  exact Ideal.mem_map_of_mem (algebraMap ctx.B0 W) hmem_w
 have hno_off_E:∀P:S.toProjModel.ClosedPt, ¬ P.onDiv E→ ¬ (P.1≤W):=by
  intro P hnotE hPW
  obtain⟨α,hα0,huα⟩:=D.h_bpf_off_E P hnotE
  obtain⟨uα,huα_eq⟩:=huα
  have hsα_ne0:S'.coords α/localDivEq S P H'≠0:=
   div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
  have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/localDivEq S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val uα.mul_inv
   have h2:uα.1.1=S'.coords α/localDivEq S P H':=congr_arg Subtype.val huα_eq
   apply mul_left_cancel₀ hsα_ne0;rw[mul_inv_cancel₀ hsα_ne0, ←h2];exact h1
  have hinv_memP:S'.coords 0/S'.coords α∈P.1:=by
   have heq:S'.coords 0/S'.coords α=(S'.coords 0/localDivEq S P H')*(uα⁻¹:P.1ˣ).1.1:=by
    rw[huα_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero α]
   rw[heq]
   exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem 0)) (uα⁻¹:P.1ˣ).1.2
  have h1_mW:(1:W)∈maximalIdeal W:=by
   have hprod:(1:W) =
     ⟨S'.coords α/S'.coords 0,hR0_le_W (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩ *
     ⟨S'.coords 0/S'.coords α,hPW hinv_memP⟩:=Subtype.ext (by
    change (1:K)=(S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)
    field_simp [S'.coords_ne_zero α,S'.coords_ne_zero 0])
   rw[hprod]
   exact(maximalIdeal W).mul_mem_right _ (hratio_mW α hα0)
  exact(maximalIdeal.isMaximal W).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one)
 have hW_eq_E:W=E.1:=by
  rcases S.toProjModel.exists_unique_center_of_dvr W with ⟨P,hdomP⟩ | ⟨D',hdomD⟩
  · by_cases hPE:P.onDiv E
    · by_cases hPu:P=D.P_u
      · subst hPu
        obtain⟨htInv_mem,hlen1⟩:=D.tInv_mem_Pu_and_len_one
        have htInv_mPu:(⟨D.t⁻¹,htInv_mem⟩:D.P_u.1)∈maximalIdeal D.P_u.1:=by
         rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
         intro hu
         rw[LocalSurface2D7000.localInterLength_unit_left D.P_u.1 hu] at hlen1
         omega
        have htInv_mW:(⟨D.t⁻¹,hdomP.1 htInv_mem⟩:W)∈maximalIdeal W:=
         hdomP.2 ⟨D.t⁻¹,htInv_mem⟩ htInv_mPu
        have ht_W:D.t∈W:=hKt_le_W (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl)
        have h1_mW:(1:W)∈maximalIdeal W:=by
         have hprod:(1:W)=⟨D.t⁻¹,hdomP.1 htInv_mem⟩*⟨D.t,ht_W⟩:=
          Subtype.ext (inv_mul_cancel₀ (div_ne_zero D.v_ne_zero D.u_ne_zero)).symm
         rw[hprod];exact(maximalIdeal W).mul_mem_right _ htInv_mW
        exact absurd (Ideal.eq_top_of_isUnit_mem _ h1_mW isUnit_one) (maximalIdeal.isMaximal W).ne_top
      · have htP:D.t∈P.1:=D.t_mem_closedPt hPE hPu
        let c:C:=P.ev ⟨D.t,htP⟩
        have hsub_mP:(⟨D.t,htP⟩:P.1)-algebraMap C P.1 c∈maximalIdeal P.1:=
         P.sub_ev_mem_maximalIdeal ⟨D.t,htP⟩
        have hsub_mW:(⟨D.t-algebraMap C K c,hdomP.1 ((⟨D.t,htP⟩:P.1)-algebraMap C P.1 c).2⟩:W) ∈
          maximalIdeal W:=
         hdomP.2 _ hsub_mP
        have hsub_ne0:D.t-algebraMap C K c≠0:=fun h0=>D.residueField_E_eq_Kt.1 ⟨c,by
         have h1:(⟨D.t,D.t_mem_E⟩:E.1)=algebraMap C E.1 c:=Subtype.ext (sub_eq_zero.mp h0)
         change algebraMap C _ c=IsLocalRing.residue E.1 ⟨D.t,D.t_mem_E⟩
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
  · have hW_eq_D':W=D'.1:=(eq_of_dvr_le_dvr_local hdomD).symm
    by_cases hDE:D'=E
    · exact hW_eq_D'.trans (congr_arg Subtype.val hDE)
    · obtain⟨P,hPD',hnotE⟩:=exists_closedPt_onDiv_not_onDiv S hDE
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
 rw[h1,ctx.hwE_eq]
 change (⟨x.1,hB0_le_W x.2⟩:W)∈maximalIdeal W↔(⟨x.1,ctx.hB0_le_E x.2⟩:E.1)∈maximalIdeal E.1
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
theorem ne7f(ctx:BlowupNormContext S E S' H' D):ctx.C01=E.1:=by
 have:IsDedekindDomain ctx.B0:=ctx.hB0_ded
 have:ctx.wE.IsPrime:=ctx.hwE_max.isPrime
 have:ctx.N1.IsPrime:=ctx.hN1_max.isPrime
 have:IsFractionRing ctx.B0 K:=ctx.hB0_isFrac
 have hE_eq_locB0:E.1=locSubalgebra ctx.B0 ctx.wE:=by
  let W0:Subalgebra C K:=locSubalgebra ctx.B0 ctx.wE
  have hB0_le_W0:ctx.B0≤W0:=le_locSubalgebra ctx.B0 ctx.wE
  let:Algebra ctx.B0 W0:=(Subalgebra.inclusion hB0_le_W0).toRingHom.toAlgebra
  have:IsLocalization.AtPrime W0 ctx.wE:=locSubalgebra_isLocalization ctx.B0 ctx.wE
  have:IsLocalRing W0:=locSubalgebra_isLocalRing ctx.B0 ctx.wE
  have:IsDiscreteValuationRing W0:=
   IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ctx.B0 ctx.hwE_ne_bot W0
  have:IsFractionRing W0 K:=by
   refine⟨fun ⟨s,hs⟩=>isUnit_iff_ne_zero.mpr (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hs)),
    fun x=> ?_,fun {a b} hab=>⟨1,by simpa using Subtype.ext hab⟩⟩
   obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors ctx.B0) x
   refine⟨⟨⟨a.1,hB0_le_W0 a.2⟩,
    ⟨⟨s.1.1,hB0_le_W0 s.1.2⟩,mem_nonZeroDivisors_of_ne_zero
     (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext (show s.1.1=0 from Subtype.ext_iff.mp h0)))⟩⟩,has⟩
  have hW0_le_E:W0≤E.1:=by
   rintro x ⟨a,s,hs,rfl⟩
   have hs_notmE:(⟨s.1,ctx.hB0_le_E s.2⟩:E.1)∉maximalIdeal E.1:=by
    intro hm;exact hs (by rw[ctx.hwE_eq];exact hm)
   have hs_unit:IsUnit (⟨s.1,ctx.hB0_le_E s.2⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp hs_notmE
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,ctx.hB0_le_E s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_unit)
   obtain⟨w,hw⟩:=hs_unit
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   rw[div_eq_mul_inv, ←hwinv]
   exact E.1.mul_mem (ctx.hB0_le_E a.2) (w⁻¹:E.1ˣ).1.2
  have hdom:ProjModel.IsDominatedBy W0 E.1:=⟨hW0_le_E,fun x hm0=>by
   obtain⟨a,s,hs,hxs⟩:=x.2
   have ha_wE:a∈ctx.wE:=by
    by_contra ha_not
    exact(IsLocalRing.mem_maximalIdeal x).mp hm0 (isUnit_iff_exists_inv.mpr
     ⟨⟨s.1/a.1,⟨s,a,ha_not,rfl⟩⟩,Subtype.ext (by
      have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.wE.zero_mem)
      have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact ctx.wE.zero_mem)
      change x.1*(s.1/a.1)=1;rw[hxs];field_simp [ha0,hs0])⟩)
   have ha_mE:(⟨a.1,ctx.hB0_le_E a.2⟩:E.1)∈maximalIdeal E.1:=by
    rw[ctx.hwE_eq] at ha_wE;exact ha_wE
   have hs_uE:IsUnit (⟨s.1,ctx.hB0_le_E s.2⟩:E.1):=
    IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs (by rw[ctx.hwE_eq];exact hm)
   have hs0:s.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨s.1,ctx.hB0_le_E s.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hs_uE)
   obtain⟨w,hw⟩:=hs_uE
   have hwinv:(w⁻¹:E.1ˣ).1.1=s.1⁻¹:=by
    have h1:=congr_arg Subtype.val w.mul_inv
    have h2:w.1.1=s.1:=congr_arg Subtype.val hw
    apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
   have hprod:(⟨x.1,hW0_le_E x.2⟩:E.1)=⟨a.1,ctx.hB0_le_E a.2⟩*(w⁻¹:E.1ˣ).1:=
    Subtype.ext (by change x.1=a.1*(w⁻¹:E.1ˣ).1.1;rw[hxs,hwinv,div_eq_mul_inv])
   rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ ha_mE⟩
  exact(eq_of_dvr_le_dvr_local hdom).symm
 let B01:Subalgebra C K:=
  { carrier:={x:K | ∃(a:ctx.B0)(s:ctx.C0),s∉ctx.N1∧x=a.1/s.1}
    zero_mem':=⟨0,1,fun h1=>ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    one_mem':=⟨1,1,fun h1=>ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    add_mem':=by
     rintro _ _ ⟨a1,s1,hs1,rfl⟩ ⟨a2,s2,hs2,rfl⟩
     have hs10:s1.1≠0:=fun h0=>hs1 (by rw[show s1=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
     have hs20:s2.1≠0:=fun h0=>hs2 (by rw[show s2=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
     refine⟨a1*⟨s2.1,ctx.hC0_le_B0 s2.2⟩+a2*⟨s1.1,ctx.hC0_le_B0 s1.2⟩,
      s1*s2,ctx.hN1_max.isPrime.mul_notMem hs1 hs2, ?_⟩
     simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [hs10,hs20]
    mul_mem':=by
     rintro _ _ ⟨a1,s1,hs1,rfl⟩ ⟨a2,s2,hs2,rfl⟩
     exact⟨a1*a2,s1*s2,ctx.hN1_max.isPrime.mul_notMem hs1 hs2,by simp only[Subalgebra.coe_mul];ring⟩
    algebraMap_mem':=fun c=>⟨algebraMap C ctx.B0 c,1,
     fun h1=>ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩ }
 have hB0_le_B01:ctx.B0≤B01:=fun a ha=>
  ⟨⟨a,ha⟩,1,fun h1=>ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
 have hB01_eq_E:∀z:E.1,z.1∈B01:=by
  intro z
  have hz:z.1∈locSubalgebra ctx.B0 ctx.wE:=hE_eq_locB0 ▸ z.2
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
   have hf_int:(Subalgebra.inclusion ctx.hC0_le_B0).toRingHom.IsIntegral:=fun x=>by
    obtain⟨p,hp_mon,hp_ev⟩:=(ctx.hB0_iff x.1).mp x.2
    refine⟨p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom,hp_mon.map _,Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
     (Polynomial.eval₂ (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom x
      (p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom))=0
    rw[Polynomial.hom_eval₂,Polynomial.eval₂_map];exact hp_ev
   let pC0:Ideal ctx.C0:=w.comap (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom
   have hpC0_max:pC0.IsMaximal:=Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hf_int w
   have hpC0_le_N1:pC0≤ctx.N1:=by
    intro s hs_pC0
    by_contra hs_notN1
    have hs_unit_B01:IsUnit (⟨s.1,hB0_le_B01 (ctx.hC0_le_B0 s.2)⟩:B01):=
     isUnit_iff_exists_inv.mpr ⟨⟨s.1⁻¹,⟨1,s,hs_notN1,by simp[one_div]⟩⟩,Subtype.ext (by
      have hs0:s.1≠0:=fun h0=>hs_notN1 (by rw[show s=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
      exact mul_inv_cancel₀ hs0)⟩
    exact hW_max.ne_top (Ideal.eq_top_of_isUnit_mem W_max hs_pC0 hs_unit_B01)
   have hpC0_eq_N1:pC0=ctx.N1:=hpC0_max.eq_of_le ctx.hN1_max.ne_top hpC0_le_N1
   have hqE_le_w:ctx.qE≤w.comap (Subalgebra.inclusion ctx.na8E).toRingHom:=by
    intro y hy
    have hy_mE:(⟨y.1,ctx.hR0_le_E y.2⟩:E.1)∈maximalIdeal E.1:=by
     rw[ctx.hqE_eq] at hy;exact hy
    have hy_N1:(⟨y.1,ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm y.2)⟩:ctx.C0)∈ctx.N1:=by
     rw[ctx.hN1_eq];exact hy_mE
    have hy_pC0:(⟨y.1,ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm y.2)⟩:ctx.C0)∈pC0:=
     hpC0_eq_N1.symm ▸ hy_N1
    exact hy_pC0
   have hw_eq:=ctx.unique_B0_ext_eq_E w hw_ne_bot hqE_le_w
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
  obtain⟨S_gen,hS_gen⟩:=ctx.hB0_fin_gen
  have hclear_K0:∀y:ctx.bd.K0, ∃m:ℕ,D.u^m*y.1∈ctx.bd.V0:=by
   intro y
   by_cases hy0:y.1=0
   · exact⟨0,by rw[hy0,mul_zero];exact ctx.bd.V0.zero_mem⟩
   · have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.hDVR
     obtain⟨p,q,hq0,hy⟩:=ctx.bd.hfrac y
     have hu_V0_ne0:(⟨D.u,ctx.bd.hu_mem⟩:ctx.bd.V0)≠0:=
      fun h0=>D.u_ne_zero (congr_arg Subtype.val h0)
     have hu_irr:Irreducible (⟨D.u,ctx.bd.hu_mem⟩:ctx.bd.V0):=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr ctx.bd.hmax_eq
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
      rw[hy,hq_val,hinv];field_simp [pow_ne_zero m D.u_ne_zero,huq0]
     rw[hmul]
     exact ctx.bd.V0.mul_mem p.2 (uq⁻¹:ctx.bd.V0ˣ).1.2
  have hclear_gen:∀g:S_gen, ∃m:ℕ,D.u^m*g.1.1∈ctx.C0:=by
   intro g
   obtain⟨c,hc⟩:=ctx.hb_spanK g.1.1
   choose mi hmi using fun i=>hclear_K0 (c i)
   let m:=Finset.univ.sup mi
   refine⟨m,(ctx.hC0_iff _).mpr ⟨fun i=>
    ⟨D.u^(m-mi i),ctx.bd.V0.pow_mem ctx.bd.hu_mem _⟩*⟨D.u^mi i*(c i).1,hmi i⟩, ?_⟩⟩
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
   exact ctx.C0.mul_mem (ctx.hV0_le_C0 (c g).2)
    (ctx.C0.mul_mem (ctx.C0.pow_mem (ctx.hV0_le_C0 ctx.bd.hu_mem) _) (hmg g))
  refine⟨k,fun x=> ?_⟩
  obtain⟨a,s,hs,hxs⟩:=hB01_eq_E x
  rw[ctx.hC01]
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
   obtain⟨c,hcE,hsub⟩:=D.residueField_E_eq_Kt.2 x
   obtain⟨y,hy⟩:=Ideal.mem_span_singleton.mp hsub
   have hx_eq:x.1=c.1+D.u*y.1:=by
    have hval:=congr_arg Subtype.val hy
    change x.1-c.1=D.u*y.1 at hval
    linear_combination hval
   have hmul:D.u^j*x.1=D.u^j*c.1+D.u^(j+1)*y.1:=by
    rw[hx_eq,mul_add,pow_succ];ring
   rw[hmul]
   have hu_C01:D.u∈ctx.C01:=ctx.hC01 ▸ le_locSubalgebra ctx.C0 ctx.N1 (ctx.hV0_le_C0 ctx.bd.hu_mem)
   have hc_C01:c.1∈ctx.C01:=
    ctx.hC01 ▸ le_locSubalgebra ctx.C0 ctx.N1 (ctx.hV0_le_C0 (ctx.bd.hKt_le_V0 (ctx.bd.hKt.symm ▸ c.2)))
   exact ctx.C01.add_mem (ctx.C01.mul_mem (ctx.C01.pow_mem hu_C01 j) hc_C01) (hsucc y)
 exact le_antisymm ctx.hC01_le_E (fun x hx=>hdesc k hk ⟨x,hx⟩)
theorem res_mod_max_eq_C(ctx:BlowupNormContext S E S' H' D)
  (M:Ideal ctx.R_norm) [hM_max:M.IsMaximal]
  (huM:(⟨D.u,ctx.u_mem_Rnorm⟩:ctx.R_norm)∈M)
  (hvM:(⟨D.v,ctx.v_mem_Rnorm⟩:ctx.R_norm)∈M):
  ∀z:ctx.R_norm, ∃c:C,z-algebraMap C ctx.R_norm c∈M:=by
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 have hlocA:IsLocalRing ctx.Aloc:=by rw[ctx.hAloc];exact locSubalgebra_isLocalRing ctx.A0 ctx.m0
 have:Field (ctx.R_norm ⧸ M):=Ideal.Quotient.field M
 have hAloc_ev:∀r:ctx.Aloc, ∃c:C,r-algebraMap C ctx.Aloc c∈maximalIdeal ctx.Aloc:=by
  obtain⟨hm0',_,_,hev',_⟩:=isSmoothLocal2D_locSubalgebra_uv ctx.hind
  have:(Ideal.span ({(⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩:Algebra.adjoin C ({D.u,D.v}:Set K)),
   ⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set (Algebra.adjoin C ({D.u,D.v}:Set K)))).IsPrime:=hm0'.isPrime
  let Aloc':=locSubalgebra (Algebra.adjoin C ({D.u,D.v}:Set K))
   (Ideal.span ({⟨D.u,Algebra.subset_adjoin (Set.mem_insert D.u {D.v})⟩,
    ⟨D.v,Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v))⟩}:Set (Algebra.adjoin C ({D.u,D.v}:Set K))))
  have hEq_Aloc:ctx.Aloc=Aloc':=by
   rw[ctx.hAloc]
   ext x
   constructor
   · rintro ⟨a,s,hs,rfl⟩
     refine⟨⟨a.1,ctx.hA0 ▸ a.2⟩,⟨s.1,ctx.hA0 ▸ s.2⟩,fun hm=>hs ?_,rfl⟩
     rw[Ideal.mem_span_pair] at hm
     rw[ctx.hm0_eq,Ideal.mem_span_pair]
     obtain⟨p,q,hpq⟩:=hm
     have hval:p.1*D.u+q.1*D.v=s.1:=congr_arg Subtype.val hpq
     exact⟨⟨p.1,ctx.hA0.symm ▸ p.2⟩,⟨q.1,ctx.hA0.symm ▸ q.2⟩,Subtype.ext hval⟩
   · rintro ⟨a,s,hs,rfl⟩
     refine⟨⟨a.1,ctx.hA0.symm ▸ a.2⟩,⟨s.1,ctx.hA0.symm ▸ s.2⟩,fun hm=>hs ?_,rfl⟩
     rw[ctx.hm0_eq,Ideal.mem_span_pair] at hm
     rw[Ideal.mem_span_pair]
     obtain⟨p,q,hpq⟩:=hm
     have hval:=congr_arg Subtype.val hpq
     exact⟨⟨p.1,ctx.hA0 ▸ p.2⟩,⟨q.1,ctx.hA0 ▸ q.2⟩,Subtype.ext hval⟩
  intro r
  let eA:ctx.Aloc ≃ₐ[C] Aloc':=Subalgebra.equivOfEq _ _ hEq_Aloc
  obtain⟨c,hc⟩:=hev' (eA r)
  refine⟨c, ?_⟩
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hc ⊢
  intro hu
  apply hc
  have hmap:eA (r-algebraMap C ctx.Aloc c)=eA r-algebraMap C Aloc' c:=by
   rw[map_sub,AlgEquiv.commutes]
  rw[←hmap];exact hu.map eA.toRingHom
 have hm0_le_M:∀a:ctx.A0,a∈ctx.m0 →
   (⟨a.1,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 a.2)⟩:ctx.R_norm)∈M:=by
  intro a ha
  rw[ctx.hm0_eq,Ideal.mem_span_pair] at ha
  obtain⟨p0,q0,hpq0⟩:=ha
  have heq:(⟨a.1,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 a.2)⟩:ctx.R_norm) =
    ⟨p0.1,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 p0.2)⟩*⟨D.u,ctx.u_mem_Rnorm⟩ +
    ⟨q0.1,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 q0.2)⟩*⟨D.v,ctx.v_mem_Rnorm⟩:=
   Subtype.ext (congr_arg Subtype.val hpq0).symm
  rw[heq];exact M.add_mem (M.mul_mem_left _ huM) (M.mul_mem_left _ hvM)
 have hmAloc_le_M:∀r:ctx.Aloc,r∈maximalIdeal ctx.Aloc →
   (⟨r.1,ctx.hAloc_le_Rnorm r.2⟩:ctx.R_norm)∈M:=by
  intro r hr
  obtain⟨ra,rs,hrs_not,hr_eq⟩:=show r.1∈locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ r.2
  have hra_m0:ra∈ctx.m0:=by
   by_contra hra_not
   exact(IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
    ⟨⟨rs.1/ra.1,ctx.hAloc ▸ ⟨rs,ra,hra_not,rfl⟩⟩,Subtype.ext (by
     have hra0:ra.1≠0:=fun h0=>hra_not (by rw[show ra=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     have hrs0:rs.1≠0:=fun h0=>hrs_not (by rw[show rs=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     change r.1*(rs.1/ra.1)=1;rw[hr_eq];field_simp [hra0,hrs0])⟩)
  have hprod:(⟨r.1,ctx.hAloc_le_Rnorm r.2⟩:ctx.R_norm) =
    ⟨ra.1,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 ra.2)⟩ *
    ⟨rs.1⁻¹,ctx.hAloc_le_Rnorm (ctx.hAloc ▸ ⟨1,rs,hrs_not,by simp[one_div]⟩)⟩:=Subtype.ext (by
   change r.1=ra.1*rs.1⁻¹;rw[hr_eq,div_eq_mul_inv])
  rw[hprod];exact M.mul_mem_right _ (hm0_le_M ra hra_m0)
 choose evC hevC using hAloc_ev
 intro z
 obtain⟨p,hp_mon,hp_ev⟩:=(ctx.hRnorm_iff z.1).mp z.2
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
  have hm:=hevC (1:ctx.Aloc)
  rw[hlead,map_zero,sub_zero] at hm
  exact(maximalIdeal.isMaximal ctx.Aloc).ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
 have hpC_ev:Polynomial.aeval (Ideal.Quotient.mk M z) pC=0:=by
  have hsum_zero: ∑j∈p.support,(⟨(p.coeff j).1,ctx.hAloc_le_Rnorm (p.coeff j).2⟩:ctx.R_norm)*z^j=0:=by
   apply Subtype.ext
   change (Subalgebra.val ctx.R_norm) (∑j∈p.support,_)=0
   rw[map_sum]
   have h1:Polynomial.eval₂ (Subalgebra.val ctx.Aloc) z.1 p=0:=hp_ev
   rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def] at h1
   exact h1
  rw[←map_zero (Ideal.Quotient.mk M), ←hsum_zero,map_sum,map_sum (Ideal.Quotient.mk M)]
  refine Finset.sum_congr rfl fun j _=> ?_
  rw[Polynomial.aeval_monomial,map_mul,map_pow]
  congr 1;symm
  change Ideal.Quotient.mk M _=Ideal.Quotient.mk M (algebraMap C ctx.R_norm (evC (p.coeff j)))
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
theorem coeff_mem_uv_of_eval_t_eq_zero (ctx : BlowupNormContext S E S' H' D)
    (H : Polynomial ctx.R_norm) (hH0 : ∑ j ∈ H.support, (H.coeff j).1 * D.t ^ j = 0) :
    let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
    let vR : ctx.R_norm := ⟨D.v, ctx.v_mem_Rnorm⟩
    ∀ k : ℕ, H.coeff k ∈ Ideal.span ({uR, vR} : Set ctx.R_norm) := by
  intro uR vR k
  by_cases hk_supp : k ∈ H.support
  swap
  · rw [Polynomial.notMem_support_iff.mp hk_supp]; exact Ideal.zero_mem _
  choose c hc using fun j : ℕ => ctx.hb_span (H.coeff j)
  let N := H.natDegree
  have ht_K0 : D.t ∈ ctx.bd.K0 :=
    ctx.bd.hV0_le_K0 (ctx.bd.hKt_le_V0 (ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl))
  have hsum_i : ∀ i : Fin ctx.r, ∑ j ∈ H.support, (c j i).1 * D.t ^ j = 0 := by
    have hcomb : ∑ i : Fin ctx.r,
        (⟨∑ j ∈ H.support, (c j i).1 * D.t ^ j,
          ctx.bd.K0.sum_mem fun j _ => ctx.bd.K0.mul_mem
            (ctx.bd.hV0_le_K0 (ctx.bd.hAloc_le (c j i).2))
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
    exact congr_arg Subtype.val (ctx.hb_linIndep _ hcomb i)
  have hcki_mem : ∀ i : Fin ctx.r,
      ∃ (a b : ctx.Aloc), (c k i).1 = a.1 * D.u + b.1 * D.v := by
    intro i
    have : ctx.m0.IsPrime := ctx.hm0_max.isPrime
    choose num den hden_not hcj_eq using fun j : ℕ => show (c j i).1 ∈ locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ (c j i).2
    let q0 : ctx.A0 := ∏ j ∈ H.support, den j
    have hq0_not : q0 ∉ ctx.m0 := by
      have hprod : ∀ (T : Finset ℕ), (∀ j ∈ T, den j ∉ ctx.m0) → (∏ j ∈ T, den j) ∉ ctx.m0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp; exact fun h1 => ctx.hm0_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        | insert j T hjT ih =>
          rw [Finset.prod_insert hjT]
          exact ctx.hm0_max.isPrime.mul_notMem (hT j (Finset.mem_insert_self _ _))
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
        (algebraicIndependent_iff_injective_aeval.mp ctx.hind)).trans (Subalgebra.equivOfEq _ _ hrange)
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
            rw [← hfA_eq j hj]; unfold ContractedPtData.t
            rw [div_pow]
            have hpow : D.u ^ N = D.u ^ (N - j) * D.u ^ j := by rw [← pow_add, Nat.sub_add_cancel hjle]
            rw [hpow]; field_simp [pow_ne_zero j D.u_ne_zero]
        _ = q0.1 * D.u ^ N * ∑ j ∈ H.support, (c j i).1 * D.t ^ j := (Finset.mul_sum ..).symm
        _ = 0 := by rw [hsum_i i, mul_zero]
    have hG0 : G = 0 := (algebraicIndependent_iff.mp ctx.hind) G hG_ev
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
      rw [ctx.hm0_eq]
      fin_cases idx
      · change ePoly (MvPolynomial.X (0 : Fin 2)) ∈ _
        have hX0 : ePoly (MvPolynomial.X (0 : Fin 2)) = ⟨D.u, ctx.u_mem_A0⟩ := Subtype.ext (by simp [ePoly])
        rw [hX0]; exact Ideal.subset_span (Set.mem_insert _ _)
      · change ePoly (MvPolynomial.X (1 : Fin 2)) ∈ _
        have hX1 : ePoly (MvPolynomial.X (1 : Fin 2)) = ⟨D.v, ctx.v_mem_A0⟩ := Subtype.ext (by simp [ePoly])
        rw [hX1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [ctx.hm0_eq, Ideal.mem_span_pair] at hfAk_m0
    obtain ⟨pA, qA, hpq⟩ := hfAk_m0
    have hq0_ne0 : q0.1 ≠ 0 := fun h0 => hq0_not (by rw [show q0 = 0 from Subtype.ext h0]; exact ctx.m0.zero_mem)
    refine ⟨⟨pA.1 / q0.1, ctx.hAloc ▸ ⟨pA, q0, hq0_not, rfl⟩⟩,
      ⟨qA.1 / q0.1, ctx.hAloc ▸ ⟨qA, q0, hq0_not, rfl⟩⟩, ?_⟩
    have hval := congr_arg Subtype.val hpq
    change pA.1 * D.u + qA.1 * D.v = (fA k).1 at hval
    have h1 := hfA_eq k hk_supp
    apply mul_left_cancel₀ hq0_ne0
    rw [h1, ← hval]; field_simp [hq0_ne0]
  choose aA bA habA using hcki_mem
  rw [Ideal.mem_span_pair]
  refine ⟨∑ i : Fin ctx.r, ⟨(aA i).1, ctx.hAloc_le_Rnorm (aA i).2⟩ * ctx.b i,
    ∑ i : Fin ctx.r, ⟨(bA i).1, ctx.hAloc_le_Rnorm (bA i).2⟩ * ctx.b i, Subtype.ext ?_⟩
  change ((Subalgebra.val ctx.R_norm) (∑ i : Fin ctx.r, _)) * D.u +
    ((Subalgebra.val ctx.R_norm) (∑ i : Fin ctx.r, _)) * D.v = (H.coeff k).1
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, hc k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [habA i]
  change ((aA i).1 * (ctx.b i).1) * D.u + ((bA i).1 * (ctx.b i).1) * D.v =
    ((aA i).1 * D.u + (bA i).1 * D.v) * (ctx.b i).1
  ring
private lemma aeval_u_unit_of_coeff_zero_ne_zero(ctx:BlowupNormContext S E S' H' D)
  (g:Polynomial ctx.bd.Kt)(hg0:g.coeff 0≠0):
  ∃hgV:Polynomial.aeval D.u g∈ctx.bd.V0,
   IsUnit (⟨Polynomial.aeval D.u g,hgV⟩:ctx.bd.V0):=by
 have hpoly_V0:∀p:Polynomial ctx.bd.Kt,Polynomial.aeval D.u p∈ctx.bd.V0:=fun p=>by
  induction p using Polynomial.induction_on' with
  | add a b ha hb=>rw[map_add];exact ctx.bd.V0.add_mem ha hb
  | monomial k c=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
   exact ctx.bd.V0.mul_mem (ctx.bd.hKt_le_V0 c.2) (ctx.bd.V0.pow_mem ctx.bd.hu_mem k)
 refine⟨hpoly_V0 g, ?_⟩
 have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.hDVR
 rw[←IsLocalRing.notMem_maximalIdeal];intro hm
 obtain⟨q,hq⟩:=Polynomial.X_dvd_iff.mpr (show(g-Polynomial.C (g.coeff 0)).coeff 0=0 by simp)
 have hsplit:g=Polynomial.C (g.coeff 0)+Polynomial.X*q:=by linear_combination hq
 have hu_mV0:(⟨D.u,ctx.bd.hu_mem⟩:ctx.bd.V0)∈maximalIdeal ctx.bd.V0:=
  ctx.bd.hmax_eq ▸ Ideal.subset_span rfl
 have hc_m:(⟨(g.coeff 0).1,ctx.bd.hKt_le_V0 (g.coeff 0).2⟩:ctx.bd.V0)∈maximalIdeal ctx.bd.V0:=by
  have heq:(⟨(g.coeff 0).1,ctx.bd.hKt_le_V0 (g.coeff 0).2⟩:ctx.bd.V0) =
    ⟨Polynomial.aeval D.u g,hpoly_V0 g⟩-⟨D.u,ctx.bd.hu_mem⟩*⟨Polynomial.aeval D.u q,hpoly_V0 q⟩:=by
   apply Subtype.ext
   have h1:=congr_arg (Polynomial.aeval D.u) hsplit
   rw[map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X] at h1
   change (g.coeff 0).1=Polynomial.aeval D.u g-D.u*Polynomial.aeval D.u q
   change Polynomial.aeval D.u g=(g.coeff 0).1+D.u*Polynomial.aeval D.u q at h1
   linear_combination -h1
  rw[heq];exact(maximalIdeal ctx.bd.V0).sub_mem hm ((maximalIdeal ctx.bd.V0).mul_mem_right _ hu_mV0)
 have hc_u:IsUnit (⟨(g.coeff 0).1,ctx.bd.hKt_le_V0 (g.coeff 0).2⟩:ctx.bd.V0):=
  isUnit_iff_exists_inv.mpr ⟨⟨((g.coeff 0)⁻¹).1,ctx.bd.hKt_le_V0 ((g.coeff 0)⁻¹).2⟩,
   Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hg0))⟩
 exact(IsLocalRing.notMem_maximalIdeal.mpr hc_u) hc_m
private lemma exists_Kt_frac(ctx:BlowupNormContext S E S' H' D)(z:ctx.bd.Kt):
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
  exact⟨Polynomial.X,1,by simp,by simp[ContractedPtData.t]⟩
 exact hKt_le z.2
private lemma clear_C0_pair_to_Rnorm_poly (ctx : BlowupNormContext S E S' H' D) (sC aC : ctx.C0) :
    ∃ (d : ctx.bd.V0) (_ : IsUnit d) (S_poly A_poly : Polynomial ctx.R_norm),
      Polynomial.aeval D.t (S_poly.map (Subalgebra.val ctx.R_norm).toRingHom) = d.1 * sC.1 ∧
      Polynomial.aeval D.t (A_poly.map (Subalgebra.val ctx.R_norm).toRingHom) = d.1 * aC.1 := by
  let uR : ctx.R_norm := ⟨D.u, ctx.u_mem_Rnorm⟩
  obtain ⟨cs, hcs⟩ := (ctx.hC0_iff sC.1).mp sC.2
  obtain ⟨ca, hca⟩ := (ctx.hC0_iff aC.1).mp aC.2
  choose fs gs hgs0 hcs_eq using fun i => ctx.bd.hdenom_Kt (cs i)
  choose fa ga hga0 hca_eq using fun i => ctx.bd.hdenom_Kt (ca i)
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
  obtain ⟨hDu_memV0, hDu_unitV0⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero Du_poly hDu0
  let ps : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fs i * (∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)
  let pa : Fin ctx.r → Polynomial ctx.bd.Kt :=
    fun i => fa i * (∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)
  have hps_eq : ∀ i, Polynomial.aeval D.u Du_poly * (cs i).1 = Polynomial.aeval D.u (ps i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero (gs i) (hgs0 i)
    have hgs_ne0 : Polynomial.aeval D.u (gs i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (gs i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = gs i * ((∏ j ∈ Finset.univ.erase i, gs j) * (∏ j : Fin ctx.r, ga j)) := by
      dsimp only [Du_poly]; rw [← mul_assoc, Finset.mul_prod_erase Finset.univ gs (Finset.mem_univ i)]
    rw [hDu_split, hcs_eq i]; simp only [ps, map_mul]; field_simp [hgs_ne0]
  have hpa_eq : ∀ i, Polynomial.aeval D.u Du_poly * (ca i).1 = Polynomial.aeval D.u (pa i) := fun i => by
    obtain ⟨hgV, hgi_u⟩ := ctx.aeval_u_unit_of_coeff_zero_ne_zero (ga i) (hga0 i)
    have hga_ne0 : Polynomial.aeval D.u (ga i) ≠ 0 := fun h0 =>
      not_isUnit_zero (Subtype.ext (show (⟨Polynomial.aeval D.u (ga i), hgV⟩ : ctx.bd.V0).1 = (0 : ctx.bd.V0).1 from h0) ▸ hgi_u)
    have hDu_split : Du_poly = ga i * ((∏ j ∈ Finset.univ.erase i, ga j) * (∏ j : Fin ctx.r, gs j)) := by
      dsimp only [Du_poly]; rw [mul_comm, ← mul_assoc, Finset.mul_prod_erase Finset.univ ga (Finset.mem_univ i)]
    rw [hDu_split, hca_eq i]; simp only [pa, map_mul]; field_simp [hga_ne0]
  let Mdeg : ℕ := max (Finset.univ.sup fun i => (ps i).natDegree) (Finset.univ.sup fun i => (pa i).natDegree) + 1
  choose ns ds hds_ne0 hps_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.exists_Kt_frac ((ps p.1).coeff p.2.1)
  choose na da hda_ne0 hpa_frac using fun (p : Fin ctx.r × Fin Mdeg) => ctx.exists_Kt_frac ((pa p.1).coeff p.2.1)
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
  let liftPoly : C[X] → Polynomial ctx.R_norm := Polynomial.map (algebraMap C ctx.R_norm)
  let S_poly : Polynomial ctx.R_norm :=
    ∑ p : Fin ctx.r × Fin Mdeg, liftPoly (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  let A_poly : Polynomial ctx.R_norm :=
    ∑ p : Fin ctx.r × Fin Mdeg, liftPoly (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)
  have hQt_unitV0 : IsUnit (⟨Polynomial.aeval D.t Qpoly, ctx.bd.hKt_le_V0 hQt_Kt⟩ : ctx.bd.V0) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(Polynomial.aeval D.t Qpoly)⁻¹, ctx.bd.hKt_le_V0 (ctx.bd.Kt.inv_mem hQt_Kt)⟩,
      Subtype.ext (mul_inv_cancel₀ hQt_ne0)⟩
  let d : ctx.bd.V0 := ⟨Polynomial.aeval D.t Qpoly, ctx.bd.hKt_le_V0 hQt_Kt⟩ * ⟨Polynomial.aeval D.u Du_poly, hDu_memV0⟩
  refine ⟨d, hQt_unitV0.mul hDu_unitV0, S_poly, A_poly, ?_, ?_⟩
  · dsimp only [S_poly, d]; rw [Polynomial.map_sum, map_sum, hcs, Subalgebra.coe_mul, Finset.mul_sum]
    calc ∑ p : Fin ctx.r × Fin Mdeg,
          Polynomial.aeval D.t ((liftPoly (Qs p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.R_norm).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((ps i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQs_ev (i, m)]
          congr 1
          dsimp only [liftPoly]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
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
          Polynomial.aeval D.t ((liftPoly (Qa p) * Polynomial.C (uR ^ p.2.1 * ctx.b p.1)).map (Subalgebra.val ctx.R_norm).toRingHom)
        = ∑ i : Fin ctx.r, ∑ m : Fin Mdeg,
          (Polynomial.aeval D.t Qpoly * ((pa i).coeff m.1).1) * (D.u ^ m.1 * (ctx.b i).1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← hQa_ev (i, m)]
          congr 1
          dsimp only [liftPoly]; rw [Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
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
private lemma nc0t(ctx:BlowupNormContext S E S' H' D)(x:ctx.R_norm)(hx_M1:x∈ctx.M1):
  let u1:ctx.R1:=⟨D.u,ctx.u_mem_R1⟩
  let v1:ctx.R1:=⟨D.v,ctx.v_mem_R1⟩
  have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
  (⟨x.1,ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 x.2⟩:ctx.R1)∈Ideal.span ({u1,v1}:Set ctx.R1):=by
 intro u1 v1 hM1p
 have:ctx.N1.IsPrime:=ctx.hN1_max.isPrime
 have hC01_E:ctx.C01=E.1:=ctx.ne7f
 let uR:ctx.R_norm:=⟨D.u,ctx.u_mem_Rnorm⟩
 let vR:ctx.R_norm:=⟨D.v,ctx.v_mem_Rnorm⟩
 have hx_mE:(⟨x.1,ctx.hRnorm_le_E x.2⟩:E.1)∈maximalIdeal E.1:=by
  rw[ctx.hM1_eq] at hx_M1;exact hx_M1
 have hdiv_memE:x.1/D.u∈E.1:=by
  by_cases hx0:x.1=0
  · rw[hx0,zero_div];exact E.1.zero_mem
  · have hpos:0<dvrOrd E.1 x.1:=(dvrOrd_pos_iff E.1 hx0).mpr ⟨ctx.hRnorm_le_E x.2,hx_mE⟩
    have hnn:0≤dvrOrd E.1 (x.1/D.u):=by
     rw[dvrOrd_div E.1 hx0 D.u_ne_zero,show dvrOrd E.1 D.u=1 from D.ordVal_u];omega
    exact(dvrOrd_nonneg_iff E.1 (div_ne_zero hx0 D.u_ne_zero)).mp hnn
 have hdiv_C01:x.1/D.u∈locSubalgebra ctx.C0 ctx.N1:=ctx.hC01 ▸ (hC01_E ▸ hdiv_memE)
 obtain⟨aC,sC,hsC_not,hx_eq_as⟩:=hdiv_C01
 have hsC0:sC.1≠0:=fun h0=>hsC_not (by rw[show sC=0 from Subtype.ext h0];exact ctx.N1.zero_mem)
 have hrel0:sC.1*x.1=D.u*aC.1:=by
  have h1:=congr_arg (· * (D.u*sC.1)) hx_eq_as
  field_simp [D.u_ne_zero,hsC0] at h1
  linear_combination h1
 obtain⟨d,hd_unit,S_poly,A_poly,hS_eval,hA_eval⟩:=ctx.clear_C0_pair_to_Rnorm_poly sC aC
 have heval_sum:∀P:Polynomial ctx.R_norm,
   ∑j∈P.support,(P.coeff j).1*D.t^j=Polynomial.aeval D.t (P.map (Subalgebra.val ctx.R_norm).toRingHom):=fun P=>by
  rw[Polynomial.aeval_def,Polynomial.eval₂_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  rfl
 let H:Polynomial ctx.R_norm:=S_poly*Polynomial.C x-Polynomial.C uR*A_poly
 have hH0: ∑j∈H.support,(H.coeff j).1*D.t^j=0:=by
  rw[heval_sum H]
  dsimp only[H]
  rw[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,
   map_sub,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,hS_eval,hA_eval]
  change (d.1*sC.1)*x.1-D.u*(d.1*aC.1)=0
  linear_combination d.1*hrel0
 have hH_coeff:=ctx.coeff_mem_uv_of_eval_t_eq_zero H hH0
 have ht_Kt:D.t∈ctx.bd.Kt:=ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
 have hex_j0:∃j0:ℕ,S_poly.coeff j0∉ctx.M1:=by
  by_contra hall;push Not at hall
  have hS_in_N1:(⟨d.1*sC.1,ctx.C0.mul_mem (ctx.hV0_le_C0 d.2) sC.2⟩:ctx.C0)∈ctx.N1:=by
   have hval_eq:(⟨d.1*sC.1,ctx.C0.mul_mem (ctx.hV0_le_C0 d.2) sC.2⟩:ctx.C0) =
     ∑j∈S_poly.support,⟨(S_poly.coeff j).1,ctx.hRnorm_le_C0 (S_poly.coeff j).2⟩ *
      ⟨D.t,ctx.hV0_le_C0 (ctx.bd.hKt_le_V0 ht_Kt)⟩^j:=by
    apply Subtype.ext
    change d.1*sC.1=(Subalgebra.val ctx.C0) (∑j∈S_poly.support,_)
    rw[←hS_eval, ←heval_sum S_poly,map_sum]
    refine Finset.sum_congr rfl fun j _=>by simp
   rw[hval_eq]
   refine Ideal.sum_mem _ fun j _=>Ideal.mul_mem_right _ _ ?_
   have hj:=hall j
   rw[ctx.hM1_eq] at hj
   rw[ctx.hN1_eq];exact hj
  have hd_notN1:(⟨d.1,ctx.hV0_le_C0 d.2⟩:ctx.C0)∉ctx.N1:=by
   intro hmem
   obtain⟨uV,huV⟩:=hd_unit
   have hunit:IsUnit (⟨d.1,ctx.hV0_le_C0 d.2⟩:ctx.C0):=
    isUnit_iff_exists_inv.mpr ⟨⟨(uV⁻¹:ctx.bd.V0ˣ).1.1,ctx.hV0_le_C0 (uV⁻¹:ctx.bd.V0ˣ).1.2⟩,
     Subtype.ext (by
      have h1:=congr_arg Subtype.val uV.mul_inv
      have h2:uV.1.1=d.1:=congr_arg Subtype.val huV
      change d.1*(uV⁻¹:ctx.bd.V0ˣ).1.1=1
      rw[←h2];exact h1)⟩
   exact ctx.hN1_max.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hunit)
  exact ctx.hN1_max.isPrime.mul_notMem hd_notN1 hsC_not hS_in_N1
 obtain⟨j0,hj0_not⟩:=hex_j0
 have hcoeff_j0:S_poly.coeff j0*x-uR*A_poly.coeff j0∈Ideal.span ({uR,vR}:Set ctx.R_norm):=by
  have h1:=hH_coeff j0
  dsimp only[H] at h1
  simpa[Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul] using h1
 have hsx_mem:S_poly.coeff j0*x∈Ideal.span ({uR,vR}:Set ctx.R_norm):=by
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
theorem R1_maximalIdeal_eq_span_uv(ctx:BlowupNormContext S E S' H' D):
  let u1:ctx.R1:=⟨D.u,ctx.u_mem_R1⟩
  let v1:ctx.R1:=⟨D.v,ctx.v_mem_R1⟩
  have:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
  maximalIdeal ctx.R1=Ideal.span ({u1,v1}:Set ctx.R1) ∧
   ∀x:ctx.R1, ∃c:C,x-algebraMap C ctx.R1 c∈Ideal.span ({u1,v1}:Set ctx.R1):=by
 intro u1 v1 hlocR1
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:ctx.M1.IsMaximal:=ctx.hM1_max
 let uR:ctx.R_norm:=⟨D.u,ctx.u_mem_Rnorm⟩
 let vR:ctx.R_norm:=⟨D.v,ctx.v_mem_Rnorm⟩
 have huv_le_max:Ideal.span ({u1,v1}:Set ctx.R1)≤ maximalIdeal ctx.R1:=by
  rw[Ideal.span_le];rintro y (rfl | rfl)
  · rw[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    have hinvE:D.u⁻¹∈E.1:=by
     obtain⟨w,hw⟩:=hu
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=D.u:=congr_arg Subtype.val hw
     have hwinv:(w⁻¹:ctx.R1ˣ).1.1=D.u⁻¹:=by
      apply mul_left_cancel₀ D.u_ne_zero;rw[mul_inv_cancel₀ D.u_ne_zero, ←h2];exact h1
     rw[←hwinv];exact ctx.hR1_le_E (w⁻¹:ctx.R1ˣ).1.2
    have h1:0≤dvrOrd E.1 D.u⁻¹:=(dvrOrd_nonneg_iff E.1 (inv_ne_zero D.u_ne_zero)).mpr hinvE
    rw[dvrOrd_inv E.1 D.u,show dvrOrd E.1 D.u=1 from D.ordVal_u] at h1;omega
  · rw[SetLike.mem_coe,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    have hinvE:D.v⁻¹∈E.1:=by
     obtain⟨w,hw⟩:=hu
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=D.v:=congr_arg Subtype.val hw
     have hwinv:(w⁻¹:ctx.R1ˣ).1.1=D.v⁻¹:=by
      apply mul_left_cancel₀ D.v_ne_zero;rw[mul_inv_cancel₀ D.v_ne_zero, ←h2];exact h1
     rw[←hwinv];exact ctx.hR1_le_E (w⁻¹:ctx.R1ˣ).1.2
    have h1:0≤dvrOrd E.1 D.v⁻¹:=(dvrOrd_nonneg_iff E.1 (inv_ne_zero D.v_ne_zero)).mpr hinvE
    rw[dvrOrd_inv E.1 D.v,show dvrOrd E.1 D.v=1 from D.ordVal_v] at h1;omega
 have hmax_eq:maximalIdeal ctx.R1=Ideal.span ({u1,v1}:Set ctx.R1):=by
  apply le_antisymm _ huv_le_max
  intro y hy
  have hy':y.1∈locSubalgebra ctx.R_norm ctx.M1:=ctx.hR1 ▸ y.2
  obtain⟨a,s,hs_not,hy_eq⟩:=hy'
  have ha_M1:a∈ctx.M1:=by
   by_contra ha_not
   have hy_unit:IsUnit y:=isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/a.1,ctx.hR1 ▸ ⟨s,a,ha_not,rfl⟩⟩,Subtype.ext (by
     have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
     change y.1*(s.1/a.1)=1;rw[hy_eq];field_simp [ha0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
  have ha_uv:=ctx.nc0t a ha_M1
  have hs_inv:(⟨s.1⁻¹,ctx.hR1 ▸ ⟨1,s,hs_not,by simp[one_div]⟩⟩:ctx.R1) *
    ⟨a.1,ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 a.2⟩=y:=Subtype.ext (by
   change s.1⁻¹*a.1=y.1;rw[hy_eq,div_eq_inv_mul])
  rw[←hs_inv]
  exact Ideal.mul_mem_left _ _ ha_uv
 refine⟨hmax_eq,fun y=> ?_⟩
 have huM1:uR∈ctx.M1:=by
  rw[ctx.hM1_eq]
  exact((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
 have hvM1:vR∈ctx.M1:=by
  rw[ctx.hM1_eq]
  exact((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
 have hy_mem:y.1∈locSubalgebra ctx.R_norm ctx.M1:=ctx.hR1 ▸ y.2
 obtain⟨a,s,hs_not,hy_eq⟩:=hy_mem
 obtain⟨ca,hca⟩:=ctx.res_mod_max_eq_C ctx.M1 huM1 hvM1 a
 obtain⟨cs,hcs⟩:=ctx.res_mod_max_eq_C ctx.M1 huM1 hvM1 s
 have hcs0:cs≠0:=fun h0=>hs_not (by simpa[h0] using hcs)
 refine⟨ca/cs, ?_⟩
 have hnum_M1:a-algebraMap C ctx.R_norm (ca/cs)*s∈ctx.M1:=by
  have heq:a-algebraMap C ctx.R_norm (ca/cs)*s =
    (a-algebraMap C ctx.R_norm ca)-algebraMap C ctx.R_norm (ca/cs)*(s-algebraMap C ctx.R_norm cs):=by
   rw[mul_sub, ←map_mul,div_mul_cancel₀ _ hcs0];ring
  rw[heq];exact ctx.M1.sub_mem hca (ctx.M1.mul_mem_left _ hcs)
 have hsub_eq:y-algebraMap C ctx.R1 (ca/cs) =
   ⟨s.1⁻¹,ctx.hR1 ▸ ⟨1,s,hs_not,by simp[one_div]⟩⟩ *
   ⟨(a-algebraMap C ctx.R_norm (ca/cs)*s).1,
    ctx.hR1 ▸ le_locSubalgebra ctx.R_norm ctx.M1 (a-algebraMap C ctx.R_norm (ca/cs)*s).2⟩:=Subtype.ext (by
  have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.M1.zero_mem)
  change y.1-algebraMap C K (ca/cs)=s.1⁻¹*(a.1-algebraMap C K (ca/cs)*s.1)
  rw[hy_eq];field_simp [hs0])
 rw[hsub_eq]
 exact Ideal.mul_mem_left _ _ (ctx.nc0t _ hnum_M1)
end BlowupNormContext
end BlowupNorm
end
end CastelnuovoContract7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace CastelnuovoSmooth7000
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SurfaceCanonical7000 SurfaceAsympRR7000 CastelnuovoLocal7000 CastelnuovoContract7000
section SmoothContractedPt
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable{S:SmoothProjSurface C K}{E:S.toProjModel.PrimeDiv}
variable{S':ProjModel C K}{H':S.Div}{D:ContractedPtData S E S' H'}
private lemma exists_hom_Rnorm_to_C(ctx:BlowupNormContext S E S' H' D)
  (M':Ideal ctx.R_norm) [hM'_max:M'.IsMaximal]
  (huM':(⟨D.u,ctx.u_mem_Rnorm⟩:ctx.R_norm)∈M')
  (hvM':(⟨D.v,ctx.v_mem_Rnorm⟩:ctx.R_norm)∈M'):
  ∃φ:ctx.R_norm →+* C,
   (∀z:ctx.R_norm,z-algebraMap C ctx.R_norm (φ z)∈M') ∧
   (∀c:C,φ (algebraMap C ctx.R_norm c)=c) ∧
   RingHom.ker φ=M':=by
 choose φ hφ using ctx.res_mod_max_eq_C M' huM' hvM'
 have hscalar_zero:∀c:C,algebraMap C ctx.R_norm c∈M'→c=0:=by
  intro c hc
  by_contra hc0
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hc ((IsUnit.mk0 c hc0).map (algebraMap C ctx.R_norm)))
 have huniq:∀(z:ctx.R_norm) (c:C),z-algebraMap C ctx.R_norm c∈M'→φ z=c:=by
  intro z c hc
  have hdiff:algebraMap C ctx.R_norm (φ z-c)∈M':=by
   rw[map_sub]
   have heq:algebraMap C ctx.R_norm (φ z)-algebraMap C ctx.R_norm c =
     (z-algebraMap C ctx.R_norm c)-(z-algebraMap C ctx.R_norm (φ z)):=by ring
   rw[heq];exact M'.sub_mem hc (hφ z)
  exact sub_eq_zero.mp (hscalar_zero _ hdiff)
 let φ_hom:ctx.R_norm →+* C:=
  { toFun:=φ
    map_one':=huniq 1 1 (by rw[map_one,sub_self];exact M'.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (φ x*φ y)
     have heq:x*y-algebraMap C ctx.R_norm (φ x*φ y) =
       (x-algebraMap C ctx.R_norm (φ x))*y +
       algebraMap C ctx.R_norm (φ x)*(y-algebraMap C ctx.R_norm (φ y)):=by
      rw[map_mul];ring
     rw[heq];exact M'.add_mem (M'.mul_mem_right _ (hφ x)) (M'.mul_mem_left _ (hφ y))
    map_zero':=huniq 0 0 (by rw[map_zero,sub_self];exact M'.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (φ x+φ y)
     have heq:x+y-algebraMap C ctx.R_norm (φ x+φ y) =
       (x-algebraMap C ctx.R_norm (φ x))+(y-algebraMap C ctx.R_norm (φ y)):=by
      rw[map_add];ring
     rw[heq];exact M'.add_mem (hφ x) (hφ y) }
 refine⟨φ_hom,hφ,fun c=>huniq _ c (by rw[sub_self];exact M'.zero_mem), ?_⟩
 ext z
 simp only[RingHom.mem_ker]
 constructor
 · intro hz;change φ z=0 at hz;simpa[hz] using hφ z
 · intro hz;exact huniq z 0 (by simpa using hz)
private lemma exists_hom_V0_to_Kt_compat(ctx:BlowupNormContext S E S' H' D)
  (M':Ideal ctx.R_norm) [hM'_max:M'.IsMaximal]
  (φ:ctx.R_norm →+* C)(hφ_ker:RingHom.ker φ=M')
  (hφ_alg:∀c:C,φ (algebraMap C ctx.R_norm c)=c):
  ∃ψ:ctx.bd.V0 →+* ctx.bd.Kt,
   (∀c:ctx.bd.Kt,ψ ⟨c.1,ctx.bd.hKt_le_V0 c.2⟩=c) ∧
   (∀a:ctx.Aloc,
    ψ ⟨a.1,ctx.bd.hAloc_le a.2⟩=algebraMap C ctx.bd.Kt (φ ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩)):=by
 have:IsDiscreteValuationRing ctx.bd.V0:=ctx.bd.hDVR
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 have:IsLocalRing ctx.Aloc:=ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0
 let mV0:Ideal ctx.bd.V0:=maximalIdeal ctx.bd.V0
 have hmV0_eq:mV0=Ideal.span ({⟨D.u,ctx.bd.hu_mem⟩}:Set ctx.bd.V0):=ctx.bd.hmax_eq
 choose ψ hψ using ctx.bd.hres_Kt
 have hKt_zero:∀c:ctx.bd.Kt,(⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0)∈mV0→c=0:=by
  intro c hc
  by_contra hc0
  have hu:IsUnit (⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0):=
   isUnit_iff_exists_inv.mpr ⟨⟨(c⁻¹).1,ctx.bd.hKt_le_V0 (c⁻¹).2⟩,
    Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hc0))⟩
  exact(maximalIdeal.isMaximal ctx.bd.V0).ne_top (Ideal.eq_top_of_isUnit_mem mV0 hc hu)
 have huniq:∀(a:ctx.bd.V0) (c:ctx.bd.Kt),
   a-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩∈mV0→ψ a=c:=by
  intro a c hc
  have hdiff:(⟨(ψ a-c).1,ctx.bd.hKt_le_V0 (ψ a-c).2⟩:ctx.bd.V0)∈mV0:=by
   have heq:(⟨(ψ a-c).1,ctx.bd.hKt_le_V0 (ψ a-c).2⟩:ctx.bd.V0) =
     (a-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩)-(a-⟨(ψ a).1,ctx.bd.hKt_le_V0 (ψ a).2⟩):=by
    apply Subtype.ext;change (ψ a).1-c.1=(a.1-c.1)-(a.1-(ψ a).1);ring
   rw[heq];exact mV0.sub_mem hc (hmV0_eq.symm ▸ hψ a)
  exact sub_eq_zero.mp (hKt_zero _ hdiff)
 let ψ_hom:ctx.bd.V0 →+* ctx.bd.Kt:=
  { toFun:=ψ
    map_one':=huniq 1 1 (by
     have h:(1:ctx.bd.V0)-⟨(1:ctx.bd.Kt).1,ctx.bd.hKt_le_V0 (1:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 1)
     rw[h];exact mV0.zero_mem)
    map_mul':=fun x y=>by
     apply huniq (x*y) (ψ x*ψ y)
     have heq:x*y-⟨(ψ x*ψ y).1,ctx.bd.hKt_le_V0 (ψ x*ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩)*y +
       ⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩*(y-⟨(ψ y).1,ctx.bd.hKt_le_V0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1*y.1-(ψ x).1*(ψ y).1=(x.1-(ψ x).1)*y.1+(ψ x).1*(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (mV0.mul_mem_right _ (hmV0_eq.symm ▸ hψ x))
      (mV0.mul_mem_left _ (hmV0_eq.symm ▸ hψ y))
    map_zero':=huniq 0 0 (by
     have h:(0:ctx.bd.V0)-⟨(0:ctx.bd.Kt).1,ctx.bd.hKt_le_V0 (0:ctx.bd.Kt).2⟩=0:=
      Subtype.ext (sub_self 0)
     rw[h];exact mV0.zero_mem)
    map_add':=fun x y=>by
     apply huniq (x+y) (ψ x+ψ y)
     have heq:x+y-⟨(ψ x+ψ y).1,ctx.bd.hKt_le_V0 (ψ x+ψ y).2⟩ =
       (x-⟨(ψ x).1,ctx.bd.hKt_le_V0 (ψ x).2⟩)+(y-⟨(ψ y).1,ctx.bd.hKt_le_V0 (ψ y).2⟩):=by
      apply Subtype.ext
      change x.1+y.1-((ψ x).1+(ψ y).1)=(x.1-(ψ x).1)+(y.1-(ψ y).1)
      ring
     rw[heq]
     exact mV0.add_mem (hmV0_eq.symm ▸ hψ x) (hmV0_eq.symm ▸ hψ y) }
 have huV0_mem:(⟨D.u,ctx.bd.hu_mem⟩:ctx.bd.V0)∈mV0:=hmV0_eq.symm ▸ Ideal.subset_span rfl
 have hvV0_mem:(⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:ctx.bd.V0)∈mV0:=by
  have ht_Kt:D.t∈ctx.bd.Kt:=ctx.bd.hKt ▸ IntermediateField.subset_adjoin C _ rfl
  have hveq:(⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:ctx.bd.V0) =
    ⟨D.t,ctx.bd.hKt_le_V0 ht_Kt⟩*⟨D.u,ctx.bd.hu_mem⟩:=
   Subtype.ext (div_mul_cancel₀ D.v D.u_ne_zero).symm
  rw[hveq];exact mV0.mul_mem_left _ huV0_mem
 have hm0_le_mV0:∀r:ctx.A0,r∈ctx.m0 →
   (⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0)∈mV0:=by
  intro r hr
  rw[ctx.hm0_eq,Ideal.mem_span_pair] at hr
  obtain⟨p0,q0,hpq0⟩:=hr
  have heq:(⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩:ctx.bd.V0) =
    ⟨p0.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 p0.2)⟩*⟨D.u,ctx.bd.hu_mem⟩ +
    ⟨q0.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 q0.2)⟩ *
     ⟨D.v,ctx.bd.hAloc_le ctx.v_mem_Aloc⟩:=
   Subtype.ext (congr_arg Subtype.val hpq0).symm
  rw[heq];exact mV0.add_mem (mV0.mul_mem_left _ huV0_mem) (mV0.mul_mem_left _ hvV0_mem)
 have hmAloc_le_mV0:∀a:ctx.Aloc,a∈maximalIdeal ctx.Aloc →
   (⟨a.1,ctx.bd.hAloc_le a.2⟩:ctx.bd.V0)∈mV0:=by
  intro a ha
  obtain⟨r,s,hs_not,ha_eq⟩:=show a.1∈locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ a.2
  have hr_m0:r∈ctx.m0:=by
   by_contra hr_not
   exact(IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/r.1,ctx.hAloc ▸ ⟨s,r,hr_not,rfl⟩⟩,Subtype.ext (by
     have hr0:r.1≠0:=fun h0=>hr_not (by rw[show r=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
     change a.1*(s.1/r.1)=1;rw[ha_eq];field_simp [hr0,hs0])⟩)
  have hprod:(⟨a.1,ctx.bd.hAloc_le a.2⟩:ctx.bd.V0) =
    ⟨r.1,ctx.bd.hAloc_le (ctx.hAloc ▸ le_locSubalgebra ctx.A0 ctx.m0 r.2)⟩ *
    ⟨s.1⁻¹,ctx.bd.hAloc_le (ctx.hAloc ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩:=Subtype.ext (by
   change a.1=r.1*s.1⁻¹;rw[ha_eq,div_eq_mul_inv])
  rw[hprod];exact mV0.mul_mem_right _ (hm0_le_mV0 r hr_m0)
 refine⟨ψ_hom,fun c=>huniq _ c (by
  have h:(⟨c.1,ctx.bd.hKt_le_V0 c.2⟩:ctx.bd.V0)-⟨c.1,ctx.bd.hKt_le_V0 c.2⟩=0:=sub_self _
  rw[h];exact mV0.zero_mem),fun a=> ?_⟩
 let c:C:=φ ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩
 have hsub_M':(⟨a.1,ctx.hAloc_le_Rnorm a.2⟩:ctx.R_norm)-algebraMap C ctx.R_norm c∈M':=by
  rw[←hφ_ker,RingHom.mem_ker,map_sub,hφ_alg c,sub_self]
 have hsub_mAloc:a-algebraMap C ctx.Aloc c∈maximalIdeal ctx.Aloc:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  have huR:IsUnit ((Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a-algebraMap C ctx.Aloc c)):=
   hu.map (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom
  have heq:(Subalgebra.inclusion ctx.hAloc_le_Rnorm) (a-algebraMap C ctx.Aloc c) =
    ⟨a.1,ctx.hAloc_le_Rnorm a.2⟩-algebraMap C ctx.R_norm c:=Subtype.ext rfl
  rw[heq] at huR
  exact hM'_max.ne_top (Ideal.eq_top_of_isUnit_mem M' hsub_M' huR)
 exact huniq ⟨a.1,ctx.bd.hAloc_le a.2⟩ (algebraMap C ctx.bd.Kt c) (hmAloc_le_mV0 _ hsub_mAloc)
theorem unique_maximal_Rnorm_over_qE (ctx : BlowupNormContext S E S' H' D)
    (M' : Ideal ctx.R_norm) [hM'_max : M'.IsMaximal]
    (hqE_le : ctx.qE ≤ M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom) :
    M' = ctx.M1 := by
  have huR_M' : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ M' := by
    have hu_qE : (⟨D.u, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert D.u {D.v}))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw [show dvrOrd E.1 D.u = 1 from D.ordVal_u]; omega)).2
    exact hqE_le hu_qE
  have hvR_M' : (⟨D.v, ctx.v_mem_Rnorm⟩ : ctx.R_norm) ∈ M' := by
    have hv_qE : (⟨D.v, ctx.hA0_le_R0 (ctx.hA0 ▸ Algebra.subset_adjoin (Set.mem_insert_of_mem D.u (Set.mem_singleton D.v)))⟩ : ctx.R0) ∈ ctx.qE :=
      ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw [show dvrOrd E.1 D.v = 1 from D.ordVal_v]; omega)).2
    exact hqE_le hv_qE
  obtain ⟨φ, _, hφ_alg, hφ_ker⟩ := exists_hom_Rnorm_to_C ctx M' huR_M' hvR_M'
  obtain ⟨ψ, _, hψ_Aloc⟩ := exists_hom_V0_to_Kt_compat ctx M' φ hφ_ker hφ_alg
  have hcoord_uniq : ∀ (c₁ c₂ : Fin ctx.r → ctx.bd.V0),
      (∑ i, (c₁ i).1 * (ctx.b i).1 = ∑ i, (c₂ i).1 * (ctx.b i).1) → ∀ i, c₁ i = c₂ i := by
    intro c₁ c₂ heq i
    have hzero : ∑ j, ((⟨(c₁ j).1 - (c₂ j).1, ctx.bd.K0.sub_mem (ctx.bd.hV0_le_K0 (c₁ j).2)
        (ctx.bd.hV0_le_K0 (c₂ j).2)⟩ : ctx.bd.K0).1) * (ctx.b j).1 = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, heq, sub_self]
    have hi := ctx.hb_linIndep _ hzero i
    exact Subtype.ext (sub_eq_zero.mp (congr_arg Subtype.val hi))
  let coordC0 : ctx.C0 → Fin ctx.r → ctx.bd.V0 := fun x => ((ctx.hC0_iff x.1).mp x.2).choose
  have hcoordC0 : ∀ x : ctx.C0, x.1 = ∑ i, (coordC0 x i).1 * (ctx.b i).1 :=
    fun x => ((ctx.hC0_iff x.1).mp x.2).choose_spec
  let eval_fn : ctx.C0 → ctx.bd.Kt :=
    fun x => ∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))
  have heval_eq : ∀ (x : ctx.C0) (c : Fin ctx.r → ctx.bd.V0),
      x.1 = ∑ i, (c i).1 * (ctx.b i).1 →
      eval_fn x = ∑ i, ψ (c i) * algebraMap C ctx.bd.Kt (φ (ctx.b i)) := by
    intro x c hc
    dsimp only [eval_fn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord_uniq (coordC0 x) c ((hcoordC0 x).symm.trans hc) i]
  have heval_Rnorm : ∀ x : ctx.R_norm,
      eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = algebraMap C ctx.bd.Kt (φ x) := by
    intro x
    obtain ⟨c, hc⟩ := ctx.hb_span x
    rw [heval_eq ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ (fun i => ⟨(c i).1, ctx.bd.hAloc_le (c i).2⟩) hc]
    have hx_sum : x = ∑ i, ⟨(c i).1, ctx.hAloc_le_Rnorm (c i).2⟩ * ctx.b i := by
      apply Subtype.ext; change x.1 = (Subalgebra.val ctx.R_norm) (∑ i, _)
      rw [map_sum]; exact hc
    rw [hx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hψ_Aloc (c i), map_mul, map_mul]
  let phiC0 : ctx.C0 →+* ctx.bd.Kt :=
    { toFun := eval_fn
      map_one' := by
        have h1 := heval_Rnorm (1 : ctx.R_norm)
        simpa [map_one] using h1
      map_zero' := by
        rw [heval_eq 0 0 (by simp)]
        simp
      map_add' := fun x y => by
        rw [heval_eq (x + y) (coordC0 x + coordC0 y) (by
          change x.1 + y.1 = ∑ i, ((coordC0 x i).1 + (coordC0 y i).1) * (ctx.b i).1
          rw [hcoordC0 x, hcoordC0 y, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring)]
        dsimp only [eval_fn]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, add_mul]
      map_mul' := fun x y => by
        choose m hm using fun i j : Fin ctx.r => ctx.hb_span (ctx.b i * ctx.b j)
        have hmul_c : (x * y).1 = ∑ k,
            (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ : ctx.bd.V0).1 *
              (ctx.b k).1 := by
          change x.1 * y.1 = _
          rw [hcoordC0 x, hcoordC0 y]
          calc (∑ i, (coordC0 x i).1 * (ctx.b i).1) * (∑ j, (coordC0 y j).1 * (ctx.b j).1)
              = ∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (ctx.b i * ctx.b j).1 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                  change (coordC0 x i).1 * (ctx.b i).1 * ((coordC0 y j).1 * (ctx.b j).1) =
                    (coordC0 x i).1 * (coordC0 y j).1 * ((ctx.b i).1 * (ctx.b j).1); ring
            _ = ∑ i, ∑ j, ∑ k, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1 * (ctx.b k).1 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hm i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ k, (∑ i, ∑ j, (coordC0 x i).1 * (coordC0 y j).1 * (m i j k).1) * (ctx.b k).1 := by
                conv_lhs => enter [2, i]; rw [Finset.sum_comm]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                congr 1; symm
                change (Subalgebra.val ctx.bd.V0) (∑ i, _) = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_sum]; rfl
        rw [heval_eq (x * y) _ hmul_c]
        have hm_phi : ∀ i j : Fin ctx.r,
            algebraMap C ctx.bd.Kt (φ (ctx.b i)) * algebraMap C ctx.bd.Kt (φ (ctx.b j)) =
            ∑ k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
          intro i j
          have hb_eq : ctx.b i * ctx.b j = ∑ k, ⟨(m i j k).1, ctx.hAloc_le_Rnorm (m i j k).2⟩ * ctx.b k := by
            apply Subtype.ext; change (ctx.b i * ctx.b j).1 = (Subalgebra.val ctx.R_norm) (∑ k, _)
            rw [map_sum]; exact hm i j
          rw [← map_mul, ← map_mul, hb_eq, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hψ_Aloc (m i j k), map_mul, map_mul]
        dsimp only [eval_fn]
        calc ∑ k, ψ (∑ i, ∑ j, coordC0 x i * coordC0 y j * ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩) *
              algebraMap C ctx.bd.Kt (φ (ctx.b k))
            = ∑ k, ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by simp only [map_mul]
          _ = ∑ i, ∑ j, ψ (coordC0 x i) * ψ (coordC0 y j) *
                (∑ k, ψ ⟨(m i j k).1, ctx.bd.hAloc_le (m i j k).2⟩ * algebraMap C ctx.bd.Kt (φ (ctx.b k))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i, ∑ j, (ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
                (ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← hm_phi i j]; ring
          _ = (∑ i, ψ (coordC0 x i) * algebraMap C ctx.bd.Kt (φ (ctx.b i))) *
              (∑ j, ψ (coordC0 y j) * algebraMap C ctx.bd.Kt (φ (ctx.b j))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum] }
  let N' : Ideal ctx.C0 := RingHom.ker phiC0
  have hN'_prime : N'.IsPrime := RingHom.ker_isPrime phiC0
  have hN'_inter : N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom = M' := by
    ext x
    change phiC0 ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = 0 ↔ x ∈ M'
    change eval_fn ⟨x.1, ctx.hRnorm_le_C0 x.2⟩ = 0 ↔ x ∈ M'
    rw [heval_Rnorm x, map_eq_zero_iff _ (algebraMap C ctx.bd.Kt).injective, ← hφ_ker]
    rfl
  let : Algebra ctx.C0 ctx.B0 := (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom.toAlgebra
  have hC0_B0_int : Algebra.IsIntegral ctx.C0 ctx.B0 := Algebra.isIntegral_def.mpr fun x => by
    obtain ⟨p, hp_mon, hp_ev⟩ := (ctx.hB0_iff x.1).mp x.2
    refine ⟨p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom, hp_mon.map _, Subtype.ext ?_⟩
    change (Subalgebra.val ctx.B0).toRingHom
      (Polynomial.eval₂ (Subalgebra.inclusion ctx.hC0_le_B0).toRingHom x
        (p.map (Subalgebra.inclusion ctx.hV0_le_C0).toRingHom)) = 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]; exact hp_ev
  have hbot_le : (⊥ : Ideal ctx.B0).under ctx.C0 ≤ N' := by
    intro x hx
    have hx0 : (⟨x.1, ctx.hC0_le_B0 x.2⟩ : ctx.B0) = 0 := Ideal.mem_bot.mp hx
    have hx0' : x = 0 := Subtype.ext (congr_arg (fun z : ctx.B0 => z.1) hx0)
    rw [hx0']; exact N'.zero_mem
  obtain ⟨w', _, hw'_prime, hw'_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral N' (⊥ : Ideal ctx.B0) hbot_le
  have hw'_ne_bot : w' ≠ ⊥ := by
    intro hbot
    have hu_N' : (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩ : ctx.C0) ∈ N' := by
      have : (⟨D.u, ctx.u_mem_Rnorm⟩ : ctx.R_norm) ∈ N'.comap (Subalgebra.inclusion ctx.hRnorm_le_C0).toRingHom :=
        hN'_inter.symm ▸ huR_M'
      exact this
    have hu_w' : (⟨D.u, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 ctx.u_mem_Rnorm)⟩ : ctx.B0) ∈ w' := by
      have : (⟨D.u, ctx.hRnorm_le_C0 ctx.u_mem_Rnorm⟩ : ctx.C0) ∈ w'.under ctx.C0 := hw'_over.symm ▸ hu_N'
      exact this
    rw [hbot, Ideal.mem_bot] at hu_w'
    exact D.u_ne_zero (congr_arg Subtype.val hu_w')
  have hqE_le_w' : ctx.qE ≤ w'.comap (Subalgebra.inclusion ctx.na8E).toRingHom := by
    intro x hx
    have hxM' : (⟨x.1, ctx.hR0_le_Rnorm x.2⟩ : ctx.R_norm) ∈ M' := hqE_le hx
    have hxN' : (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩ : ctx.C0) ∈ N' := by
      rw [← hN'_inter] at hxM'; exact hxM'
    have hx_under : (⟨x.1, ctx.hRnorm_le_C0 (ctx.hR0_le_Rnorm x.2)⟩ : ctx.C0) ∈ w'.under ctx.C0 :=
      hw'_over.symm ▸ hxN'
    exact hx_under
  have hw'_eq_wE : w' = ctx.wE := ctx.unique_B0_ext_eq_E w' hw'_ne_bot hqE_le_w'
  ext x
  have h1 : x ∈ M' ↔ (⟨x.1, ctx.hRnorm_le_C0 x.2⟩ : ctx.C0) ∈ N' := by
    rw [← hN'_inter]; rfl
  have h2 : (⟨x.1, ctx.hRnorm_le_C0 x.2⟩ : ctx.C0) ∈ N' ↔
      (⟨x.1, ctx.hC0_le_B0 (ctx.hRnorm_le_C0 x.2)⟩ : ctx.B0) ∈ w' := by
    rw [← hw'_over]; rfl
  rw [h1, h2, hw'_eq_wE, ctx.hwE_eq, ctx.hM1_eq]
  rfl
theorem O_QE_eq_R1(ctx:BlowupNormContext S E S' H' D):ctx.O_QE=ctx.R1:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:ctx.m0.IsPrime:=ctx.hm0_max.isPrime
 have hlocOQE:IsLocalRing ctx.O_QE:=ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
 have hlocR1:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hlocAloc:IsLocalRing ctx.Aloc:=ctx.hAloc ▸ locSubalgebra_isLocalRing ctx.A0 ctx.m0
 let S_loc:Subalgebra C K:=
  { carrier:={x:K | ∃(a:ctx.R_norm)(t:ctx.R0),t∉ctx.qE∧x=a.1/t.1}
    zero_mem':=⟨0,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    one_mem':=⟨1,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
    add_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     have ht10:t1.1≠0:=fun h0=>ht1 (by rw[show t1=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have ht20:t2.1≠0:=fun h0=>ht2 (by rw[show t2=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     refine⟨a1*⟨t2.1,ctx.hR0_le_Rnorm t2.2⟩+a2*⟨t1.1,ctx.hR0_le_Rnorm t1.2⟩,
      t1*t2,ctx.hqE_max.isPrime.mul_notMem ht1 ht2, ?_⟩
     simp only[Subalgebra.coe_add,Subalgebra.coe_mul];field_simp [ht10,ht20]
    mul_mem':=by
     rintro _ _ ⟨a1,t1,ht1,rfl⟩ ⟨a2,t2,ht2,rfl⟩
     exact⟨a1*a2,t1*t2,ctx.hqE_max.isPrime.mul_notMem ht1 ht2,by simp only[Subalgebra.coe_mul];ring⟩
    algebraMap_mem':=fun c=>⟨algebraMap C ctx.R_norm c,1,
     fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩ }
 have hOQE_le_Sloc:ctx.O_QE≤S_loc:=by
  rintro x hx
  obtain⟨a,t,ht,rfl⟩:=show x∈locSubalgebra ctx.R0 ctx.qE from ctx.hOQE ▸ hx
  exact⟨⟨a.1,ctx.hR0_le_Rnorm a.2⟩,t,ht,rfl⟩
 have hRnorm_le_Sloc:ctx.R_norm≤S_loc:=fun x hx=>
  ⟨⟨x,hx⟩,1,fun h1=>ctx.hqE_max.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),by simp⟩
 have hSloc_le_R1:S_loc≤ctx.R1:=by
  rintro x ⟨a,t,ht,rfl⟩
  have ht_notM1:(⟨t.1,ctx.hR0_le_Rnorm t.2⟩:ctx.R_norm)∉ctx.M1:=fun hm=>
   ht (by rw[ctx.hqE_eq];rw[ctx.hM1_eq] at hm;exact hm)
  exact ctx.hR1 ▸ ⟨a,⟨t.1,ctx.hR0_le_Rnorm t.2⟩,ht_notM1,rfl⟩
 let:Algebra ctx.O_QE S_loc:=(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.toAlgebra
 have hSloc_span:∀x:S_loc, ∃c:Fin ctx.r→ctx.O_QE,
   x= ∑i,c i•(⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc):=by
  rintro ⟨x,a,t,ht,rfl⟩
  obtain⟨ca,hca⟩:=ctx.hb_span a
  refine⟨fun i=>⟨(ca i).1/t.1,by
   rw[div_eq_mul_inv]
   exact ctx.O_QE.mul_mem (ctx.hAloc_le_OQE (ca i).2)
    (show t.1⁻¹∈ctx.O_QE from ctx.hOQE ▸ ⟨1,t,ht,by simp[one_div]⟩)⟩, ?_⟩
  apply Subtype.ext
  change a.1/t.1=(Subalgebra.val S_loc) (∑i,_)
  rw[map_sum,hca,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _=>by
   change (ca i).1*(ctx.b i).1*t.1⁻¹=((ca i).1/t.1)*(ctx.b i).1;ring
 have hSloc_fin:Module.Finite ctx.O_QE S_loc:=
  ⟨⟨Finset.univ.image (fun i:Fin ctx.r=>
   (⟨(ctx.b i).1,hRnorm_le_Sloc (ctx.b i).2⟩:S_loc)),by
    rw[eq_top_iff];intro x _
    obtain⟨c,rfl⟩:=hSloc_span x
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
     (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩⟩
 have hSloc_int_OQE:(Subalgebra.inclusion hOQE_le_Sloc).toRingHom.IsIntegral:=
  fun x=>Algebra.IsIntegral.isIntegral (R:=ctx.O_QE) x
 have hR1_le_Sloc:ctx.R1≤S_loc:=by
  intro x hx
  obtain⟨a,s,hs_notM1,rfl⟩:=show x∈locSubalgebra ctx.R_norm ctx.M1 from ctx.hR1 ▸ hx
  have hs_unit:IsUnit (⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc):=by
   by_contra hnu
   have hne_top:Ideal.span ({(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)}:Set S_loc)≠ ⊤ :=
    fun htop=>hnu (Ideal.span_singleton_eq_top.mp htop)
   obtain⟨Q,hQ_max,hle_Q⟩:=Ideal.exists_le_maximal _ hne_top
   have hs_Q:(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc)∈Q:=hle_Q (Ideal.subset_span rfl)
   let M':Ideal ctx.R_norm:=Q.comap (Subalgebra.inclusion hRnorm_le_Sloc).toRingHom
   have hM'_prime:M'.IsPrime:=Ideal.IsPrime.comap _
   have hQ_OQE_max:(Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom).IsMaximal:=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ hSloc_int_OQE Q
   have hQ_OQE_eq:Q.comap (Subalgebra.inclusion hOQE_le_Sloc).toRingHom=maximalIdeal ctx.O_QE:=
    IsLocalRing.eq_maximalIdeal hQ_OQE_max
   have hM'_Aloc:M'.comap (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom=maximalIdeal ctx.Aloc:=by
    apply le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hinvE:r.1⁻¹∈E.1:=by
      have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE).1=(0:ctx.O_QE).1 from h0) ▸ hu)
      obtain⟨w,hw⟩:=hu
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=r.1:=congr_arg Subtype.val hw
      have hwinv:(w⁻¹:ctx.O_QEˣ).1.1=r.1⁻¹:=by
       apply mul_left_cancel₀ hr0;rw[mul_inv_cancel₀ hr0, ←h2];exact h1
      rw[←hwinv];exact ctx.hOQE_le_E (w⁻¹:ctx.O_QEˣ).1.2
     have hr_mE:(⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩:E.1)∈maximalIdeal E.1:=by
      obtain⟨ra,rs,hrs_not,hr_eq⟩:=show r.1∈locSubalgebra ctx.A0 ctx.m0 from ctx.hAloc ▸ r.2
      have hra_m0:ra∈ctx.m0:=by
       by_contra hra_not
       exact(IsLocalRing.mem_maximalIdeal r).mp hr (isUnit_iff_exists_inv.mpr
        ⟨⟨rs.1/ra.1,ctx.hAloc ▸ ⟨rs,ra,hra_not,rfl⟩⟩,Subtype.ext (by
         have hra0:ra.1≠0:=fun h0=>hra_not (by rw[show ra=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         have hrs0:rs.1≠0:=fun h0=>hrs_not (by rw[show rs=0 from Subtype.ext h0];exact ctx.m0.zero_mem)
         change r.1*(rs.1/ra.1)=1;rw[hr_eq];field_simp [hra0,hrs0])⟩)
      have hra_mE:(⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩:E.1)∈maximalIdeal E.1:=by
       rw[ctx.hm0_eq,Ideal.mem_span_pair] at hra_m0
       obtain⟨p0,q0,hpq0⟩:=hra_m0
       have hu_mE:(⟨D.u,D.u_mem_E⟩:E.1)∈maximalIdeal E.1:=
        ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
       have hv_mE:(⟨D.v,D.v_mem_E⟩:E.1)∈maximalIdeal E.1:=
        ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
       have heq:(⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩:E.1) =
         ⟨p0.1,ctx.hR0_le_E (ctx.hA0_le_R0 p0.2)⟩*⟨D.u,D.u_mem_E⟩ +
         ⟨q0.1,ctx.hR0_le_E (ctx.hA0_le_R0 q0.2)⟩*⟨D.v,D.v_mem_E⟩:=
        Subtype.ext (congr_arg Subtype.val hpq0).symm
       rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
        ((maximalIdeal E.1).mul_mem_left _ hv_mE)
      have hrs_inv:rs.1⁻¹∈E.1:=ctx.hOQE_le_E (ctx.hAloc_le_OQE (ctx.hAloc ▸ ⟨1,rs,hrs_not,by simp[one_div]⟩))
      have hprod:(⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩:E.1) =
        ⟨ra.1,ctx.hR0_le_E (ctx.hA0_le_R0 ra.2)⟩*⟨rs.1⁻¹,hrs_inv⟩:=
       Subtype.ext (by change r.1=ra.1*rs.1⁻¹;rw[hr_eq,div_eq_mul_inv])
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hra_mE
     have hr0:r.1≠0:=fun h0=>not_isUnit_zero (Subtype.ext (show(⟨r.1,ctx.hAloc_le_OQE r.2⟩:ctx.O_QE).1=(0:ctx.O_QE).1 from h0) ▸ hu)
     have h1_mE:(1:E.1)∈maximalIdeal E.1:=by
      have hprod:(1:E.1)=⟨r.1,ctx.hOQE_le_E (ctx.hAloc_le_OQE r.2)⟩*⟨r.1⁻¹,hinvE⟩:=
       Subtype.ext (mul_inv_cancel₀ hr0).symm
      rw[hprod];exact(maximalIdeal E.1).mul_mem_right _ hr_mE
     exact(maximalIdeal.isMaximal E.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mE isUnit_one)
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hAloc_Rnorm_int:(Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom.IsIntegral:=fun y=>by
    obtain⟨p,hp_mon,hp_ev⟩:=(ctx.hRnorm_iff y.1).mp y.2
    refine⟨p,hp_mon,Subtype.ext ?_⟩
    change (Subalgebra.val ctx.R_norm).toRingHom
     (Polynomial.eval₂ (Subalgebra.inclusion ctx.hAloc_le_Rnorm).toRingHom y p)=0
    rw[Polynomial.hom_eval₂];exact hp_ev
   have hM'_max:M'.IsMaximal:=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hAloc_Rnorm_int M'
     (hM'_Aloc ▸ maximalIdeal.isMaximal ctx.Aloc)
   have hqE_le_M':ctx.qE≤M'.comap (Subalgebra.inclusion ctx.hR0_le_Rnorm).toRingHom:=by
    intro r hr
    have hr_mOQE:(⟨r.1,ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE r.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
     rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
     intro hu
     have hu':IsUnit (⟨r.1,le_locSubalgebra ctx.R0 ctx.qE r.2⟩:locSubalgebra ctx.R0 ctx.qE):=
      hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom
     exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE r).mp hr hu'
    rw[←hQ_OQE_eq] at hr_mOQE;exact hr_mOQE
   have hM'_eq:M'=ctx.M1:=unique_maximal_Rnorm_over_qE ctx M' hqE_le_M'
   exact hs_notM1 (hM'_eq ▸ hs_Q)
  have hs0:s.1≠0:=fun h0=>not_isUnit_zero
   (Subtype.ext (show(⟨s.1,hRnorm_le_Sloc s.2⟩:S_loc).1=(0:S_loc).1 from h0) ▸ hs_unit)
  obtain⟨w,hw⟩:=hs_unit
  have hwinv:(w⁻¹:S_locˣ).1.1=s.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=s.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
  rw[div_eq_mul_inv, ←hwinv]
  exact S_loc.mul_mem (hRnorm_le_Sloc a.2) (w⁻¹:S_locˣ).1.2
 have hSloc_eq_R1:S_loc=ctx.R1:=le_antisymm hSloc_le_R1 hR1_le_Sloc
 let:Algebra ctx.O_QE ctx.R1:=(Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom.toAlgebra
 have hR1_fg:(⊤ : Submodule ctx.O_QE ctx.R1).FG:=by
  refine⟨Finset.univ.image (fun i:Fin ctx.r=>(⟨(ctx.b i).1,hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩:ctx.R1)), ?_⟩
  rw[eq_top_iff];intro x _
  obtain⟨c,hc⟩:=hSloc_span ⟨x.1,hSloc_eq_R1.symm ▸ x.2⟩
  have hx_eq:x= ∑i,c i•(⟨(ctx.b i).1,hSloc_le_R1 (hRnorm_le_Sloc (ctx.b i).2)⟩:ctx.R1):=by
   apply Subtype.ext
   have h1:=congr_arg (Subalgebra.val S_loc) hc
   change x.1=(Subalgebra.val ctx.R1) (∑i,_)
   rw[map_sum] at h1 ⊢
   exact h1.trans (Finset.sum_congr rfl fun i _=>rfl)
  rw[hx_eq]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _
   (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 let N:Submodule ctx.O_QE ctx.R1:=Submodule.span ctx.O_QE {(1:ctx.R1)}
 have htop_le:(⊤ : Submodule ctx.O_QE ctx.R1)≤N⊔(maximalIdeal ctx.O_QE)•(⊤ : Submodule ctx.O_QE ctx.R1):=by
  intro x _
  obtain⟨_,hres⟩:=ctx.R1_maximalIdeal_eq_span_uv
  obtain⟨c,hc⟩:=hres x
  rw[Ideal.mem_span_pair] at hc
  obtain⟨p,q,hpq⟩:=hc
  have hu_mOQE:(⟨D.u,ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huR1:IsUnit (⟨D.u,ctx.u_mem_R1⟩:ctx.R1):=hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
   have hu_mR1:(⟨D.u,ctx.u_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert _ _)
   exact(IsLocalRing.mem_maximalIdeal _).mp hu_mR1 huR1
  have hv_mOQE:(⟨D.v,ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hv
   have hvR1:IsUnit (⟨D.v,ctx.v_mem_R1⟩:ctx.R1):=hv.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom
   have hv_mR1:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
    rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   exact(IsLocalRing.mem_maximalIdeal _).mp hv_mR1 hvR1
  have hx_eq:x=(algebraMap C ctx.O_QE c•(1:ctx.R1)) +
    ((⟨D.u,ctx.hAloc_le_OQE ctx.u_mem_Aloc⟩:ctx.O_QE)•p +
     (⟨D.v,ctx.hAloc_le_OQE ctx.v_mem_Aloc⟩:ctx.O_QE)•q):=by
   apply Subtype.ext
   have h1:p.1*D.u+q.1*D.v=x.1-algebraMap C K c:=congr_arg Subtype.val hpq
   change x.1=algebraMap C K c*1+(D.u*p.1+D.v*q.1)
   linear_combination -h1
  rw[hx_eq]
  refine Submodule.add_mem_sup
   (Submodule.smul_mem N _ (Submodule.subset_span rfl))
   (Submodule.add_mem _ (Submodule.smul_mem_smul hu_mOQE Submodule.mem_top)
    (Submodule.smul_mem_smul hv_mOQE Submodule.mem_top))
 have hIjac:maximalIdeal ctx.O_QE≤Ring.jacobson ctx.O_QE:=
  (IsLocalRing.ringJacobson_eq_maximalIdeal (R:=ctx.O_QE)).ge
 have htop_le_N:(⊤ : Submodule ctx.O_QE ctx.R1)≤N:=
  Submodule.le_of_le_smul_of_le_jacobson hR1_fg hIjac htop_le
 apply le_antisymm ctx.hOQE_le_R1
 intro x hx
 have hxN:(⟨x,hx⟩:ctx.R1)∈N:=htop_le_N Submodule.mem_top
 rw[Submodule.mem_span_singleton] at hxN
 obtain⟨r,hr⟩:=hxN
 have hval:r.1=x:=by
  have h1:(r•(1:ctx.R1)).1=x:=congr_arg Subtype.val hr
  change r.1*1=x at h1
  simpa using h1
 exact hval ▸ r.2
lemma O_QE_le_closedPt_on_E(ctx:BlowupNormContext S E S' H' D)
  {P:S.toProjModel.ClosedPt}(hPE:P.onDiv E):
  ctx.O_QE≤P.1:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have hR0_le_P:ctx.R0≤P.1:=by
  rw[ctx.hR0];change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
  rintro _ ⟨α,rfl⟩
  obtain⟨u0,hu0⟩:=D.h_s0_E P hPE
  have hs0_ne0:S'.coords 0/localDivEq S P H'≠0:=
   div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')
  have hu0_inv:(u0⁻¹:P.1ˣ).1.1=(S'.coords 0/localDivEq S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val u0.mul_inv
   have h2:u0.1.1=S'.coords 0/localDivEq S P H':=congr_arg Subtype.val hu0
   apply mul_left_cancel₀ hs0_ne0;rw[mul_inv_cancel₀ hs0_ne0, ←h2];exact h1
  have heq:S'.coords α/S'.coords 0=(S'.coords α/localDivEq S P H')*(u0⁻¹:P.1ˣ).1.1:=by
   rw[hu0_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero 0]
  dsimp only;rw[heq]
  exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem α)) (u0⁻¹:P.1ˣ).1.2
 have hmP_qE:(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom=ctx.qE:=by
  have hle:ctx.qE≤(maximalIdeal P.1).comap (Subalgebra.inclusion hR0_le_P).toRingHom:=by
   intro x hx
   rw[ctx.hqE_eq] at hx
   change (⟨x.1,hR0_le_P x.2⟩:P.1)∈maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have huE:IsUnit (⟨x.1,ctx.hR0_le_E x.2⟩:E.1):=hu.map (Subalgebra.inclusion hPE).toRingHom
   exact(IsLocalRing.mem_maximalIdeal _).mp hx huE
  exact(ctx.hqE_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hle).symm
 rw[ctx.hOQE]
 rintro x ⟨a,s,hs_not,rfl⟩
 have hs_unitP:IsUnit (⟨s.1,hR0_le_P s.2⟩:P.1):=
  IsLocalRing.notMem_maximalIdeal.mp fun hm=>hs_not (hmP_qE ▸ hm)
 have hs0:s.1≠0:=fun h0=>not_isUnit_zero
  (Subtype.ext (show(⟨s.1,hR0_le_P s.2⟩:P.1).1=(0:P.1).1 from h0) ▸ hs_unitP)
 obtain⟨w,hw⟩:=hs_unitP
 have hwinv:(w⁻¹:P.1ˣ).1.1=s.1⁻¹:=by
  have h1:=congr_arg Subtype.val w.mul_inv
  have h2:w.1.1=s.1:=congr_arg Subtype.val hw
  apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
 rw[div_eq_mul_inv, ←hwinv]
 exact P.1.mul_mem (hR0_le_P a.2) (w⁻¹:P.1ˣ).1.2
theorem exists_primeDiv_u_simple(_ctx:BlowupNormContext S E S' H' D):
  ∃C_u:S.toProjModel.PrimeDiv,
   C_u≠E∧D.P_u.onDiv C_u ∧
   S.ordVal C_u D.u=1∧S.ordVal C_u D.v=0 ∧
   ∀D':S.toProjModel.PrimeDiv,D'≠E→D'≠C_u →
    (∃P:S.toProjModel.ClosedPt,P.onDiv D'∧P.onDiv E) →
    S.ordVal D' D.u=0:=by
 have ha_rel:∀(P:S.toProjModel.ClosedPt) (hPE:P.onDiv E),
   let a_P:P.1:=⟨S'.coords 1/(localDivEq S P H'*(localEq S P E).1),D.h_s1_mem P hPE⟩
   a_P≠0∧S.ordVal E a_P.1=0 ∧
    ∀D':S.toProjModel.PrimeDiv,D'≠E→ P.onDiv D'→ S.ordVal D' D.u=S.ordVal D' a_P.1:=by
  intro P hPE a_P
  have ha0:a_P≠0:=fun h0=>
   div_ne_zero (S'.coords_ne_zero 1)
    (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
    (congr_arg Subtype.val h0)
  have hord_aE:S.ordVal E a_P.1=0:=by
   have h1:=D.h1_ordE
   have hlocH:=ordVal_localDivEq S P H' E hPE
   have hlocE:=ordVal_localEq_self S P E hPE
   change S.ordVal E (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))=0
   rw[ordVal_div S E (S'.coords_ne_zero 1)
    (mul_ne_zero (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E))),
    ordVal_mul S E (localDivEq_ne_zero S P H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
    hlocH,hlocE,h1];omega
  refine⟨ha0,hord_aE,fun D' hD'E hPD'=> ?_⟩
  obtain⟨u0,hu0⟩:=D.h_s0_E P hPE
  have hu0_ord:S.ordVal D' (S'.coords 0/localDivEq S P H')=0:=by
   have huD:IsUnit (⟨u0.1.1,hPD' u0.1.2⟩:D'.1):=u0.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 0/localDivEq S P H'=u0.1.1:=(congr_arg Subtype.val hu0).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr u0.ne_zero)).mpr ⟨hPD' u0.1.2,huD⟩
  have hlocE_ord:S.ordVal D' (localEq S P E).1=0:=ordVal_localEq_ne S P hPD' hD'E.symm
  have hdu_eq:D.u=a_P.1*(localEq S P E).1/(S'.coords 0/localDivEq S P H'):=by
   change S'.coords 1/S'.coords 0 =
    (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))*(localEq S P E).1 /
     (S'.coords 0/localDivEq S P H')
   field_simp [S'.coords_ne_zero 0,localDivEq_ne_zero S P H',localEq_val_ne_zero S P E]
  rw[hdu_eq,ordVal_div S D'
   (mul_ne_zero (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)))
   (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S P H')),
   ordVal_mul S D' (Subtype.coe_ne_coe.mpr ha0) (Subtype.coe_ne_coe.mpr (localEq_ne_zero S P E)),
   hlocE_ord,hu0_ord,add_zero,sub_zero]
 let aPu:D.P_u.1:=⟨S'.coords 1/(localDivEq S D.P_u H'*(localEq S D.P_u E).1),D.h_s1_mem D.P_u D.hPuE⟩
 obtain⟨haPu0,haPu_ordE,haPu_D⟩:=ha_rel D.P_u D.hPuE
 let T:Finset S.toProjModel.PrimeDiv:=
  ((S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).toFinset).filter fun D'=>D.P_u.onDiv D'
 have hsum1: ∑D'∈T,S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=1:=by
  have h1:=SurfaceInter7000.localInterLength_eq_sum_ordVal S D.P_u E D.hPuE haPu0 haPu_ordE T
   (fun D' hPD' hord=>Finset.mem_filter.mpr
    ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hord,hPD'⟩)
  rw[D.h_s1_Pu] at h1
  exact h1.symm
 have hterm_nn:∀D'∈T,0≤S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ):=fun D' hD'=>by
  have hPD':D.P_u.onDiv D':=(Finset.mem_filter.mp hD').2
  have hord_nn:0≤S.ordVal D' aPu.1:=
   (dvrOrd_nonneg_iff D'.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hPD' aPu.2)
  exact mul_nonneg hord_nn (Nat.cast_nonneg _)
 have hex_pos:∃C_u∈T,0<S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ):=by
  by_contra hall;push Not at hall
  have h0: ∑D'∈T,S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=0:=
   Finset.sum_eq_zero fun D' hD'=>le_antisymm (hall D' hD') (hterm_nn D' hD')
  omega
 obtain⟨C_u,hCu_T,hCu_pos⟩:=hex_pos
 have hCu_Pu:D.P_u.onDiv C_u:=(Finset.mem_filter.mp hCu_T).2
 have hCu_ne_E:C_u≠E:=fun hEq=>by
  rw[hEq,haPu_ordE,zero_mul] at hCu_pos;omega
 have hCu_term_le1:S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)≤1:=by
  rw[←hsum1]
  exact Finset.single_le_sum hterm_nn hCu_T
 have hCu_term_eq1:S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)=1:=by omega
 have hCu_ord_pos:0<S.ordVal C_u aPu.1:=by
  have h1:0≤S.ordVal C_u aPu.1:=
   (dvrOrd_nonneg_iff C_u.1 (Subtype.coe_ne_coe.mpr haPu0)).mpr (hCu_Pu aPu.2)
  by_contra hle;have h0:S.ordVal C_u aPu.1=0:=by omega
  rw[h0,zero_mul] at hCu_term_eq1;omega
 have hCu_inter_pos:0<localInter S D.P_u C_u E:=
  (localInter_pos_iff S D.P_u hCu_ne_E).mpr ⟨hCu_Pu,D.hPuE⟩
 have hCu_ord_a:S.ordVal C_u aPu.1=1:=by nlinarith
 have hCu_ord_u:S.ordVal C_u D.u=1:=by rw[haPu_D C_u hCu_ne_E hCu_Pu,hCu_ord_a]
 have hCu_ord_v:S.ordVal C_u D.v=0:=by
  have hunit2:=D.h_s2_Pu
  have hunit0:=D.h_s0_E D.P_u D.hPuE
  obtain⟨w2,hw2⟩:=hunit2
  obtain⟨w0,hw0⟩:=hunit0
  have hw2_ord:S.ordVal C_u (S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1))=0:=by
   have huD:IsUnit (⟨w2.1.1,hCu_Pu w2.1.2⟩:C_u.1):=w2.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)=w2.1.1:=
    (congr_arg Subtype.val hw2).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w2.ne_zero)).mpr ⟨hCu_Pu w2.1.2,huD⟩
  have hw0_ord:S.ordVal C_u (S'.coords 0/localDivEq S D.P_u H')=0:=by
   have huD:IsUnit (⟨w0.1.1,hCu_Pu w0.1.2⟩:C_u.1):=w0.isUnit.map (Subalgebra.inclusion hCu_Pu).toRingHom
   have hval:S'.coords 0/localDivEq S D.P_u H'=w0.1.1:=(congr_arg Subtype.val hw0).symm
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit C_u.1 (Subtype.coe_ne_coe.mpr w0.ne_zero)).mpr ⟨hCu_Pu w0.1.2,huD⟩
  have hlocE_ord:S.ordVal C_u (localEq S D.P_u E).1=0:=ordVal_localEq_ne S D.P_u hCu_Pu hCu_ne_E.symm
  have hdv_eq:D.v=(S'.coords 2/(localDivEq S D.P_u H'*(localEq S D.P_u E).1)) *
    (localEq S D.P_u E).1/(S'.coords 0/localDivEq S D.P_u H'):=by
   change S'.coords 2/S'.coords 0=_
   field_simp [S'.coords_ne_zero 0,localDivEq_ne_zero S D.P_u H',
    localEq_val_ne_zero S D.P_u E]
  rw[hdv_eq,ordVal_div S C_u
   (mul_ne_zero (div_ne_zero (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)))
   (div_ne_zero (S'.coords_ne_zero 0) (localDivEq_ne_zero S D.P_u H')),
   ordVal_mul S C_u (div_ne_zero (S'.coords_ne_zero 2)
     (mul_ne_zero (localDivEq_ne_zero S D.P_u H') (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E))))
    (Subtype.coe_ne_coe.mpr (localEq_ne_zero S D.P_u E)),
   hw2_ord,hlocE_ord,hw0_ord,add_zero,sub_zero]
 refine⟨C_u,hCu_ne_E,hCu_Pu,hCu_ord_u,hCu_ord_v,fun D' hD'E hD'Cu ⟨P,hPD',hPE⟩=> ?_⟩
 by_cases hPu:P=D.P_u
 · subst hPu
   rw[haPu_D D' hD'E hPD']
   by_cases hD'T:D'∈T
   · have hsum_rest:S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ) +
       S.ordVal C_u aPu.1*(localInter S D.P_u C_u E:ℤ)≤1:=by
      rw[←hsum1]
      have hpair:({D',C_u}:Finset S.toProjModel.PrimeDiv)⊆T:=by
       intro X hX;rcases Finset.mem_insert.mp hX with rfl | hX
       · exact hD'T
       · rw[Finset.mem_singleton.mp hX];exact hCu_T
      have hle:=Finset.sum_le_sum_of_subset_of_nonneg hpair (fun X hXT _=>hterm_nn X hXT)
      rw[Finset.sum_pair hD'Cu] at hle;exact hle
     have hD'_nn:0≤S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ):=hterm_nn D' hD'T
     have hD'_zero:S.ordVal D' aPu.1*(localInter S D.P_u D' E:ℤ)=0:=by omega
     have hposI:(0:ℤ)<(localInter S D.P_u D' E:ℤ):=
      Nat.cast_pos.mpr ((localInter_pos_iff S D.P_u hD'E).mpr ⟨hPD',D.hPuE⟩)
     exact(mul_eq_zero.mp hD'_zero).resolve_right (ne_of_gt hposI)
   · by_contra hne0
     exact hD'T (Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support (Subtype.coe_ne_coe.mpr haPu0)).mem_toFinset.mpr hne0,hPD'⟩)
 · obtain⟨haP0,_,haP_D⟩:=ha_rel P hPE
   rw[haP_D D' hD'E hPD']
   obtain⟨w,hw⟩:=D.h_s1_E P hPE hPu
   have huD:IsUnit (⟨w.1.1,hPD' w.1.2⟩:D'.1):=w.isUnit.map (Subalgebra.inclusion hPD').toRingHom
   have hval:S'.coords 1/(localDivEq S P H'*(localEq S P E).1)=w.1.1:=
    (congr_arg Subtype.val hw).symm
   change S.ordVal D' (S'.coords 1/(localDivEq S P H'*(localEq S P E).1))=0
   rw[hval]
   exact(dvrOrd_eq_zero_iff_unit D'.1 (Subtype.coe_ne_coe.mpr w.ne_zero)).mpr ⟨hPD' w.1.2,huD⟩
lemma height_one_lt_maximalIdeal_R1(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  have:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
  p< maximalIdeal ctx.R1:=by
 intro hlocR1
 obtain⟨C_u,_,hPu_Cu,hord_u,hord_v,_⟩:=exists_primeDiv_u_simple ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans (O_QE_eq_R1 ctx).symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _
 have hpu_ne_bot:p_u≠ ⊥ := fun hbot=>by
  have hu_pu:(⟨D.u,ctx.u_mem_R1⟩:ctx.R1)∈p_u:=
   ((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega)).2
  rw[hbot,Ideal.mem_bot] at hu_pu
  exact D.u_ne_zero (congr_arg Subtype.val hu_pu)
 have hv_not_pu:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∉p_u:=by
  intro hv_pu
  have hpos:0<dvrOrd C_u.1 D.v:=
   (dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1,hv_pu⟩
  change 0<S.ordVal C_u D.v at hpos;omega
 have hv_max:(⟨D.v,ctx.v_mem_R1⟩:ctx.R1)∈maximalIdeal ctx.R1:=by
  rw[ctx.R1_maximalIdeal_eq_span_uv.1];exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
 have hpu_lt_max:p_u< maximalIdeal ctx.R1:=
  lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hpu_prime.ne_top) fun hEq=>hv_not_pu (hEq ▸ hv_max)
 have hmax_ht_ge2:(2:ℕ∞)≤(maximalIdeal ctx.R1).height:=by
  have hbot_lt:(⊥ : Ideal ctx.R1)<p_u:=bot_lt_iff_ne_bot.mpr hpu_ne_bot
  have h1:(1:ℕ∞)≤p_u.height:=by
   have h0:=Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
   exact le_trans (by simp) h0
  exact le_trans (add_le_add h1 (le_refl (1:ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hpu_lt_max)
 refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp_prime.ne_top) fun hEq=> ?_
 rw[hEq] at hp_ht
 rw[hp_ht] at hmax_ht_ge2
 exact absurd hmax_ht_ge2 (by decide)
private lemma hR1_isIntegrallyClosed(ctx:BlowupNormContext S E S' H' D):
  IsIntegrallyClosed ctx.R1:=by
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsIntegrallyClosed ctx.R_norm:=ctx.hRnorm_ic
 let L1:Subalgebra C K:=locSubalgebra ctx.R_norm ctx.M1
 let:Algebra ctx.R_norm L1:=(Subalgebra.inclusion (le_locSubalgebra ctx.R_norm ctx.M1)).toRingHom.toAlgebra
 have:IsLocalization.AtPrime L1 ctx.M1:=locSubalgebra_isLocalization ctx.R_norm ctx.M1
 have hL1_ic:IsIntegrallyClosed L1:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.R_norm) (S:=L1)
   ctx.M1.primeCompl ctx.M1.primeCompl_le_nonZeroDivisors
 exact ctx.hR1.symm ▸ hL1_ic
private lemma locSubalgebra_R1_height_one_isDVR(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  IsDiscreteValuationRing (locSubalgebra ctx.R1 p) ∧
   IsFractionRing (locSubalgebra ctx.R1 p) K:=by
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.affineChart_isFractionRing 0
  have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
  have:IsFractionRing ctx.O_QE K:=ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
  exact(O_QE_eq_R1 ctx) ▸ this
 let O_p:Subalgebra C K:=locSubalgebra ctx.R1 p
 have hOp_local:IsLocalRing O_p:=locSubalgebra_isLocalRing ctx.R1 p
 have hOp_noeth:IsNoetherianRing O_p:=locSubalgebra_isNoetherianRing ctx.R1 p
 have hOp_frac:IsFractionRing O_p K:=locSubalgebra_isFractionRing ctx.R1 p
 let:Algebra ctx.R1 O_p:=(Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom.toAlgebra
 have hOp_isLoc:IsLocalization.AtPrime O_p p:=locSubalgebra_isLocalization ctx.R1 p
 have hOp_ic:IsIntegrallyClosed O_p:=
  isIntegrallyClosed_of_isLocalization (R:=ctx.R1) (S:=O_p) p.primeCompl p.primeCompl_le_nonZeroDivisors
 have hp_ne_bot:p≠ ⊥ := fun hbot=>by
  rw[hbot,Ideal.height_eq_zero_iff.mpr ⟨⟨Ideal.isPrime_bot,le_rfl⟩,fun _ _ _=>bot_le⟩] at hp_ht
  exact zero_ne_one hp_ht
 have hmax_ne_bot:maximalIdeal O_p≠ ⊥ := fun hbot=>by
  obtain⟨a,ha_p,ha0⟩:∃a∈p,a≠0:=by
   by_contra h;push Not at h
   exact hp_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  have ha_max:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈maximalIdeal O_p:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p a).mp ha_p
  rw[hbot,Ideal.mem_bot] at ha_max
  exact ha0 (Subtype.ext (congr_arg (fun z:O_p=>z.1) ha_max))
 have hnot_field:¬ IsField O_p:=fun hf=>
  hmax_ne_bot (IsLocalRing.isField_iff_maximalIdeal_eq.mp hf)
 have huniq_prime:∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime:=by
  refine⟨maximalIdeal O_p,⟨hmax_ne_bot,(maximalIdeal.isMaximal O_p).isPrime⟩, ?_⟩
  rintro q ⟨hq_ne_bot,hq_prime⟩
  let q':Ideal ctx.R1:=q.comap (Subalgebra.inclusion (le_locSubalgebra ctx.R1 p)).toRingHom
  have hq'_prime:q'.IsPrime:=Ideal.IsPrime.comap _
  have hq'_le_p:q'≤p:=fun x hx=>by
   by_contra hx_not
   have hu:IsUnit (⟨x.1,le_locSubalgebra ctx.R1 p x.2⟩:O_p):=
    not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p x).not.mp hx_not)
   exact hq_prime.ne_top (Ideal.eq_top_of_isUnit_mem q hx hu)
  have hq'_ne_bot:q'≠ ⊥ := fun hbot=>by
   obtain⟨y,hy_q,hy0⟩:∃y∈q,y≠0:=by
    by_contra h;push Not at h
    exact hq_ne_bot (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
   obtain⟨a,s,hs,hy_eq⟩:=y.2
   have ha_q':a∈q':=by
    have hprod:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p) =
      y*⟨s.1,le_locSubalgebra ctx.R1 p s.2⟩:=Subtype.ext (by
     have hs0:s.1≠0:=fun h0=>hs (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
     change a.1=y.1*s.1;rw[hy_eq,div_mul_cancel₀ _ hs0])
    change (⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈q
    rw[hprod];exact q.mul_mem_right _ hy_q
   rw[hbot,Ideal.mem_bot] at ha_q'
   exact hy0 (Subtype.ext (by change y.1=0;rw[hy_eq,show a.1=0 from congr_arg Subtype.val ha_q',zero_div]))
  have hq'_eq_p:q'=p:=by
   by_contra hne
   have hlt:q'<p:=lt_of_le_of_ne hq'_le_p hne
   have hbot_lt:(⊥ : Ideal ctx.R1)<q':=bot_lt_iff_ne_bot.mpr hq'_ne_bot
   have h1:(1:ℕ∞)≤q'.height:=le_trans (by simp) (Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt)
   have h2:(2:ℕ∞)≤p.height:=le_trans (add_le_add h1 (le_refl (1:ℕ∞))) (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
   rw[hp_ht] at h2;exact absurd h2 (by decide)
  apply le_antisymm (IsLocalRing.le_maximalIdeal hq_prime.ne_top)
  intro y hy
  obtain⟨a,s,ha_p,hs_not,hy_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff ctx.R1 p y).mp hy
  have ha_q:(⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩:O_p)∈q:=by
   change a∈q';rw[hq'_eq_p];exact ha_p
  have hs_inv:(⟨s.1⁻¹,⟨1,s,hs_not,by simp[one_div]⟩⟩:O_p) *
    ⟨a.1,le_locSubalgebra ctx.R1 p a.2⟩=y:=Subtype.ext (by
   change s.1⁻¹*a.1=y.1;rw[hy_eq,div_eq_inv_mul])
  rw[←hs_inv];exact q.mul_mem_left _ ha_q
 exact⟨((IsDiscreteValuationRing.TFAE O_p hnot_field).out 4 1).mp
  (show IsIntegrallyClosed O_p∧ ∃! q:Ideal O_p,q≠ ⊥ ∧ q.IsPrime from ⟨hOp_ic,huniq_prime⟩),hOp_frac⟩
theorem height_one_prime_of_R1_is_primeDiv_meeting_E(ctx:BlowupNormContext S E S' H' D)
  (p:Ideal ctx.R1) [hp_prime:p.IsPrime](hp_ht:p.height=1):
  ∃D_p:S.toProjModel.PrimeDiv,
   D_p≠E ∧
   locSubalgebra ctx.R1 p=D_p.1 ∧
   ∃P:S.toProjModel.ClosedPt,P.onDiv D_p∧P.onDiv E:=by
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have hlocR1:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hlocOQE:IsLocalRing ctx.O_QE:=ctx.hOQE ▸ locSubalgebra_isLocalRing ctx.R0 ctx.qE
 have hp_lt_max:p< maximalIdeal ctx.R1:=height_one_lt_maximalIdeal_R1 ctx p hp_ht
 let O_p:Subalgebra C K:=locSubalgebra ctx.R1 p
 have hOp_local:IsLocalRing O_p:=locSubalgebra_isLocalRing ctx.R1 p
 obtain⟨hOp_dvr,hOp_frac⟩:=locSubalgebra_R1_height_one_isDVR ctx p hp_ht
 have hR0_le_OQE:ctx.R0≤ctx.O_QE:=ctx.hOQE ▸ le_locSubalgebra ctx.R0 ctx.qE
 have hR0_le_R1:ctx.R0≤ctx.R1:=le_trans hR0_le_OQE ctx.hOQE_le_R1
 have hR0_le_Op:ctx.R0≤O_p:=le_trans hR0_le_R1 (le_locSubalgebra ctx.R1 p)
 let p0:Ideal ctx.R0:=(maximalIdeal O_p).comap (Subalgebra.inclusion hR0_le_Op).toRingHom
 have hp0_prime:p0.IsPrime:=Ideal.IsPrime.comap _
 have hp0_not_max:¬ p0.IsMaximal:=by
  have hp0_le_qE:p0≤ctx.qE:=by
   intro x hx
   have hx_p:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈p:=
    (mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp hx)
   have hx_mR1:(⟨x.1,hR0_le_R1 x.2⟩:ctx.R1)∈maximalIdeal ctx.R1:=hp_lt_max.le hx_p
   have hx_mOQE:(⟨x.1,hR0_le_OQE x.2⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    exact(IsLocalRing.mem_maximalIdeal _).mp hx_mR1 (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE x).mpr
    (fun hu=>(IsLocalRing.mem_maximalIdeal _).mp hx_mOQE
     (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE.symm).toRingHom))
  intro hmax
  have hp0_eq_qE:p0=ctx.qE:=hmax.eq_of_le ctx.hqE_max.ne_top hp0_le_qE
  apply hp_lt_max.not_ge
  intro y hy
  have hyOQE:y.1∈locSubalgebra ctx.R0 ctx.qE:=ctx.hOQE ▸ ((O_QE_eq_R1 ctx).symm ▸ y.2)
  obtain⟨a,s,hs_not,hy_eq⟩:=hyOQE
  have ha_qE:a∈ctx.qE:=by
   by_contra ha_not
   have hy_unit:IsUnit y:=isUnit_iff_exists_inv.mpr
    ⟨⟨s.1/a.1,(O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨s,a,ha_not,rfl⟩)⟩,Subtype.ext (by
     have ha0:a.1≠0:=fun h0=>ha_not (by rw[show a=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact ctx.qE.zero_mem)
     change y.1*(s.1/a.1)=1;rw[hy_eq];field_simp [ha0,hs0])⟩
   exact(IsLocalRing.mem_maximalIdeal y).mp hy hy_unit
  have ha_p:(⟨a.1,hR0_le_R1 a.2⟩:ctx.R1)∈p:=by
   have ha_p0:a∈p0:=hp0_eq_qE.symm ▸ ha_qE
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p _).mpr ((IsLocalRing.mem_maximalIdeal _).mp ha_p0)
  have hprod:y=⟨s.1⁻¹,(O_QE_eq_R1 ctx) ▸ (ctx.hOQE ▸ ⟨1,s,hs_not,by simp[one_div]⟩)⟩ *
    ⟨a.1,hR0_le_R1 a.2⟩:=Subtype.ext (by change y.1=s.1⁻¹*a.1;rw[hy_eq,div_eq_inv_mul])
  rw[hprod];exact p.mul_mem_left _ ha_p
 have hDp_ex:∃D_p:S.toProjModel.PrimeDiv,O_p=D_p.1:=by
  rcases S.toProjModel.exists_unique_center_of_dvr O_p with ⟨P,hdomP⟩ | ⟨D_p,hdomD⟩
  · exfalso
    have hchart_ex:∃α:Fin (S'.numCoords+1),S'.affineChart α≤P.1:=by
     by_cases hPE:P.onDiv E
     · exact⟨0,ctx.hR0 ▸ le_trans hR0_le_OQE (O_QE_le_closedPt_on_E ctx hPE)⟩
     · obtain⟨α,_,huα⟩:=D.h_bpf_off_E P hPE
       obtain⟨uα,huα_eq⟩:=huα
       refine⟨α, ?_⟩
       change Algebra.adjoin C _≤P.1;rw[Algebra.adjoin_le_iff]
       rintro _ ⟨β,rfl⟩
       have hsα0:S'.coords α/localDivEq S P H'≠0:=
        div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
       have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/localDivEq S P H')⁻¹:=by
        have h1:=congr_arg Subtype.val uα.mul_inv
        have h2:uα.1.1=S'.coords α/localDivEq S P H':=congr_arg Subtype.val huα_eq
        apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
       have heq:S'.coords β/S'.coords α=(S'.coords β/localDivEq S P H')*(uα⁻¹:P.1ˣ).1.1:=by
        rw[huα_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero α]
       dsimp only;rw[heq]
       exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem β)) (uα⁻¹:P.1ˣ).1.2
    obtain⟨α,hAα_le_P⟩:=hchart_ex
    have hAα_le_Op:S'.affineChart α≤O_p:=le_trans hAα_le_P hdomP.1
    let mPα:Ideal (S'.affineChart α):=(maximalIdeal P.1).comap (Subalgebra.inclusion hAα_le_P).toRingHom
    have hmPα_max:mPα.IsMaximal:=by
     let evα:S'.affineChart α →+* C:=P.ev.toRingHom.comp (Subalgebra.inclusion hAα_le_P).toRingHom
     have hker:RingHom.ker evα=mPα:=by
      ext x;exact P.ev_eq_zero_iff ⟨x.1,hAα_le_P x.2⟩
     have hsurj:Function.Surjective evα:=fun c=>⟨algebraMap C _ c,by
      change P.ev (algebraMap C P.1 c)=c;exact P.ev_algebraMap c⟩
     rw[←hker];exact RingHom.ker_isMaximal_of_surjective evα hsurj
    let pα:Ideal (S'.affineChart α):=(maximalIdeal O_p).comap (Subalgebra.inclusion hAα_le_Op).toRingHom
    have hpα_prime:pα.IsPrime:=Ideal.IsPrime.comap _
    have hpα_eq_mPα:pα=mPα:=
     (hmPα_max.eq_of_le hpα_prime.ne_top fun x hx=>hdomP.2 ⟨x.1,hAα_le_P x.2⟩ hx).symm
    have hpα_max:pα.IsMaximal:=hpα_eq_mPα ▸ hmPα_max
    have hA0_le_Op:S'.affineChart 0≤O_p:=ctx.hR0 ▸ hR0_le_Op
    let p0':Ideal (S'.affineChart 0):=(maximalIdeal O_p).comap (Subalgebra.inclusion hA0_le_Op).toRingHom
    have hp0'_prime:p0'.IsPrime:=Ideal.IsPrime.comap _
    have hnot_p0':(⟨S'.coords α/S'.coords 0,S'.ratio_mem_affineChart α 0⟩:S'.affineChart 0)∉p0':=by
     intro hmem
     have h1_mOp:(1:O_p)∈maximalIdeal O_p:=by
      have hprod:(1:O_p) =
        ⟨S'.coords α/S'.coords 0,hA0_le_Op (S'.ratio_mem_affineChart α 0)⟩ *
        ⟨S'.coords 0/S'.coords α,hAα_le_Op (S'.ratio_mem_affineChart 0 α)⟩:=Subtype.ext (by
       change (1:K)=(S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)
       field_simp [S'.coords_ne_zero α,S'.coords_ne_zero 0])
      rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ hmem
     exact(maximalIdeal.isMaximal O_p).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mOp isUnit_one)
    obtain⟨hle',_,heq_loc⟩:=S'.locSubalgebra_affineChart_eq_of_mem 0 α p0' hnot_p0'
    have hp0'_loc_le_Op:locSubalgebra (S'.affineChart 0) p0'≤O_p:=by
     rintro x ⟨a,s,hs,rfl⟩
     have hs_u:IsUnit (⟨s.1,hA0_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hA0_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     rw[div_eq_mul_inv, ←hwinv]
     exact O_p.mul_mem (hA0_le_Op a.2) (w⁻¹:O_pˣ).1.2
    have:IsLocalRing (locSubalgebra (S'.affineChart 0) p0'):=locSubalgebra_isLocalRing _ p0'
    have:IsLocalRing (locSubalgebra (S'.affineChart α) pα):=locSubalgebra_isLocalRing _ pα
    have hdom0:ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart 0) p0') O_p:=by
     refine⟨hp0'_loc_le_Op,fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hx_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff _ p0' x).mp hx
     have hs_u:IsUnit (⟨s.1,hA0_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hA0_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     have hprod:(⟨x.1,hp0'_loc_le_Op x.2⟩:O_p)=⟨a.1,hA0_le_Op a.2⟩*(w⁻¹:O_pˣ).1:=
      Subtype.ext (by change x.1=a.1*(w⁻¹:O_pˣ).1.1;rw[hx_eq,hwinv,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ ha
    have hdomα:ProjModel.IsDominatedBy (locSubalgebra (S'.affineChart α) pα) O_p:=by
     have hleα:locSubalgebra (S'.affineChart α) pα≤O_p:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hs_u:IsUnit (⟨s.1,hAα_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
      have hs0:s.1≠0:=fun h0=>not_isUnit_zero
       (Subtype.ext (show(⟨s.1,hAα_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
      obtain⟨w,hw⟩:=hs_u
      have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
       have h1:=congr_arg Subtype.val w.mul_inv
       have h2:w.1.1=s.1:=congr_arg Subtype.val hw
       apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
      rw[div_eq_mul_inv, ←hwinv]
      exact O_p.mul_mem (hAα_le_Op a.2) (w⁻¹:O_pˣ).1.2
     refine⟨hleα,fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hx_eq⟩:=(mem_maximalIdeal_locSubalgebra_iff _ pα x).mp hx
     have hs_u:IsUnit (⟨s.1,hAα_le_Op s.2⟩:O_p):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hs0:s.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨s.1,hAα_le_Op s.2⟩:O_p).1=(0:O_p).1 from h0) ▸ hs_u)
     obtain⟨w,hw⟩:=hs_u
     have hwinv:(w⁻¹:O_pˣ).1.1=s.1⁻¹:=by
      have h1:=congr_arg Subtype.val w.mul_inv
      have h2:w.1.1=s.1:=congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0, ←h2];exact h1
     have hprod:(⟨x.1,hleα x.2⟩:O_p)=⟨a.1,hAα_le_Op a.2⟩*(w⁻¹:O_pˣ).1:=
      Subtype.ext (by change x.1=a.1*(w⁻¹:O_pˣ).1.1;rw[hx_eq,hwinv,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal O_p).mul_mem_right _ ha
    have hloc_eq:locSubalgebra (S'.affineChart 0) p0'=locSubalgebra (S'.affineChart α) pα:=
     S'.center_unique_of_dominated O_p 0 α p0' pα hdom0 hdomα
    have:Algebra.FiniteType C (S'.affineChart 0):=S'.affineChart_finiteType 0
    have:Algebra.FiniteType C (S'.affineChart α):=S'.affineChart_finiteType α
    have hsurjα:=(ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart α) pα).mp hpα_max
    have hp0'_max:p0'.IsMaximal:=by
     rw[ProjModel.isMaximal_iff_residueField_surjective (S'.affineChart 0) p0']
     let eO:=Subalgebra.equivOfEq _ _ hloc_eq
     let eRes:=IsLocalRing.ResidueField.mapEquiv eO.toRingEquiv
     intro y
     obtain⟨c,hc⟩:=hsurjα (eRes y)
     refine⟨c,eRes.injective ?_⟩
     rw[←hc]
     exact residueField_mapEquiv_algebraMap eO c
    have hp0_max:p0.IsMaximal:=by
     let eR0:=Subalgebra.equivOfEq _ _ ctx.hR0
     have heq_p:p0=p0'.comap eR0.toRingHom:=by ext x;rfl
     rw[heq_p]
     exact Ideal.comap_isMaximal_of_surjective eR0.toRingHom eR0.surjective
    exact hp0_not_max hp0_max
  · exact⟨D_p,(eq_of_dvr_le_dvr_local hdomD).symm⟩
 obtain⟨D_p,hOp_eq_Dp⟩:=hDp_ex
 have hDp_ne_E:D_p≠E:=by
  intro hEq
  have hOp_eq_E:O_p=E.1:=hOp_eq_Dp.trans (congr_arg Subtype.val hEq)
  apply hp_lt_max.not_ge
  intro y hy
  have hy_mE:(⟨y.1,ctx.hR1_le_E y.2⟩:E.1)∈maximalIdeal E.1:=by
   have hy_uv:y∈Ideal.span ({⟨D.u,ctx.u_mem_R1⟩,⟨D.v,ctx.v_mem_R1⟩}:Set ctx.R1):=
    ctx.R1_maximalIdeal_eq_span_uv.1 ▸ hy
   rw[Ideal.mem_span_pair] at hy_uv
   obtain⟨a,b,hab⟩:=hy_uv
   have hu_mE:(⟨D.u,D.u_mem_E⟩:E.1)∈maximalIdeal E.1:=
    ((dvrOrd_pos_iff E.1 D.u_ne_zero).mp (by rw[show dvrOrd E.1 D.u=1 from D.ordVal_u];omega)).2
   have hv_mE:(⟨D.v,D.v_mem_E⟩:E.1)∈maximalIdeal E.1:=
    ((dvrOrd_pos_iff E.1 D.v_ne_zero).mp (by rw[show dvrOrd E.1 D.v=1 from D.ordVal_v];omega)).2
   have heq:(⟨y.1,ctx.hR1_le_E y.2⟩:E.1) =
     ⟨a.1,ctx.hR1_le_E a.2⟩*⟨D.u,D.u_mem_E⟩+⟨b.1,ctx.hR1_le_E b.2⟩*⟨D.v,D.v_mem_E⟩:=
    Subtype.ext (congr_arg Subtype.val hab).symm
   rw[heq];exact(maximalIdeal E.1).add_mem ((maximalIdeal E.1).mul_mem_left _ hu_mE)
    ((maximalIdeal E.1).mul_mem_left _ hv_mE)
  exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p y).mpr fun hu=>
   (IsLocalRing.mem_maximalIdeal _).mp hy_mE (hu.map (Subalgebra.equivOfEq _ _ hOp_eq_E).toRingHom)
 have hOQE_le_Dp:ctx.O_QE≤D_p.1:=
  hOp_eq_Dp ▸ le_trans ctx.hOQE_le_R1 (le_locSubalgebra ctx.R1 p)
 let f:ctx.O_QE →+* ResidueField D_p.1:=
  (IsLocalRing.residue D_p.1).comp (Subalgebra.inclusion hOQE_le_Dp).toRingHom
 obtain⟨V_L,hV_L,hloc_L⟩:=IsLocalRing.exists_factor_valuationRing f
 let W_sub:Subring K:=
  { carrier:={x:K | ∃hx:x∈D_p.1,IsLocalRing.residue D_p.1 ⟨x,hx⟩∈V_L}
    zero_mem':=⟨D_p.1.zero_mem,by
     rw[show(⟨0,D_p.1.zero_mem⟩:D_p.1)=0 from rfl,map_zero];exact V_L.zero_mem⟩
    one_mem':=⟨D_p.1.one_mem,by
     rw[show(⟨1,D_p.1.one_mem⟩:D_p.1)=1 from rfl,map_one];exact V_L.one_mem⟩
    add_mem':=fun ⟨hx,hrx⟩ ⟨hy,hry⟩=>
     ⟨D_p.1.add_mem hx hy,by
      rw[show(⟨_,D_p.1.add_mem hx hy⟩:D_p.1)=⟨_,hx⟩+⟨_,hy⟩ from rfl,map_add]
      exact V_L.add_mem _ _ hrx hry⟩
    neg_mem':=fun ⟨hx,hrx⟩=>
     ⟨D_p.1.neg_mem hx,by
      rw[show(⟨_,D_p.1.neg_mem hx⟩:D_p.1)= -⟨_,hx⟩ from rfl,map_neg]
      exact V_L.neg_mem _ hrx⟩
    mul_mem':=fun ⟨hx,hrx⟩ ⟨hy,hry⟩=>
     ⟨D_p.1.mul_mem hx hy,by
      rw[show(⟨_,D_p.1.mul_mem hx hy⟩:D_p.1)=⟨_,hx⟩*⟨_,hy⟩ from rfl,map_mul]
      exact V_L.mul_mem _ _ hrx hry⟩ }
 let W_comp:ValuationSubring K:=ValuationSubring.ofSubring W_sub fun x=>by
  by_cases hx:x=0
  · left;rw[hx];exact W_sub.zero_mem
  · by_cases hxD:x∈D_p.1
    · by_cases hxm:(⟨x,hxD⟩:D_p.1)∈maximalIdeal D_p.1
      · left;refine⟨hxD, ?_⟩
        rw[(IsLocalRing.residue_eq_zero_iff _).mpr hxm];exact V_L.zero_mem
      · have hx_u:IsUnit (⟨x,hxD⟩:D_p.1):=IsLocalRing.notMem_maximalIdeal.mp hxm
        obtain⟨w,hw⟩:=hx_u
        have hwinv:(w⁻¹:D_p.1ˣ).1.1=x⁻¹:=by
         have h1:=congr_arg Subtype.val w.mul_inv
         have h2:w.1.1=x:=congr_arg Subtype.val hw
         apply mul_left_cancel₀ hx;rw[mul_inv_cancel₀ hx, ←h2];exact h1
        have hxinvD:x⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
        rcases V_L.mem_or_inv_mem (IsLocalRing.residue D_p.1 ⟨x,hxD⟩) with h1 | h2
        · left;exact⟨hxD,h1⟩
        · right;refine⟨hxinvD, ?_⟩
          have hres_inv:IsLocalRing.residue D_p.1 ⟨x⁻¹,hxinvD⟩ =
            (IsLocalRing.residue D_p.1 ⟨x,hxD⟩)⁻¹:=by
           have hne:IsLocalRing.residue D_p.1 ⟨x,hxD⟩≠0:=by
            rw[ne_eq,IsLocalRing.residue_eq_zero_iff];exact hxm
           apply mul_left_cancel₀ hne
           rw[←map_mul,mul_inv_cancel₀ hne]
           have hprod:(⟨x,hxD⟩:D_p.1)*⟨x⁻¹,hxinvD⟩=1:=Subtype.ext (mul_inv_cancel₀ hx)
           rw[hprod,map_one]
          rw[hres_inv];exact h2
    · right
      have hlt0:dvrOrd D_p.1 x<0:=by
       by_contra hge;exact hxD ((dvrOrd_nonneg_iff D_p.1 hx).mp (by omega))
      have hpos:0<dvrOrd D_p.1 x⁻¹:=by rw[dvrOrd_inv];omega
      obtain⟨hxinvD,hxinv_m⟩:=(dvrOrd_pos_iff D_p.1 (inv_ne_zero hx)).mp hpos
      exact⟨hxinvD,by rw[(IsLocalRing.residue_eq_zero_iff _).mpr hxinv_m];exact V_L.zero_mem⟩
 have hC_W:∀c:C,algebraMap C K c∈W_comp:=fun c=>
  ⟨D_p.1.algebraMap_mem c,hV_L (algebraMap C ctx.O_QE c)⟩
 have hW_le_Dp:∀x:K,x∈W_comp→x∈D_p.1:=fun _ hx=>hx.1
 have hW_ne_Dp:¬ (∀x:K,x∈D_p.1→x∈W_comp):=by
  intro hall
  obtain⟨z,hz_max,hz_notp⟩:∃z:ctx.R1,z∈maximalIdeal ctx.R1∧z∉p:=by
   by_contra h;push Not at h
   exact hp_lt_max.not_ge fun z hz=>by
    by_contra hz_not;exact hz_not (h z hz)
  have hz_OQE:z.1∈ctx.O_QE:=(O_QE_eq_R1 ctx).symm ▸ z.2
  have hz_mOQE:(⟨z.1,hz_OQE⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(IsLocalRing.mem_maximalIdeal z).mp hz_max (hu.map (Subalgebra.inclusion ctx.hOQE_le_R1).toRingHom)
  have hfz_mVL:(⟨f ⟨z.1,hz_OQE⟩,hV_L ⟨z.1,hz_OQE⟩⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hz_mOQE (hloc_L.map_nonunit _ hu)
  have hz_uDp:IsUnit (⟨z.1,hOQE_le_Dp hz_OQE⟩:D_p.1):=by
   have hz_uOp:IsUnit (⟨z.1,le_locSubalgebra ctx.R1 p z.2⟩:O_p):=
    not_not.mp ((mem_prime_iff_not_isUnit_locSubalgebra ctx.R1 p z).not.mp hz_notp)
   exact hz_uOp.map (Subalgebra.equivOfEq _ _ hOp_eq_Dp).toRingHom
  have hfz_ne0:f ⟨z.1,hz_OQE⟩≠0:=by
   change IsLocalRing.residue D_p.1 ⟨z.1,hOQE_le_Dp hz_OQE⟩≠0
   rw[ne_eq,IsLocalRing.residue_eq_zero_iff]
   exact IsLocalRing.notMem_maximalIdeal.mpr hz_uDp
  have hz0:z.1≠0:=fun h0=>hz_notp (by rw[show z=0 from Subtype.ext h0];exact p.zero_mem)
  obtain⟨w,hw⟩:=hz_uDp
  have hwinv:(w⁻¹:D_p.1ˣ).1.1=z.1⁻¹:=by
   have h1:=congr_arg Subtype.val w.mul_inv
   have h2:w.1.1=z.1:=congr_arg Subtype.val hw
   apply mul_left_cancel₀ hz0;rw[mul_inv_cancel₀ hz0, ←h2];exact h1
  have hzinv_Dp:z.1⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
  have hzinv_VL:IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩∈V_L:=(hall z.1⁻¹ hzinv_Dp).2
  have hprod_VL:(⟨f ⟨z.1,hz_OQE⟩,hV_L ⟨z.1,hz_OQE⟩⟩:V_L) *
    ⟨IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩,hzinv_VL⟩=1:=by
   apply Subtype.ext
   change IsLocalRing.residue D_p.1 ⟨z.1,hOQE_le_Dp hz_OQE⟩ *
    IsLocalRing.residue D_p.1 ⟨z.1⁻¹,hzinv_Dp⟩=1
   rw[←map_mul,show(⟨z.1,hOQE_le_Dp hz_OQE⟩:D_p.1)*⟨z.1⁻¹,hzinv_Dp⟩=1 from
    Subtype.ext (mul_inv_cancel₀ hz0),map_one]
  exact(IsLocalRing.mem_maximalIdeal _).mp hfz_mVL (isUnit_iff_exists_inv.mpr ⟨_,hprod_VL⟩)
 have hW_ne_top:W_comp≠ ⊤ := fun htop=>
  hW_ne_Dp fun x _=>htop ▸ ValuationSubring.mem_top x
 obtain⟨j,q,hq_prime,hdomW,hq_ne_bot_fn,_⟩:=
  S.toProjModel.exists_unique_center_of_valuationSubring W_comp hC_W
 have hq_ne_bot:q≠ ⊥ := hq_ne_bot_fn hW_ne_top
 have hq_max:q.IsMaximal:=by
  by_contra hnot_max
  let D':S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_prime,hq_ne_bot,hnot_max,rfl⟩
  have:IsDiscreteValuationRing D'.1:=SmoothProjSurface.PrimeDiv.instIsDiscreteValuationRing S D'
  have:IsLocalRing D'.1:=inferInstance
  have:IsFractionRing D'.1 K:=ProjModel.PrimeDiv.instIsFractionRing D'
  have hD'_le_Dp:D'.1≤D_p.1:=fun x hx=>hW_le_Dp x (hdomW.1 hx)
  have hD'_eq_Dp:D'.1=D_p.1:=by
   have hdom':ProjModel.IsDominatedBy D'.1 D_p.1:=by
    refine⟨hD'_le_Dp,fun x hx=> ?_⟩
    by_contra hnot_m
    have hx_u:IsUnit (⟨x.1,hD'_le_Dp x.2⟩:D_p.1):=IsLocalRing.notMem_maximalIdeal.mp hnot_m
    have hx0:x.1≠0:=fun h0=>not_isUnit_zero
     (Subtype.ext (show(⟨x.1,hD'_le_Dp x.2⟩:D_p.1).1=(0:D_p.1).1 from h0) ▸ hx_u)
    obtain⟨w,hw⟩:=hx_u
    have hwinv:(w⁻¹:D_p.1ˣ).1.1=x.1⁻¹:=by
     have h1:=congr_arg Subtype.val w.mul_inv
     have h2:w.1.1=x.1:=congr_arg Subtype.val hw
     apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1
    have hxinv_Dp:x.1⁻¹∈D_p.1:=hwinv ▸ (w⁻¹:D_p.1ˣ).1.2
    have hx_pos:0<dvrOrd D'.1 x.1:=(dvrOrd_pos_iff D'.1 hx0).mpr ⟨x.2,hx⟩
    obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D_p.1
    have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
    let n:ℕ:=(-dvrOrd D'.1 ϖ.1⁻¹).toNat
    have hmul_D':x.1^n*ϖ.1⁻¹∈D'.1:=by
     have hord_nn:0≤dvrOrd D'.1 (x.1^n*ϖ.1⁻¹):=by
      rw[dvrOrd_mul D'.1 (pow_ne_zero n hx0) (inv_ne_zero hϖ0)]
      have hpow:dvrOrd D'.1 (x.1^n)=(n:ℤ)*dvrOrd D'.1 x.1:=by
       induction n with
       | zero=>simp[dvrOrd_one]
       | succ k ih=>rw[pow_succ,dvrOrd_mul D'.1 (pow_ne_zero k hx0) hx0,ih];push_cast;ring
      have hn_ge: -dvrOrd D'.1 ϖ.1⁻¹≤(n:ℤ):=Int.self_le_toNat _
      have hn_nn:(0:ℤ)≤(n:ℤ):=Int.natCast_nonneg n
      rw[hpow];nlinarith
     exact(dvrOrd_nonneg_iff D'.1 (mul_ne_zero (pow_ne_zero n hx0) (inv_ne_zero hϖ0))).mp hord_nn
    have hϖinv_Dp:ϖ.1⁻¹∈D_p.1:=by
     have heq:ϖ.1⁻¹=(x.1⁻¹)^n*(x.1^n*ϖ.1⁻¹):=by
      rw[inv_pow, ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hx0),one_mul]
     rw[heq];exact D_p.1.mul_mem (D_p.1.pow_mem hxinv_Dp n) (hD'_le_Dp hmul_D')
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hϖinv_Dp⟩,Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
   exact eq_of_dvr_le_dvr_local hdom'
  exact hW_ne_Dp fun x hx=>hdomW.1 (show x∈D'.1 from hD'_eq_Dp.symm ▸ hx)
 let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) q,j,q,hq_max,rfl⟩
 have hPDp:P.onDiv D_p:=fun x hx=>hW_le_Dp x (hdomW.1 hx)
 have hPE:P.onDiv E:=by
  by_contra hnotE
  obtain⟨α,hα0,huα⟩:=D.h_bpf_off_E P hnotE
  obtain⟨uα,huα_eq⟩:=huα
  have hsα0:S'.coords α/localDivEq S P H'≠0:=
   div_ne_zero (S'.coords_ne_zero α) (localDivEq_ne_zero S P H')
  have huα_inv:(uα⁻¹:P.1ˣ).1.1=(S'.coords α/localDivEq S P H')⁻¹:=by
   have h1:=congr_arg Subtype.val uα.mul_inv
   have h2:uα.1.1=S'.coords α/localDivEq S P H':=congr_arg Subtype.val huα_eq
   apply mul_left_cancel₀ hsα0;rw[mul_inv_cancel₀ hsα0, ←h2];exact h1
  have hinv_P:S'.coords 0/S'.coords α∈P.1:=by
   have heq:S'.coords 0/S'.coords α=(S'.coords 0/localDivEq S P H')*(uα⁻¹:P.1ˣ).1.1:=by
    rw[huα_inv];field_simp [localDivEq_ne_zero S P H',S'.coords_ne_zero α]
   rw[heq]
   exact P.1.mul_mem (div_localDivEq_mem_of_mem_divSpace S P H' (D.hcoords_mem 0)) (uα⁻¹:P.1ˣ).1.2
  have hinv_W:S'.coords 0/S'.coords α∈W_comp:=hdomW.1 hinv_P
  have hratio_qE:(⟨S'.coords α/S'.coords 0,ctx.hR0 ▸ S'.ratio_mem_affineChart α 0⟩:ctx.R0)∈ctx.qE:=by
   have hpos:0<S.ordVal E (S'.coords α/S'.coords 0):=by
    rw[ordVal_div S E (S'.coords_ne_zero α) (S'.coords_ne_zero 0),D.h0_ordE]
    have:=D.h_i_ordE α hα0;omega
   exact ctx.hqE_eq ▸ ((dvrOrd_pos_iff E.1 (div_ne_zero (S'.coords_ne_zero α) (S'.coords_ne_zero 0))).mp hpos).2
  have hratio_mOQE:(⟨S'.coords α/S'.coords 0,
    hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩:ctx.O_QE)∈maximalIdeal ctx.O_QE:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   exact(mem_prime_iff_not_isUnit_locSubalgebra ctx.R0 ctx.qE _).mp hratio_qE
    (hu.map (Subalgebra.equivOfEq _ _ ctx.hOQE).toRingHom)
  have hratio_mVL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
    hV_L _⟩:V_L)∈maximalIdeal V_L:=
   (IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
    (IsLocalRing.mem_maximalIdeal _).mp hratio_mOQE (hloc_L.map_nonunit _ hu)
  have hprod_VL:(⟨f ⟨S'.coords α/S'.coords 0,hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0)⟩,
    hV_L _⟩:V_L)*⟨IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩,hinv_W.2⟩=1:=by
   apply Subtype.ext
   change IsLocalRing.residue D_p.1 ⟨S'.coords α/S'.coords 0,_⟩ *
    IsLocalRing.residue D_p.1 ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1
   rw[←map_mul]
   have h1:(⟨S'.coords α/S'.coords 0,hOQE_le_Dp (hR0_le_OQE (ctx.hR0 ▸ S'.ratio_mem_affineChart α 0))⟩:D_p.1) *
     ⟨S'.coords 0/S'.coords α,hinv_W.1⟩=1:=Subtype.ext (by
    change (S'.coords α/S'.coords 0)*(S'.coords 0/S'.coords α)=1
    field_simp [S'.coords_ne_zero α,S'.coords_ne_zero 0])
   rw[h1,map_one]
  exact(IsLocalRing.mem_maximalIdeal _).mp hratio_mVL (isUnit_iff_exists_inv.mpr ⟨_,hprod_VL⟩)
 exact⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩
theorem isSmoothLocal2D_contracted_pt(ctx:BlowupNormContext S E S' H' D):
  IsSmoothLocal2D ctx.O_QE:=by
 have hOQE_eq:ctx.O_QE=ctx.R1:=O_QE_eq_R1 ctx
 suffices hR1_sm:IsSmoothLocal2D ctx.R1 from
  IsSmoothLocal2D.of_ringEquiv (Subalgebra.equivOfEq _ _ hOQE_eq.symm).toRingEquiv
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have:IsIntegrallyClosed ctx.R_norm:=ctx.hRnorm_ic
 have hR1_local:IsLocalRing ctx.R1:=ctx.hR1_isLocalRing
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 obtain⟨C_u,hCu_ne_E,hPu_Cu,hord_u,hord_v,hord_other⟩:=exists_primeDiv_u_simple ctx
 have hR1_le_Cu:ctx.R1≤C_u.1:=
  le_trans (le_trans hOQE_eq.symm.le (O_QE_le_closedPt_on_E ctx D.hPuE)) hPu_Cu
 let u1:ctx.R1:=⟨D.u,ctx.u_mem_R1⟩
 let v1:ctx.R1:=⟨D.v,ctx.v_mem_R1⟩
 have hu1_ne0:u1≠0:=fun h0=>D.u_ne_zero (congr_arg Subtype.val h0)
 let p_u:Ideal ctx.R1:=(maximalIdeal C_u.1).comap (Subalgebra.inclusion hR1_le_Cu).toRingHom
 have hpu_prime:p_u.IsPrime:=Ideal.IsPrime.comap _
 have hspan_u_eq:Ideal.span ({u1}:Set ctx.R1)=p_u:=by
  apply le_antisymm
  · rw[Ideal.span_singleton_le_iff_mem]
    exact((dvrOrd_pos_iff C_u.1 D.u_ne_zero).mp (by rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega)).2
  · intro x hx_pu
    refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hu1_ne0 ?_
    intro p hp_prime hp_ht
    obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
     height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
    have hdiv_Dp:x.1/D.u∈D_p.1:=by
     by_cases hx0:x.1=0
     · rw[hx0,zero_div];exact D_p.1.zero_mem
     · refine(dvrOrd_nonneg_iff D_p.1 (div_ne_zero hx0 D.u_ne_zero)).mp ?_
       rw[dvrOrd_div D_p.1 hx0 D.u_ne_zero]
       by_cases hEq:D_p=C_u
       · rw[hEq]
         have hx_pos:0<dvrOrd C_u.1 x.1:=(dvrOrd_pos_iff C_u.1 hx0).mpr ⟨hR1_le_Cu x.2,hx_pu⟩
         rw[show dvrOrd C_u.1 D.u=1 from hord_u];omega
       · have hu_zero:dvrOrd D_p.1 D.u=0:=hord_other D_p hDp_ne_E hEq ⟨P,hPDp,hPE⟩
         have hx_nn:0≤dvrOrd D_p.1 x.1:=
          (dvrOrd_nonneg_iff D_p.1 hx0).mpr (hOp_eq_Dp ▸ le_locSubalgebra ctx.R1 p x.2)
         omega
    obtain⟨a,s,hs_not,hdiv_eq⟩:=show x.1/D.u∈locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hdiv_Dp
    refine⟨s,hs_not,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
    have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
    change s.1*x.1=D.u*a.1
    have h1:=congr_arg (· * (D.u*s.1)) hdiv_eq
    field_simp [D.u_ne_zero,hs0] at h1
    linear_combination h1
 have hspan_u_prime:(Ideal.span ({u1}:Set ctx.R1)).IsPrime:=hspan_u_eq ▸ hpu_prime
 let Q:=ctx.R1 ⧸ Ideal.span ({u1}:Set ctx.R1)
 have hQ_dom:IsDomain Q:=(Ideal.Quotient.isDomain_iff_prime _).mpr hspan_u_prime
 have hQ_noeth:IsNoetherianRing Q:=isNoetherianRing_of_surjective ctx.R1 Q _ Ideal.Quotient.mk_surjective
 have hQ_local:IsLocalRing Q:=IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
 have hv_not_u:v1∉Ideal.span ({u1}:Set ctx.R1):=by
  rw[hspan_u_eq]
  intro hv_pu
  have hpos:0<dvrOrd C_u.1 D.v:=(dvrOrd_pos_iff C_u.1 D.v_ne_zero).mpr ⟨hR1_le_Cu ctx.v_mem_R1,hv_pu⟩
  change 0<S.ordVal C_u D.v at hpos;omega
 have hmaxQ:maximalIdeal Q=Ideal.span ({Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)) v1}:Set Q):=by
  have h1:=IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)))
   Ideal.Quotient.mk_surjective
  rw[←h1,ctx.R1_maximalIdeal_eq_span_uv.1,Ideal.map_span]
  apply le_antisymm
  · rw[Ideal.span_le];rintro _ ⟨y,hy | hy,rfl⟩
    · rw[hy];rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton u1))];exact Ideal.zero_mem _
    · rw[Set.mem_singleton_iff.mp hy];exact Ideal.subset_span rfl
  · rw[Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨v1,Set.mem_insert_of_mem u1 rfl,rfl⟩
 have hQ_not_field:¬ IsField Q:=fun hf=>by
  have hbot:maximalIdeal Q= ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hv_zero:Ideal.Quotient.mk (Ideal.span ({u1}:Set ctx.R1)) v1=0:=by
   rw[←Ideal.mem_bot, ←hbot,hmaxQ];exact Ideal.subset_span rfl
  exact hv_not_u (Ideal.Quotient.eq_zero_iff_mem.mp hv_zero)
 have hQ_dvr:IsDiscreteValuationRing Q:=
  ((IsDiscreteValuationRing.TFAE Q hQ_not_field).out 5 1).mp (show(maximalIdeal Q).IsPrincipal from ⟨⟨_,hmaxQ⟩⟩)
 exact⟨⟨u1,v1,hu1_ne0,ctx.R1_maximalIdeal_eq_span_uv.1,hQ_dom,hQ_dvr⟩⟩
theorem mem_contracted_pt_of_poleDiv_inter_zero(ctx:BlowupNormContext S E S' H' D)
  {f:K}
  (hf:∀D':S.toProjModel.PrimeDiv,D'≠E →
   (∃P:S.toProjModel.ClosedPt,P.onDiv D'∧P.onDiv E)→0≤S.ordVal D' f):
  f∈ctx.O_QE:=by
 rw[O_QE_eq_R1 ctx]
 have:ctx.M1.IsPrime:=ctx.hM1_max.isPrime
 have:ctx.qE.IsPrime:=ctx.hqE_max.isPrime
 have:IsNoetherianRing ctx.R_norm:=ctx.hRnorm_noeth
 have hR1_noeth:IsNoetherianRing ctx.R1:=ctx.hR1 ▸ locSubalgebra_isNoetherianRing ctx.R_norm ctx.M1
 have hR1_ic:IsIntegrallyClosed ctx.R1:=hR1_isIntegrallyClosed ctx
 have hR1_frac:IsFractionRing ctx.R1 K:=by
  have:IsFractionRing ctx.R0 K:=ctx.hR0 ▸ S'.affineChart_isFractionRing 0
  have:IsFractionRing ctx.O_QE K:=ctx.hOQE ▸ locSubalgebra_isFractionRing ctx.R0 ctx.qE
  exact(O_QE_eq_R1 ctx) ▸ this
 obtain⟨⟨x,y⟩,hxy⟩:=IsLocalization.surj (nonZeroDivisors ctx.R1) f
 have hy0:y.1≠0:=nonZeroDivisors.ne_zero y.2
 have hy10:y.1.1≠0:=Subtype.coe_ne_coe.mpr hy0
 have hf_eq:f=x.1/y.1.1:=eq_div_of_mul_eq hy10 hxy
 have hx_dvd:x∈Ideal.span ({y.1}:Set ctx.R1):=by
  refine LocalSurface2D7000.mem_span_of_mem_localization_height_one hy0 ?_
  intro p hp_prime hp_ht
  obtain⟨D_p,hDp_ne_E,hOp_eq_Dp,P,hPDp,hPE⟩:=
   height_one_prime_of_R1_is_primeDiv_meeting_E ctx p hp_ht
  have hf_Dp:f∈D_p.1:=by
   by_cases hf0:f=0
   · rw[hf0];exact D_p.1.zero_mem
   · exact(dvrOrd_nonneg_iff D_p.1 hf0).mp (hf D_p hDp_ne_E ⟨P,hPDp,hPE⟩)
  obtain⟨a,s,hs_not,hfas⟩:=show f∈locSubalgebra ctx.R1 p from hOp_eq_Dp.symm ▸ hf_Dp
  refine⟨s,hs_not,Ideal.mem_span_singleton.mpr ⟨a,Subtype.ext ?_⟩⟩
  have hs0:s.1≠0:=fun h0=>hs_not (by rw[show s=0 from Subtype.ext h0];exact p.zero_mem)
  change s.1*x.1=y.1.1*a.1
  rw[hf_eq] at hfas
  have h1:=congr_arg (· * (y.1.1*s.1)) hfas
  field_simp [hy10,hs0] at h1
  linear_combination h1
 obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp hx_dvd
 have hfq:f=q.1:=by
  rw[hf_eq,show x.1=y.1.1*q.1 from congr_arg Subtype.val hq,mul_div_cancel_left₀ _ hy10]
 exact hfq ▸ q.2
end SmoothContractedPt
end
end CastelnuovoSmooth7000
end

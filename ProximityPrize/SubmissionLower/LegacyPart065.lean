-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart057
import ProximityPrize.SubmissionLower.LegacyPart062
import ProximityPrize.SubmissionLower.LegacyPart064
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace geZ
set_option autoImplicit false
open gfm gfn k8T gfq gfo
open ge0 gfs lqG
open geV lvB lwC gfa
open geY k4t IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
section Case1SmallDifferent
lemma lxm(t x:ℚ)(ht:1/2≤t)(hx0:0≤x)
  (hx:x≤(89/20:ℚ)*(647/2500:ℚ)):
  2*t*x≤((69/20:ℚ)*t+max 0 (1-t)-x)^2:=by
 let c1:ℚ:=(89/20:ℚ)*(647/2500:ℚ)
 have hx_c1:x≤c1:=hx
 by_cases ht1:t≤1
 · rw[max_eq_right (by linarith:(0:ℚ)≤1-t)]
   have hid:((69/20:ℚ)*t+(1-t)-x)^2-2*t*x =
     (t-1/2)*((49/20:ℚ)^2*t-2*(1-x)^2) +
     2*t*((89/40-x)^2-x):=by ring
   have h1:0≤(49/20:ℚ)^2*t-2*(1-x)^2:=by
    have hB:(1-x)^2≤1:=by
     have hlo: -1≤1-x:=by dsimp only[c1] at hx_c1;linarith
     have hhi:1-x≤1:=by linarith
     nlinarith
    nlinarith
   have h2:0≤(89/40-x)^2-x:=by
    have hg:(89/40-x)^2-x =
      ((89/40-c1)^2-c1)+(c1-x)*(109/20-x-c1):=by ring
    have hc0:(0:ℚ)≤(89/40-c1)^2-c1:=by dsimp only[c1];norm_num
    have hlin:(0:ℚ)≤109/20-x-c1:=by dsimp only[c1] at hx_c1 ⊢;linarith
    rw[hg];nlinarith
   have hdiff:0≤((69/20:ℚ)*t+(1-t)-x)^2-2*t*x:=by
    rw[hid];nlinarith
   linarith
 · push Not at ht1
   rw[max_eq_left (by linarith:1-t≤0)]
   have hid:((69/20:ℚ)*t+0-x)^2-2*t*x =
     (t-1)*((69/20:ℚ)^2*t-x^2) +
     t*((69/20-x)^2-2*x):=by ring
   have h1:0≤(69/20:ℚ)^2*t-x^2:=by
    have hx2:x^2≤c1^2:=by nlinarith
    have hc2:c1^2≤(69/20:ℚ)^2:=by dsimp only[c1];norm_num
    nlinarith
   have h2:0≤(69/20-x)^2-2*x:=by
    have hg:(69/20-x)^2-2*x =
      ((69/20-c1)^2-2*c1)+(c1-x)*(89/10-x-c1):=by ring
    have hc0:(0:ℚ)≤(69/20-c1)^2-2*c1:=by dsimp only[c1];norm_num
    have hlin:(0:ℚ)≤89/10-x-c1:=by dsimp only[c1] at hx_c1 ⊢;linarith
    rw[hg];nlinarith
   have hdiff:0≤((69/20:ℚ)*t+0-x)^2-2*t*x:=by
    rw[hid];nlinarith
   linarith
theorem lxd{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (hsmall:ringChar C=0 ∨
   2500*inter S (gfB S) (gf1 S) ≤
    647*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (a c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(a:ℤ)):
  ((I.card+c_missing:ℕ):ℚ)≤(89/10:ℚ)*(a:ℚ):=by
 let A:=gf0 S
 let B:=gf1 S
 let R:=gfB S
 let R_h:=lu9 S
 let D:=lvo S
 let E:=lvu S
 let L_div:S.Div:=(69:ℤ)•R+(20:ℤ)•D
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 obtain⟨hRR_nn,hDD_le,hRD_le,hDA_le,hDB_le,hDB_nn⟩:=lxa hnef
 have hR_split:R=R_h+E:=lu4 S
 have hE_nn:0≤E:=lvw S
 have hRE_nn:0≤ inter S R E:=by
  conv_rhs=>rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (E W)=(E W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (lu8 hE_nn W) (hnef W)
 have hLA_le:inter S L_div A≤89*inter S R A-20*inter S E A:=by
  dsimp only[L_div]
  rw[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,map_zsmul,
   LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith
 have hLB_pos:0< inter S L_div B:=by
  dsimp only[L_div]
  rw[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,map_zsmul,
   LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith
 have hLB_le:inter S L_div B≤89*inter S R B:=by
  dsimp only[L_div]
  rw[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,map_zsmul,
   LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith
 let x:ℚ:=(inter S L_div B:ℚ)/d
 have hx_pos:(0:ℚ)<x:=div_pos (Int.cast_pos.mpr hLB_pos) hd_pos
 let I_ram:=I.filter fun i=> ¬ lu1 S (z i)
 let I_unr:=I.filter fun i=>lu1 S (z i)
 have hI_card:I.card=I_ram.card+I_unr.card:=by
  have h:=Finset.card_filter_add_card_filter_not (s:=I) (p:=fun i=>lu1 S (z i))
  dsimp only[I_ram,I_unr];omega
 have hram_le:(I_ram.card:ℤ)≤ inter S E A:=
  lvg hnoX hnoZ I z hz_inj
 let isNonExc:ι→ Prop:=fun i=>
  ringChar C=0 ∨
   inter S D (Finsupp.single (C_i i) 1)+inter S R (Finsupp.single (C_i i) 1)<(ringChar C:ℤ)
 let I_0:=I_unr.filter isNonExc
 let I_exc:=I_unr.filter fun i=> ¬ isNonExc i
 have hIunr_sub:I_unr⊆I:=Finset.filter_subset _ _
 have hI0_sub:I_0⊆I_unr:=Finset.filter_subset _ _
 have hIexc_sub:I_exc⊆I_unr:=Finset.filter_subset _ _
 have hI0_inj:Set.InjOn z I_0:=hz_inj.mono (Finset.coe_subset.mpr (hI0_sub.trans hIunr_sub))
 have hI0_G:∀i∈I_0,ge7 S (z i) (C_i i):=fun i hi=>hG i (hIunr_sub (hI0_sub hi))
 have hI0_unr:∀i∈I_0,lu1 S (z i):=fun i hi=>(Finset.mem_filter.mp (hI0_sub hi)).2
 have hI0_ne:∀i∈I_0,isNonExc i:=fun i hi=>(Finset.mem_filter.mp hi).2
 have hU_D0: ∑i∈I_0,inter S D (Finsupp.single (C_i i) 1)≤ inter S D (R+D):=by
  have hDsupp:D.support=R_h.support:=lvs S
  have hD_exp:∀i∈I_0,inter S D (Finsupp.single (C_i i) 1) =
    ∑D_j∈R_h.support,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1):=fun i _=>by
   conv_lhs=>arg 1;arg 2;rw[←Finsupp.sum_single D]
   rw[Finsupp.sum,hDsupp,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j hDj=> ?_
   rw[lvp,ite_eq_left hDj]
  rw[Finset.sum_congr rfl hD_exp,Finset.sum_comm]
  have hRHS_exp:inter S D (R+D)= ∑D_j∈R_h.support,inter S (Finsupp.single D_j 1) (R+D):=by
   conv_lhs=>arg 1;arg 2;rw[←Finsupp.sum_single D]
   rw[Finsupp.sum,hDsupp,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j hDj=> ?_
   rw[lvp,ite_eq_left hDj]
  rw[hRHS_exp]
  exact Finset.sum_le_sum fun D_j hDj=>
   lwH hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne
 have hU_Rh0: ∑i∈I_0,inter S R_h (Finsupp.single (C_i i) 1)≤ inter S R_h (R+D):=by
  have hRh_exp:∀i∈I_0,inter S R_h (Finsupp.single (C_i i) 1) =
    ∑D_j∈R_h.support,R_h D_j*inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1):=fun i _=>by
   conv_lhs=>rw[←Finsupp.sum_single R_h]
   rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j _=> ?_
   rw[show Finsupp.single D_j (R_h D_j)=(R_h D_j)•Finsupp.single D_j 1 by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],
    map_zsmul,LinearMap.smul_apply,smul_eq_mul]
  rw[Finset.sum_congr rfl hRh_exp,Finset.sum_comm]
  have hRHS_exp:inter S R_h (R+D) =
    ∑D_j∈R_h.support,R_h D_j*inter S (Finsupp.single D_j 1) (R+D):=by
   conv_lhs=>rw[←Finsupp.sum_single R_h]
   rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j _=> ?_
   rw[show Finsupp.single D_j (R_h D_j)=(R_h D_j)•Finsupp.single D_j 1 by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],
    map_zsmul,LinearMap.smul_apply,smul_eq_mul]
  rw[hRHS_exp]
  refine Finset.sum_le_sum fun D_j hDj=> ?_
  rw[←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
   (lwH hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne)
   (lu8 (lvb S) D_j)
 have hU_E0: ∑i∈I_0,inter S E (Finsupp.single (C_i i) 1)≤ inter S D E:=
  lvt hnoX hnoZ hAA hBB hAB hnef I_0 z C_i hI0_inj hI0_G hI0_unr
 have hU_0: ∑i∈I_0,inter S R (Finsupp.single (C_i i) 1)≤ inter S R R+inter S R D:=by
  have hsum_eq: ∑i∈I_0,inter S R (Finsupp.single (C_i i) 1) =
    ∑i∈I_0,inter S R_h (Finsupp.single (C_i i) 1) +
    ∑i∈I_0,inter S E (Finsupp.single (C_i i) 1):=by
   rw[←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[hR_split,map_add,LinearMap.add_apply]
  have hRHS:inter S R_h (R+D)+inter S D E=inter S R R-inter S R E+inter S R D:=by
   have hRh_eq:R_h=R-E:=by rw[hR_split];abel
   rw[hRh_eq]
   simp only[map_add,map_sub,LinearMap.sub_apply]
   rw[inter_comm S E R,inter_comm S D E]
   ring
  linarith
 have hU_D0': ∑i∈I_0,inter S D (Finsupp.single (C_i i) 1)≤ inter S R D+inter S D D:=by
  rw[map_add,inter_comm S D R] at hU_D0;exact hU_D0
 have hL_quad:0≤(inter S L_div L_div:ℚ) -
   40 * ∑i∈I_0,(inter S L_div (Finsupp.single (C_i i) 1):ℚ) -
   400 * ∑i∈I_0,(inter S R (Finsupp.single (C_i i) 1):ℚ):=by
  have hL2:inter S L_div L_div=4761*inter S R R+2760*inter S R D+400*inter S D D:=by
   dsimp only[L_div]
   simp only[map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    inter_comm S D R];ring
  have hUL: ∑i∈I_0,inter S L_div (Finsupp.single (C_i i) 1) =
    69 * ∑i∈I_0,inter S R (Finsupp.single (C_i i) 1) +
    20 * ∑i∈I_0,inter S D (Finsupp.single (C_i i) 1):=by
   rw[Finset.mul_sum,Finset.mul_sum, ←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i _=> ?_
   dsimp only[L_div]
   simp only[map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have hint:0≤ inter S L_div L_div -
    40 * ∑i∈I_0,inter S L_div (Finsupp.single (C_i i) 1) -
    400 * ∑i∈I_0,inter S R (Finsupp.single (C_i i) 1):=by
   linarith
  have hcast:(0:ℚ)≤((inter S L_div L_div -
    40 * ∑i∈I_0,inter S L_div (Finsupp.single (C_i i) 1) -
    400 * ∑i∈I_0,inter S R (Finsupp.single (C_i i) 1):ℤ):ℚ):=by exact_mod_cast hint
  push_cast at hcast;exact hcast
 have hexc_term:∀i∈I_exc,
   0<(inter S R (Finsupp.single (C_i i) 1):ℚ) ∧
   40*x≤((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)^2 /
    (inter S R (Finsupp.single (C_i i) 1):ℚ):=fun i hi=>by
  have hi_unr:i∈I_unr:=hIexc_sub hi
  have hi_I:i∈I:=hIunr_sub hi_unr
  have hunr_i:lu1 S (z i):=(Finset.mem_filter.mp hi_unr).2
  have hnot_ne:¬ isNonExc i:=(Finset.mem_filter.mp hi).2
  dsimp only[isNonExc] at hnot_ne;push Not at hnot_ne
  obtain⟨hp_ne0,hge_p⟩:=hnot_ne
  have hp_pos_q:(0:ℚ)<(ringChar C:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp_ne0)
  have h500G_le:2500*inter S R B≤647*(ringChar C:ℤ)*inter S A B:=
   hsmall.resolve_left hp_ne0
  have hx_le:x≤89*647*(ringChar C:ℚ)/2500:=by
   dsimp only[x]
   rw[div_le_iff₀ hd_pos]
   have h1:(inter S L_div B:ℚ)≤89*(inter S R B:ℚ):=by exact_mod_cast hLB_le
   have h2:2500*(inter S R B:ℚ)≤647*(ringChar C:ℚ)*d:=by
    dsimp only[d];exact_mod_cast h500G_le
   nlinarith
  have hDC_nn:0≤ inter S D (Finsupp.single (C_i i) 1):=by
   have hRC0:R (C_i i)=0:=lvf (hG i hi_I) hunr_i
   have hDC0:D (C_i i)=0:=by
    have hle:D (C_i i)≤R_h (C_i i):=lvq S (C_i i)
    have hRh0:R_h (C_i i)=0:=by
     have h1:R (C_i i)=R_h (C_i i)+E (C_i i):=by rw[hR_split,Finsupp.add_apply]
     have h2:0≤R_h (C_i i):=lu8 (lvb S) (C_i i)
     have h3:0≤E (C_i i):=lu8 hE_nn (C_i i);omega
    have h4:0≤D (C_i i):=lu8 (lvr S) (C_i i);omega
   refine lvc (lvr S)
    (Finsupp.single_nonneg.mpr (by omega)) (Finset.disjoint_right.mpr fun W hW=> ?_)
   have hEq:W=C_i i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
   subst hEq;exact Finsupp.notMem_support_iff.mpr hDC0
  have hDC_le_RC:inter S D (Finsupp.single (C_i i) 1)≤ inter S R (Finsupp.single (C_i i) 1):=by
   have hRsubD_nn:0≤R-D:=fun W=>by
    change (0:ℤ)≤R W-D W
    have h1:R W=R_h W+E W:=by rw[hR_split,Finsupp.add_apply]
    have h2:D W≤R_h W:=lvq S W
    have h3:0≤E W:=lu8 hE_nn W;omega
   have hRC0:R (C_i i)=0:=lvf (hG i hi_I) hunr_i
   have hRsubD_0:(R-D) (C_i i)=0:=by
    have h1:0≤(R-D) (C_i i):=lu8 hRsubD_nn (C_i i)
    have h2:0≤D (C_i i):=lu8 (lvr S) (C_i i)
    rw[Finsupp.sub_apply] at h1 ⊢;omega
   have hnn:0≤ inter S (R-D) (Finsupp.single (C_i i) 1):=by
    refine lvc hRsubD_nn (Finsupp.single_nonneg.mpr (by omega))
     (Finset.disjoint_right.mpr fun W hW=> ?_)
    have hEq:W=C_i i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
    subst hEq;exact Finsupp.notMem_support_iff.mpr hRsubD_0
   rw[map_sub,LinearMap.sub_apply] at hnn;omega
  have hLC_eq:(inter S L_div (Finsupp.single (C_i i) 1):ℚ) =
    69*(inter S R (Finsupp.single (C_i i) 1):ℚ) +
    20*(inter S D (Finsupp.single (C_i i) 1):ℚ):=by
   dsimp only[L_div]
   rw[map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
   push_cast;ring
  set ℓ:ℚ:=(inter S R (Finsupp.single (C_i i) 1):ℚ)
  set δ:ℚ:=(inter S D (Finsupp.single (C_i i) 1):ℚ)
  set p_q:ℚ:=(ringChar C:ℚ)
  have hδ_nn:0≤δ:=by dsimp only[δ];exact_mod_cast hDC_nn
  have hδ_le_ℓ:δ≤ℓ:=by dsimp only[δ,ℓ];exact_mod_cast hDC_le_RC
  have hp_le:p_q≤δ+ℓ:=by
   have hcast:((ringChar C:ℤ):ℚ) ≤
     ((inter S D (Finsupp.single (C_i i) 1)+inter S R (Finsupp.single (C_i i) 1):ℤ):ℚ):=by
    exact_mod_cast hge_p
   push_cast at hcast;exact hcast
  have hℓ_pos:0<ℓ:=by linarith
  refine⟨hℓ_pos, ?_⟩
  rw[le_div_iff₀ hℓ_pos,hLC_eq]
  let t_q:ℚ:=ℓ/p_q
  let X_q:ℚ:=x/(20*p_q)
  have ht_ge:1/2≤t_q:=by
   dsimp only[t_q];rw[le_div_iff₀ hp_pos_q];linarith
  have hX_nn:0≤X_q:=by dsimp only[X_q];positivity
  have hX_le:X_q≤(89/20:ℚ)*(647/2500:ℚ):=by
   dsimp only[X_q]
   rw[div_le_iff₀ (by positivity:(0:ℚ)<20*p_q)]
   linarith
  have hctrl:=lxm t_q X_q ht_ge hX_nn hX_le
  have hbase_nn:0≤(69/20:ℚ)*t_q+max 0 (1-t_q)-X_q:=by
   by_cases ht1:t_q≤1
   · rw[max_eq_right (by linarith:(0:ℚ)≤1-t_q)];linarith
   · rw[max_eq_left (by linarith:1-t_q≤0)];linarith
  have hbase_le:20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q) ≤
    69*ℓ+20*δ-x:=by
   have hp_ne:p_q≠0:=ne_of_gt hp_pos_q
   have hmax_le:p_q*max 0 (1-t_q)≤δ:=by
    rw[mul_max_of_nonneg _ _ (le_of_lt hp_pos_q),mul_zero]
    refine max_le hδ_nn ?_
    have h1:p_q*(1-t_q)=p_q-ℓ:=by dsimp only[t_q];field_simp [hp_ne]
    linarith
   have heq:20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q) =
     69*ℓ+20*(p_q*max 0 (1-t_q))-x:=by
    dsimp only[t_q,X_q];field_simp [hp_ne]
   linarith
  have hsq_le:(20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q))^2 ≤
    (69*ℓ+20*δ-x)^2:=by
   have h0:0≤20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q):=
    mul_nonneg (by positivity) hbase_nn
   nlinarith
  have hmul_eq:(20*p_q)^2*(2*t_q*X_q)=40*x*ℓ:=by
   have hp_ne:p_q≠0:=ne_of_gt hp_pos_q
   dsimp only[t_q,X_q];field_simp [hp_ne];ring
  have hmul_le:(20*p_q)^2*(2*t_q*X_q) ≤
    (20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q))^2:=by
   calc (20*p_q)^2*(2*t_q*X_q)
     ≤ (20*p_q)^2*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q)^2:=
      mul_le_mul_of_nonneg_left hctrl (sq_nonneg _)
    _=(20*p_q*((69/20:ℚ)*t_q+max 0 (1-t_q)-X_q))^2:=
      (mul_pow _ _ 2).symm
  linarith
 let w:ι→ℚ:=fun i=>
  if isNonExc i then -20
  else ((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) /
   (inter S R (Finsupp.single (C_i i) 1):ℚ)
 have hIunr_inj:Set.InjOn z I_unr:=hz_inj.mono (Finset.coe_subset.mpr hIunr_sub)
 have hIunr_G:∀i∈I_unr,ge7 S (z i) (C_i i):=fun i hi=>hG i (hIunr_sub hi)
 have hHodge:=lw9 hnoX hnoZ hAA hBB hAB L_div I_unr z C_i hIunr_inj hIunr_G w
 have hsplit_sum:∀f:ι→ℚ, ∑i∈I_unr,f i= ∑i∈I_0,f i + ∑i∈I_exc,f i:=fun f=>
  (Finset.sum_filter_add_sum_filter_not I_unr isNonExc f).symm
 have hlin_sum:2 * ∑i∈I_unr,w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) -
   ∑i∈I_unr,(w i)^2*(inter S R (Finsupp.single (C_i i) 1):ℚ) =
   (-40 * ∑i∈I_0,(inter S L_div (Finsupp.single (C_i i) 1):ℚ) -
    400 * ∑i∈I_0,(inter S R (Finsupp.single (C_i i) 1):ℚ) +
    40*(I_0.card:ℚ)*x) +
   ∑i∈I_exc,((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)^2 /
    (inter S R (Finsupp.single (C_i i) 1):ℚ):=by
  rw[hsplit_sum (fun i=>w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)),
   hsplit_sum (fun i=>(w i)^2*(inter S R (Finsupp.single (C_i i) 1):ℚ))]
  have hI0_1: ∑i∈I_0,w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) =
    -20 * ∑i∈I_0,(inter S L_div (Finsupp.single (C_i i) 1):ℚ)+20*(I_0.card:ℚ)*x:=by
   have hterm:∀i∈I_0,w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) =
     -20*(inter S L_div (Finsupp.single (C_i i) 1):ℚ)+20*x:=fun i hi=>by
    dsimp only[w];rw[ite_eq_left (hI0_ne i hi)];ring
   rw[Finset.sum_congr rfl hterm,Finset.sum_add_distrib, ←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul];ring
  have hI0_2: ∑i∈I_0,(w i)^2*(inter S R (Finsupp.single (C_i i) 1):ℚ) =
    400 * ∑i∈I_0,(inter S R (Finsupp.single (C_i i) 1):ℚ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun i hi=> ?_
   dsimp only[w];rw[ite_eq_left (hI0_ne i hi)];ring
  have hIexc_comb:2 * ∑i∈I_exc,w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) -
    ∑i∈I_exc,(w i)^2*(inter S R (Finsupp.single (C_i i) 1):ℚ) =
    ∑i∈I_exc,((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)^2 /
     (inter S R (Finsupp.single (C_i i) 1):ℚ):=by
   rw[Finset.mul_sum, ←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun i hi=> ?_
   have hnot:¬ isNonExc i:=(Finset.mem_filter.mp hi).2
   have hℓ0:(inter S R (Finsupp.single (C_i i) 1):ℚ)≠0:=ne_of_gt (hexc_term i hi).1
   dsimp only[w];rw[ite_eq_right hnot];field_simp [hℓ0];ring
  linarith
 have hexc_sum_ge:40*(I_exc.card:ℚ)*x ≤
   ∑i∈I_exc,((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)^2 /
    (inter S R (Finsupp.single (C_i i) 1):ℚ):=by
  calc 40*(I_exc.card:ℚ)*x= ∑_∈I_exc,(40*x):=by simp;ring
   _≤ ∑i∈I_exc,((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x)^2 /
      (inter S R (Finsupp.single (C_i i) 1):ℚ):=
     Finset.sum_le_sum fun i hi=>(hexc_term i hi).2
 have hIunr_card:(I_unr.card:ℚ)=(I_0.card:ℚ)+(I_exc.card:ℚ):=by
  have h:=Finset.card_filter_add_card_filter_not (s:=I_unr) (p:=isNonExc)
  exact_mod_cast h.symm
 have hIunr_le_LA:20*(I_unr.card:ℚ)≤(inter S L_div A:ℚ):=by
  have h2x_le:2*x*(20*(I_unr.card:ℚ)-(inter S L_div A:ℚ))≤0:=by
   have hHodge':(inter S L_div L_div:ℚ)-2*(inter S L_div A:ℚ)*x +
     (2 * ∑i∈I_unr,w i*((inter S L_div (Finsupp.single (C_i i) 1):ℚ)-x) -
      ∑i∈I_unr,(w i)^2*(inter S R (Finsupp.single (C_i i) 1):ℚ))≤0:=by
    dsimp only[A,B,R,d,x] at hHodge ⊢;linarith
   rw[hlin_sum] at hHodge'
   have hcard_mul:40*(I_0.card:ℚ)*x+40*(I_exc.card:ℚ)*x =
     2*x*(20*(I_unr.card:ℚ)):=by
    rw[hIunr_card];ring
   linarith
  nlinarith
 have hLA_le_q:(inter S L_div A:ℚ)≤89*(inter S R A:ℚ)-20*(inter S E A:ℚ):=by
  exact_mod_cast hLA_le
 have hram_le_q:(I_ram.card:ℚ)≤(inter S E A:ℚ):=by exact_mod_cast hram_le
 have hmiss_q:2*(c_missing:ℚ)+(inter S R A:ℚ)≤2*(a:ℚ):=by exact_mod_cast hmiss
 have hI_card_q:(I.card:ℚ)=(I_ram.card:ℚ)+(I_unr.card:ℚ):=by exact_mod_cast hI_card
 have hcm_nn:(0:ℚ)≤(c_missing:ℚ):=Nat.cast_nonneg c_missing
 push_cast;linarith
end Case1SmallDifferent
section ScaledMobileSystem
def gfP(S:k6J C K)(S_fin:Finset K)(hne:S_fin.Nonempty):S.Div:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(S.k3D m).support)
  (fun W=>S_fin.sup' hne fun m=> -S.k7P W m)
  (fun W hW=>by
   by_contra hnot
   apply hW
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:W∉(S.k3D m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:S.k3D m W=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0
       have:S.k7P W 0=0:=by
        unfold k6J.k7P gfm.k6Q;simp
       rw[this,neg_zero]
     · rw[S.k3E hm0] at h0
       rw[h0,neg_zero]
   · obtain⟨m,hm⟩:=hne
     have hm_not:W∉(S.k3D m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:S.k3D m W=0:=Finsupp.notMem_support_iff.mp hm_not
     have hord0: -S.k7P W m=0:=by
      by_cases hm0:m=0
      · subst hm0;unfold k6J.k7P gfm.k6Q;simp
      · rw[S.k3E hm0] at h0;omega
     rw[←hord0]
     exact Finset.le_sup' (fun m=> -S.k7P W m) hm)
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lxl(S:k6J C K)(S_fin:Finset K)(hne:S_fin.Nonempty)
  (W:S.toProjModel.gfg):
  gfP S S_fin hne W=S_fin.sup' hne fun m=> -S.k7P W m:=rfl
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
lemma lxk(S:k6J C K)(S_fin:Finset K)
  (h0:∀m∈S_fin,m≠0){m₀:K}(hm₀:m₀∈S_fin):
  let S_norm:Finset K:=S_fin.image (· / m₀)
  have h1:(1:K)∈S_norm:=
   Finset.mem_image.mpr ⟨m₀,hm₀,div_self (h0 m₀ hm₀)⟩
  gfP S S_fin ⟨m₀,hm₀⟩+S.k3D m₀=lwZ S S_norm ⟨1,h1⟩:=by
 dsimp only
 have hm₀_ne:m₀≠0:=h0 m₀ hm₀
 have h1:(1:K)∈S_fin.image (· / m₀):=
  Finset.mem_image.mpr ⟨m₀,hm₀,div_self hm₀_ne⟩
 ext W
 rw[Finsupp.add_apply,lxl S S_fin ⟨m₀,hm₀⟩ W,S.k3E hm₀_ne,
  lw2 S (S_fin.image (· / m₀)) ⟨1,h1⟩ W]
 have hord_div:∀m∈S_fin, -S.k7P W (m/m₀)= -S.k7P W m+S.k7P W m₀:=fun m hm=>by
  unfold k6J.k7P
  rw[div_eq_mul_inv,gfm.k63 W.1 (h0 m hm) (inv_ne_zero hm₀_ne),
   gfm.k62 W.1 m₀];ring
 apply le_antisymm
 · rw[←le_sub_iff_add_le]
   refine Finset.sup'_le _ _ fun m hm=> ?_
   have hmem:m/m₀∈S_fin.image (· / m₀):=Finset.mem_image_of_mem _ hm
   have hle:=Finset.le_sup' (f:=fun u=>max 0 (-S.k7P W u)) hmem
   have hmax:=le_max_right (0:ℤ) (-S.k7P W (m/m₀))
   have hd:=hord_div m hm
   omega
 · refine Finset.sup'_le _ _ fun u hu=> ?_
   obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hu
   rw[hord_div m hm]
   refine max_le ?_ ?_
   · have hle:=Finset.le_sup' (f:=fun x=> -S.k7P W x) hm₀
     omega
   · have hle:=Finset.le_sup' (f:=fun x=> -S.k7P W x) hm
     omega
def gfQ(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (ge2.k1y F) L]
  [IsScalarTower (ge2.k1y F) (RatFunc F) L]
  [IsScalarTower F (ge2.k1y F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty):ge2.Divisor F L:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(ge2.k3D F L m).support)
  (fun v=>S_fin.sup' hne fun m=> -ge2.Place.ord F L v m)
  (fun v hv=>by
   by_contra hnot
   apply hv
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:v∉(ge2.k3D F L m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:ge2.k3D F L m v=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0;simp[ge2.Place.ord]
     · rw[ge2.k3E F L hm0] at h0;rw[h0,neg_zero]
   · obtain⟨m,hm⟩:=hne
     have hm_not:v∉(ge2.k3D F L m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:ge2.k3D F L m v=0:=Finsupp.notMem_support_iff.mp hm_not
     have hord0: -ge2.Place.ord F L v m=0:=by
      by_cases hm0:m=0
      · subst hm0;simp[ge2.Place.ord]
      · rw[ge2.k3E F L hm0] at h0;omega
     rw[←hord0]
     exact Finset.le_sup' (fun m=> -ge2.Place.ord F L v m) hm)
lemma lxj(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (ge2.k1y F) L]
  [IsScalarTower (ge2.k1y F) (RatFunc F) L]
  [IsScalarTower F (ge2.k1y F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty)(v:ge2.Place F L):
  gfQ F L S_fin hne v =
   S_fin.sup' hne fun m=> -ge2.Place.ord F L v m:=rfl
theorem gfR(S:k6J C K)
  (hnoX:lgd S (Xk C K))
  (S_fin:Finset K)(hne:S_fin.Nonempty):
  inter S (gfP S S_fin hne) (gf0 S) =
   ge2.Divisor.deg (RatFunc C) (ge4 C K)
    (gfQ (RatFunc C) (ge4 C K)
     (S_fin.image (toFX C K)) (hne.image (toFX C K))):=by
 refine gfs.li9 S hnoX _ _ fun D hD=> ?_
 rw[lxl,lxj,Finset.sup'_image]
 refine Finset.sup'_congr hne rfl fun m _=> ?_
 rw[Function.comp_apply,gfK S hnoX ⟨D,hD⟩ m]
theorem gfS(S:k6J C K)
  (hnoZ:lgd S (zk C K))
  (S_fin:Finset K)(hne:S_fin.Nonempty):
  let S_fin_sw:Finset (gfr C K):=S_fin
  inter S (gfP S S_fin hne) (gf1 S) =
   ge2.Divisor.deg (RatFunc C) (ge5 C K)
    (gfQ (RatFunc C) (ge5 C K)
     (S_fin_sw.image (toFX C (gfr C K))) (hne.image (toFX C (gfr C K)))):=by
 dsimp only
 have hnoX_sw:lgd (gfr.toSwap S) (Xk C (gfr C K)):=fun P=>by
  change algebraMap (k74 C) (gfr C K) (k74.X0 C)∈P.1 ∨
   (algebraMap (k74 C) (gfr C K) (k74.X0 C))⁻¹∈P.1
  rw[gfr.lgh C K]
  exact hnoZ P
 have h:=gfR (C:=C) (K:=gfr C K) (gfr.toSwap S) hnoX_sw S_fin hne
 have hpx:gf0 (gfr.toSwap S)=gf1 S:=gfr.lgW C K S
 rw[hpx] at h
 exact h
omit [IsAlgClosed C] [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma lxi{R:Subalgebra C K} [IsLocalRing R]
  {x:K}(hx0:x≠0)(hxinv:x⁻¹∈R)
  (hxinv_m:(⟨x⁻¹,hxinv⟩:R)∈maximalIdeal R)
  {q:C[X]}(hq:q≠0):
  IsUnit (⟨(x⁻¹)^q.natDegree*Polynomial.aeval x q,
   lw5 hx0 hxinv q q.natDegree le_rfl⟩:R):=by
 let d:=q.natDegree
 let rev:R:=⟨(x⁻¹)^d*Polynomial.aeval x q,
  lw5 hx0 hxinv q d le_rfl⟩
 let xinvR:R:=⟨x⁻¹,hxinv⟩
 have hsum_eq:rev=algebraMap C R q.leadingCoeff +
   ∑k∈Finset.range d,algebraMap C R (q.coeff k)*xinvR^(d-k):=by
  apply Subtype.ext
  change (x⁻¹)^d*Polynomial.aeval x q =
   algebraMap C K q.leadingCoeff +
   R.val (∑k∈Finset.range d,algebraMap C R (q.coeff k)*xinvR^(d-k))
  rw[map_sum,Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d),Finset.mul_sum,
   Finset.sum_range_succ,add_comm]
  congr 1
  · rw[Algebra.smul_def,Polynomial.leadingCoeff]
    calc (x⁻¹)^d*(algebraMap C K (q.coeff d)*x^d)
      = algebraMap C K (q.coeff d)*((x⁻¹*x)^d):=by rw[mul_pow];ring
     _=algebraMap C K (q.coeff d):=by rw[inv_mul_cancel₀ hx0,one_pow,mul_one]
  · refine Finset.sum_congr rfl fun k hk=> ?_
    have hkd:k≤d:=le_of_lt (Finset.mem_range.mp hk)
    rw[Algebra.smul_def]
    change (x⁻¹)^d*(algebraMap C K (q.coeff k)*x^k) =
     algebraMap C K (q.coeff k)*(x⁻¹)^(d-k)
    calc (x⁻¹)^d*(algebraMap C K (q.coeff k)*x^k)
      = algebraMap C K (q.coeff k)*((x⁻¹)^d*x^k):=by ring
     _=algebraMap C K (q.coeff k)*(x⁻¹)^(d-k):=by
       congr 1
       have hd:d-k+k=d:=Nat.sub_add_cancel hkd
       conv_lhs=>rw[←hd,pow_add,mul_assoc, ←mul_pow,inv_mul_cancel₀ hx0,one_pow,mul_one]
 have htail_m:(∑k∈Finset.range d,algebraMap C R (q.coeff k)*xinvR^(d-k)) ∈
   maximalIdeal R:=by
  refine(maximalIdeal R).sum_mem fun k hk=> ?_
  have hpos:0<d-k:=Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
  exact(maximalIdeal R).mul_mem_left _
   ((maximalIdeal R).pow_mem_of_mem hxinv_m (d-k) (by omega))
 have hlc_u:IsUnit (algebraMap C R q.leadingCoeff):=
  (IsUnit.mk0 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)).map (algebraMap C R)
 have hrev_not_m:rev∉maximalIdeal R:=fun hrev_m=>by
  have hlc_m:algebraMap C R q.leadingCoeff∈maximalIdeal R:=by
   have heq:algebraMap C R q.leadingCoeff =
     rev - ∑k∈Finset.range d,algebraMap C R (q.coeff k)*xinvR^(d-k):=by
    rw[hsum_eq];ring
   rw[heq];exact(maximalIdeal R).sub_mem hrev_m htail_m
  exact(IsLocalRing.maximalIdeal.isMaximal R).ne_top
   (Ideal.eq_top_of_isUnit_mem _ hlc_m hlc_u)
 by_contra hnu
 exact hrev_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
omit [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
theorem lxh {S' : k6J C K}
    (hnoX : lgd S' (Xk C K))
    {S_fin : Finset K} (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {m_star : K} (hm_star : m_star ∈ S_fin)
    {Dm' : S'.Div}
    (hmob : lwQ S' (S_fin.image (· / m_star)) Dm')
    (hbpf : lwP S' (S_fin.image (· / m_star)) Dm')
    {z_i : C} {C_i' : S'.toProjModel.gfg}
    (hG : ge7 S' z_i C_i')
    (lam : ℕ) (g : C[X])
    (hstar_ne : ∃ hmC : m_star ∈ C_i'.1, IsLocalRing.residue C_i'.1 ⟨m_star, hmC⟩ ≠ 0)
    (hpoly : ∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ C_i'.1) (hXC : Xk C K ∈ C_i'.1),
      q.natDegree ≤ lam ∧
      IsLocalRing.residue C_i'.1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q)) :
    inter S' Dm' (Finsupp.single C_i' 1) ≤ (lam : ℤ) := by
  let S_plus := S_fin.image (· / m_star)
  have hm_star_ne0 : m_star ≠ 0 := h0 m_star hm_star
  have hD_nn : 0 ≤ Dm' := hmob.nonneg
  obtain ⟨q_star, hm_star_C, hXC_star, hq_star_deg, hq_star_res⟩ := hpoly m_star hm_star
  obtain ⟨hm_star_C', hres_star_ne0'⟩ := hstar_ne
  have hres_star_ne0 : IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ ≠ 0 := hres_star_ne0'
  have hord_star : S'.k7P C_i' m_star = 0 := by
    have hnn : 0 ≤ S'.k7P C_i' m_star :=
      (gfm.k64 C_i'.1 hm_star_ne0).mpr hm_star_C
    by_contra hne0
    have hpos : 0 < S'.k7P C_i' m_star := by omega
    exact hres_star_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((gfm.k67 C_i'.1 hm_star_ne0).mp hpos).2)
  have hres_aeval : ∀ (hXC : Xk C K ∈ C_i'.1) (p : C[X]),
      IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) p, lw4 hXC p⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) p := by
    intro hXC p
    induction p using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (f₁ + f₂), lw4 hXC (f₁ + f₂)⟩ : C_i'.1) =
          ⟨Polynomial.aeval (Xk C K) f₁, lw4 hXC f₁⟩ +
          ⟨Polynomial.aeval (Xk C K) f₂, lw4 hXC f₂⟩ := Subtype.ext (map_add _ f₁ f₂)
      rw [h1, map_add, map_add, hf₁, hf₂]
    | monomial n c =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (Polynomial.monomial n c),
            lw4 hXC _⟩ : C_i'.1) =
          algebraMap C C_i'.1 c * ⟨Xk C K, hXC⟩ ^ n := Subtype.ext (by
            change Polynomial.aeval (Xk C K) (Polynomial.monomial n c) =
              algebraMap C K c * (Xk C K) ^ n
            rw [Polynomial.aeval_monomial])
      rw [h1, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hq_star_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC_star⟩) q_star ≠ 0 := by
    intro h0_q
    apply hres_star_ne0
    rw [hq_star_res, map_mul, h0_q, mul_zero]
  have hq_star_ne0 : q_star ≠ 0 := fun h0_q => hq_star_res_ne0 (by rw [h0_q, map_zero])
  let d_star : ℕ := q_star.natDegree
  let qK : K := Polynomial.aeval (Xk C K) q_star
  have hqK_in_C : qK ∈ C_i'.1 := lw4 hXC_star q_star
  have hqK_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ ≠ 0 := by
    rw [hres_aeval hXC_star q_star]; exact hq_star_res_ne0
  have hqK_ne0 : qK ≠ 0 := fun h0_q => hqK_res_ne0 (by
    rw [show (⟨qK, hqK_in_C⟩ : C_i'.1) = 0 from Subtype.ext h0_q, map_zero])
  have hqK_ordC : S'.k7P C_i' qK = 0 := by
    have hnn : 0 ≤ S'.k7P C_i' qK :=
      (gfm.k64 C_i'.1 hqK_ne0).mpr hqK_in_C
    by_contra hne0
    have hpos : 0 < S'.k7P C_i' qK := by omega
    exact hqK_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((gfm.k67 C_i'.1 hqK_ne0).mp hpos).2)
  have hDC_zero : Dm' C_i' = 0 := by
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmob.2.2 C_i'
    obtain ⟨m₀, hm₀_mem, rfl⟩ := Finset.mem_image.mp hu₀_mem
    obtain ⟨_, hm₀_C, _, _, _⟩ := hpoly m₀ hm₀_mem
    have hu₀_ne0 : m₀ / m_star ≠ 0 := div_ne_zero (h0 m₀ hm₀_mem) hm_star_ne0
    have hord_m₀ : 0 ≤ S'.k7P C_i' m₀ :=
      (gfm.k64 C_i'.1 (h0 m₀ hm₀_mem)).mpr hm₀_C
    have hord_u₀ : 0 ≤ S'.k7P C_i' (m₀ / m_star) := by
      unfold k6J.k7P
      rw [div_eq_mul_inv, gfm.k63 C_i'.1 (h0 m₀ hm₀_mem) (inv_ne_zero hm_star_ne0),
        gfm.k62 C_i'.1 m_star]
      change 0 ≤ S'.k7P C_i' m₀ + -S'.k7P C_i' m_star
      omega
    rw [Finsupp.add_apply, S'.k3E hu₀_ne0] at hu₀_eq
    have hnn := lu8 hD_nn C_i'
    omega
  have hCi_not_supp : C_i' ∉ Dm'.support := Finsupp.notMem_support_iff.mpr hDC_zero
  let D_q : S'.Div := (d_star : ℤ) • gf0 S' + S'.k3D qK
  have hDq_nn : 0 ≤ D_q := fun W => by
    change (0 : ℤ) ≤ (d_star : ℤ) * gf0 S' W + S'.k3D qK W
    rw [S'.k3E hqK_ne0, lct]
    by_cases hXW : Xk C K ∈ W.1
    · have hqW : qK ∈ W.1 := lw4 hXW q_star
      have hord : 0 ≤ S'.k7P W qK := (gfm.k64 W.1 hqK_ne0).mpr hqW
      have hmax : 0 ≤ max 0 (-S'.k7P W (Xk C K)) := le_max_left 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      nlinarith
    · have hXinvW : (Xk C K)⁻¹ ∈ W.1 := by
        have hlt : S'.k7P W (Xk C K) < 0 := by
          by_contra hge; push Not at hge
          exact hXW ((gfm.k64 W.1 lu2).mp hge)
        have hinv_nn : 0 ≤ S'.k7P W (Xk C K)⁻¹ := by
          unfold k6J.k7P at hlt ⊢
          rw [gfm.k62 W.1 (Xk C K)]; omega
        exact (gfm.k64 W.1 (inv_ne_zero lu2)).mp hinv_nn
      have hrevW : (Xk C K)⁻¹ ^ d_star * qK ∈ W.1 :=
        lw5 lu2 hXinvW q_star d_star le_rfl
      have hord_rev : 0 ≤ S'.k7P W ((Xk C K)⁻¹ ^ d_star * qK) :=
        (gfm.k64 W.1
          (mul_ne_zero (pow_ne_zero d_star (inv_ne_zero lu2)) hqK_ne0)).mpr hrevW
      have hord_pow : ∀ n : ℕ, S'.k7P W ((Xk C K)⁻¹ ^ n) = -(n : ℤ) * S'.k7P W (Xk C K) := by
        intro n; induction n with
        | zero =>
          rw [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
          exact gfm.k66 W.1
        | succ k ih =>
          rw [pow_succ]
          unfold k6J.k7P at ih ⊢
          rw [gfm.k63 W.1 (pow_ne_zero k (inv_ne_zero lu2))
            (inv_ne_zero lu2), gfm.k62 W.1 (Xk C K), ih]
          push_cast; ring
      have hord_exp : S'.k7P W ((Xk C K)⁻¹ ^ d_star * qK) =
          -(d_star : ℤ) * S'.k7P W (Xk C K) + S'.k7P W qK := by
        have h1 : S'.k7P W ((Xk C K)⁻¹ ^ d_star * qK) =
            S'.k7P W ((Xk C K)⁻¹ ^ d_star) + S'.k7P W qK :=
          gfm.k63 W.1 (pow_ne_zero d_star (inv_ne_zero lu2)) hqK_ne0
        rw [h1, hord_pow d_star]
      have hmax : -S'.k7P W (Xk C K) ≤ max 0 (-S'.k7P W (Xk C K)) := le_max_right 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      dsimp only [Xk] at hord_exp hmax
      nlinarith
  have hAC_not_supp : C_i' ∉ (gf0 S').support := by
    have hnv : ¬ (S'.k7P C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.k7P C_i' (Xk C K - algebraMap C K c₀)) := by
      rw [lvy S' geV.liu hnoX C_i',
        lgY S', hG.2]; omega
    push Not at hnv
    have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
    dsimp only [Xk] at hnv h0'
    rw [Finsupp.notMem_support_iff, lct]; omega
  have hDq_C_not_supp : C_i' ∉ D_q.support := by
    rw [Finsupp.notMem_support_iff]
    dsimp only [D_q]
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hAC_not_supp,
      smul_eq_mul, mul_zero, zero_add, S'.k3E hqK_ne0, hqK_ordC]
  have hDq_inter : inter S' D_q (Finsupp.single C_i' 1) = (d_star : ℤ) := by
    dsimp only [D_q]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      laz S' qK, hG.2, mul_one, add_zero]
  have hW_ne_C : ∀ W ∈ Dm'.support, W ≠ C_i' := fun W hW hEq => hCi_not_supp (hEq ▸ hW)
  let pts : Finset S'.toProjModel.k6E :=
    Dm'.support.attach.biUnion fun W => (lap S' (hW_ne_C W.1 W.2)).toFinset
  have hpts_onC : ∀ Q ∈ pts, Q.k7O C_i' := fun Q hQ => by
    obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
    exact ((lap S' (hW_ne_C W.1 W.2)).mem_toFinset.mp hQW).2
  let lwM : S'.toProjModel.k6E → ℤ := fun Q =>
    ∑ W ∈ Dm'.support, Dm' W * (laJ S' Q W C_i' : ℤ)
  have hinter_eq : inter S' Dm' (Finsupp.single C_i' 1) = ∑ Q ∈ pts, lwM Q := by
    rw [laD, Finsupp.sum]
    have h1 : ∀ W ∈ Dm'.support,
        Dm' W * la0 S' W C_i' = ∑ Q ∈ pts, Dm' W * (laJ S' Q W C_i' : ℤ) := fun W hW => by
      have hne := hW_ne_C W hW
      rw [la8 S' hne, ← Finset.mul_sum]
      congr 1
      have hsub : (lap S' hne).toFinset ⊆ pts := fun Q hQ =>
        Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩
      rw [la3 S' hne pts (fun Q hQW hQC =>
        hsub ((lap S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hcost_bound : ∀ Q ∈ pts,
      (Xk C K ∈ Q.1 → lwM Q ≤ ∑ W ∈ D_q.support, D_q W * (laJ S' Q W C_i' : ℤ)) ∧
      (Xk C K ∉ Q.1 → lwM Q + (d_star : ℤ) ≤ (lam : ℤ)) := fun Q hQ => by
    have hQC : Q.k7O C_i' := hpts_onC Q hQ
    obtain ⟨uQ, huQ_mem, huQ_mult0⟩ := hbpf Q
    obtain ⟨mQ, hmQ_mem, rfl⟩ := Finset.mem_image.mp huQ_mem
    have hmQ_ne0 : mQ ≠ 0 := h0 mQ hmQ_mem
    have huQ_ne0 : mQ / m_star ≠ 0 := div_ne_zero hmQ_ne0 hm_star_ne0
    have huQ_zero : ∀ W : S'.toProjModel.gfg, Q.k7O W → (Dm' + S'.k3D (mQ / m_star)) W = 0 :=
      (lwS S' Q (hmob.2.1 (mQ / m_star) huQ_mem).2).mp huQ_mult0
    have hord_inv : ∀ W : S'.toProjModel.gfg, Q.k7O W → S'.k7P W (mQ / m_star)⁻¹ = Dm' W := fun W hQW => by
      have h0' := huQ_zero W hQW
      rw [Finsupp.add_apply, S'.k3E huQ_ne0] at h0'
      have hinv : S'.k7P W (mQ / m_star)⁻¹ = -S'.k7P W (mQ / m_star) :=
        gfm.k62 W.1 (mQ / m_star)
      omega
    have huQinv_in : (mQ / m_star)⁻¹ ∈ Q.1 := by
      obtain ⟨j, m, hm, hO⟩ := Q.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S'.toProjModel.k6K j) K := S'.toProjModel.k6M j
      have hleA : S'.toProjModel.k6K j ≤ Q.1 := hO.symm ▸ fun x hx => k7z _ m hx
      obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := S'.toProjModel.k6K j) (mQ / m_star)⁻¹
      rw [← hrs]
      by_cases hr0 : r.1 = 0
      · change r.1 / s.1 ∈ Q.1; rw [hr0, zero_div]; exact Q.1.zero_mem
      · have hs0 : s.1 ≠ 0 := fun h0' => nonZeroDivisors.ne_zero hs (Subtype.ext h0')
        have hsn : (⟨s.1, hleA s.2⟩ : Q.1) ≠ 0 := fun h0' => hs0 (congr_arg Subtype.val h0')
        refine k8i S' Q (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
        intro W hQW
        have hnn : 0 ≤ S'.k7P W (mQ / m_star)⁻¹ := by rw [hord_inv W hQW]; exact lu8 hD_nn W
        rw [← hrs] at hnn
        change 0 ≤ S'.k7P W (r.1 / s.1) at hnn
        unfold k6J.k7P at hnn ⊢
        rw [div_eq_mul_inv, gfm.k63 W.1 hr0 (inv_ne_zero hs0),
          gfm.k62 W.1 s.1] at hnn
        dsimp only; omega
    let uinv : Q.1 := ⟨(mQ / m_star)⁻¹, huQinv_in⟩
    have huinv0 : uinv ≠ 0 := fun h => inv_ne_zero huQ_ne0 (congr_arg Subtype.val h)
    have huinv_ordC : S'.k7P C_i' uinv.1 = 0 := by rw [hord_inv C_i' hQC, hDC_zero]
    have hT : ∀ W : S'.toProjModel.gfg, Q.k7O W → S'.k7P W uinv.1 ≠ 0 → W ∈ Dm'.support :=
      fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [← hord_inv W hQW]; exact hne0)
    have hlen_eq : (k4H Q.1 uinv (kZy S' Q C_i') : ℤ) = lwM Q := by
      rw [laK S' Q C_i' hQC huinv0 huinv_ordC Dm'.support hT]
      refine Finset.sum_congr rfl fun W hW => ?_
      by_cases hQW : Q.k7O W
      · rw [hord_inv W hQW]
      · rw [laP S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
    obtain ⟨qQ, hmQ_C, hXC, hqQ_deg, hqQ_res⟩ := hpoly mQ hmQ_mem
    have hord_mQ : S'.k7P C_i' mQ = 0 := by
      have h1 : S'.k7P C_i' (mQ / m_star)⁻¹ = -(S'.k7P C_i' mQ - S'.k7P C_i' m_star) := by
        unfold k6J.k7P
        rw [gfm.k62 C_i'.1 (mQ / m_star), div_eq_mul_inv,
          gfm.k63 C_i'.1 hmQ_ne0 (inv_ne_zero hm_star_ne0),
          gfm.k62 C_i'.1 m_star]; ring
      have h2 := huinv_ordC
      change S'.k7P C_i' (mQ / m_star)⁻¹ = 0 at h2
      omega
    have hres_mQ_ne0 : IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ ≠ 0 := fun h0' => by
      have hpos : 0 < S'.k7P C_i' mQ :=
        (gfm.k67 C_i'.1 hmQ_ne0).mpr ⟨hmQ_C, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
      omega
    have hqQ_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ ≠ 0 := by
      intro h0'
      apply hres_mQ_ne0
      rw [hqQ_res, map_mul, h0', mul_zero]
    have hres_uinv_mul_mQ : IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
        IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ := by
      have heq : (⟨uinv.1, hQC uinv.2⟩ : C_i'.1) * ⟨mQ, hmQ_C⟩ = ⟨m_star, hm_star_C⟩ := Subtype.ext (by
        change (mQ / m_star)⁻¹ * mQ = m_star
        field_simp [hmQ_ne0, hm_star_ne0])
      rw [← map_mul, heq]
    have hres_qQ_eq : IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) qQ, lw4 hXC qQ⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := hres_aeval hXC qQ
    have hres_qstar_eq : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := hres_aeval hXC q_star
    have hcop_uinv := lsp S' C_i' hQC huinv0 huinv_ordC
    constructor
    ·
      intro hXQ
      let qQQ : Q.1 := ⟨Polynomial.aeval (Xk C K) qQ, lw4 hXQ qQ⟩
      let qSQ : Q.1 := ⟨qK, lw4 hXQ q_star⟩
      have hqQQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ ≠ 0 := by
        have heq : (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = ⟨Polynomial.aeval (Xk C K) qQ, lw4 hXC qQ⟩ := rfl
        rw [heq, hres_qQ_eq]; exact hqQ_res_ne0
      have hqQQ_ne0_K : qQQ.1 ≠ 0 := fun h0' => hqQQ_res_ne0 (by
        rw [show (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hqQQ0 : qQQ ≠ 0 := fun h => hqQQ_ne0_K (congr_arg Subtype.val h)
      have hqQQ_ordC : S'.k7P C_i' qQQ.1 = 0 := by
        have hnn : 0 ≤ S'.k7P C_i' qQQ.1 :=
          (gfm.k64 C_i'.1 hqQQ_ne0_K).mpr (hQC qQQ.2)
        by_contra hne0
        have hpos : 0 < S'.k7P C_i' qQQ.1 := by omega
        exact hqQQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((gfm.k67 C_i'.1 hqQQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * qQQ - qSQ ∈ Ideal.span ({kZy S' Q C_i'} : Set Q.1) := by
        rw [← k8z S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * qQQ - qSQ) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨qQQ.1, hQC qQQ.2⟩ - ⟨qK, hqK_in_C⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ -
            IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hres_uinv_mul_mQ]; exact congr_arg _ hres_qQ_eq
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hq_star_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hres_qstar_eq, ← hqQ_res]
      have hcop_qQQ := lsp S' C_i' hQC hqQQ0 hqQQ_ordC
      have hle_len : k4H Q.1 uinv (kZy S' Q C_i') ≤
          k4H Q.1 qSQ (kZy S' Q C_i') := by
        calc k4H Q.1 uinv (kZy S' Q C_i')
            ≤ k4H Q.1 uinv (kZy S' Q C_i') +
                k4H Q.1 qQQ (kZy S' Q C_i') := Nat.le_add_right _ _
          _ = k4H Q.1 (uinv * qQQ) (kZy S' Q C_i') :=
                (k4J huinv0 hqQQ0 (k8x S' Q C_i') hcop_uinv hcop_qQQ).symm
          _ = k4H Q.1 qSQ (kZy S' Q C_i') := lwW hdiff_in
      have hqSQ0 : qSQ ≠ 0 := fun h => hqK_ne0 (congr_arg Subtype.val h)
      have hDq_eq_ord : ∀ W : S'.toProjModel.gfg, Q.k7O W → D_q W = S'.k7P W qK := fun W hQW => by
        dsimp only [D_q]
        have hXW : Xk C K ∈ W.1 := hQW hXQ
        have hordX_nn : 0 ≤ S'.k7P W (Xk C K) :=
          (gfm.k64 W.1 lu2).mpr hXW
        rw [Finsupp.add_apply, Finsupp.smul_apply, lct, S'.k3E hqK_ne0]
        dsimp only [Xk] at hordX_nn
        rw [max_eq_left (by omega), smul_eq_mul, mul_zero, zero_add]
      have hT_q : ∀ W : S'.toProjModel.gfg, Q.k7O W → S'.k7P W qSQ.1 ≠ 0 → W ∈ D_q.support :=
        fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [hDq_eq_ord W hQW]; exact hne0)
      have hq_len_sum := laK S' Q C_i' hQC hqSQ0 hqK_ordC D_q.support hT_q
      have hsum_eq : ∑ W ∈ D_q.support, S'.k7P W qSQ.1 * (laJ S' Q W C_i' : ℤ) =
          ∑ W ∈ D_q.support, D_q W * (laJ S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.k7O W
        · rw [hDq_eq_ord W hQW]
        · rw [laP S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hlen_eq, ← hsum_eq, ← hq_len_sum]
      exact_mod_cast hle_len
    ·
      intro hXnotQ
      obtain ⟨x, hx_form, hmax⟩ := lvm hnoX hG Q hQC
      have hx_inv : x.1 = (Xk C K)⁻¹ := by
        rcases hx_form with ⟨x₀, hx₀⟩ | hinv
        · exfalso; apply hXnotQ
          have h1 : Xk C K = x.1 + algebraMap C K x₀ := by rw [hx₀]; ring
          rw [h1]; exact Q.1.add_mem x.2 (Q.1.algebraMap_mem x₀)
        · exact hinv
      have hx0 : x ≠ 0 := fun h => inv_ne_zero lu2 (hx_inv ▸ congr_arg Subtype.val h)
      have hx_ordC : S'.k7P C_i' x.1 = 0 := by
        have h1 : S'.k7P C_i' (Xk C K) = 0 := by
          have hnv : ¬ (S'.k7P C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.k7P C_i' (Xk C K - algebraMap C K c₀)) := by
            rw [lvy S' geV.liu hnoX C_i',
              lgY S', hG.2]; omega
          push Not at hnv
          have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'; omega
        unfold k6J.k7P at h1 ⊢
        rw [hx_inv, gfm.k62 C_i'.1 (Xk C K), h1, neg_zero]
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := hx_inv ▸ x.2
      have hxinv_m : (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1) ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := lve hnot
        rw [show (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1).1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      let d := qQ.natDegree
      let revQ : Q.1 := ⟨(Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ,
        lw5 lu2 hXinvQ qQ d le_rfl⟩
      let revS : Q.1 := ⟨(Xk C K)⁻¹ ^ d_star * qK,
        lw5 lu2 hXinvQ q_star d_star le_rfl⟩
      have hrevS_u : IsUnit revS := lxi lu2 hXinvQ hxinv_m hq_star_ne0
      have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun h0' => by
        have hpos : 0 < S'.k7P C_i' x.1 :=
          (gfm.k67 C_i'.1 (fun h => hx0 (Subtype.ext h))).mpr
            ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
        omega
      have hrevQ_res : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
        have heq : (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d * ⟨Polynomial.aeval (Xk C K) qQ, lw4 hXC qQ⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ =
            x.1 ^ d * Polynomial.aeval (Xk C K) qQ; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qQ_eq]
      have hrevS_res : IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := by
        have heq : (⟨revS.1, hQC revS.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d_star * ⟨qK, hqK_in_C⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d_star * qK = x.1 ^ d_star * qK; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qstar_eq]
      have hrevQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ ≠ 0 := by
        rw [hrevQ_res]; exact mul_ne_zero (pow_ne_zero d hx_res_ne0) hqQ_res_ne0
      have hrevQ_ne0_K : revQ.1 ≠ 0 := fun h0' => hrevQ_res_ne0 (by
        rw [show (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hrevQ0 : revQ ≠ 0 := fun h => hrevQ_ne0_K (congr_arg Subtype.val h)
      have hrevQ_ordC : S'.k7P C_i' revQ.1 = 0 := by
        have hnn : 0 ≤ S'.k7P C_i' revQ.1 :=
          (gfm.k64 C_i'.1 hrevQ_ne0_K).mpr (hQC revQ.2)
        by_contra hne0
        have hpos : 0 < S'.k7P C_i' revQ.1 := by omega
        exact hrevQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((gfm.k67 C_i'.1 hrevQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * revQ * x ^ d_star - x ^ d * revS ∈
          Ideal.span ({kZy S' Q C_i'} : Set Q.1) := by
        rw [← k8z S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * revQ * x ^ d_star - x ^ d * revS) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨revQ.1, hQC revQ.2⟩ * ⟨x.1, hQC x.2⟩ ^ d_star -
            ⟨x.1, hQC x.2⟩ ^ d * ⟨revS.1, hQC revS.2⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star -
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
            IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hres_uinv_mul_mQ, hrevQ_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hq_star_res]
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hrevS_res, ← hqQ_res]
      have hcop_revQ := lsp S' C_i' hQC hrevQ0 hrevQ_ordC
      have hcop_x := lsp S' C_i' hQC hx0 hx_ordC
      have hcop_pow : ∀ n : ℕ, ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (x ^ n ∈ q ∧ kZy S' Q C_i' ∈ q) := fun n q hqp hqh ⟨hpow, hloc⟩ =>
        hcop_x q hqh ⟨hqp.mem_of_pow_mem n hpow, hloc⟩
      have hcop_uinv_revQ : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (uinv * revQ ∈ q ∧ kZy S' Q C_i' ∈ q) := fun q hqp hqh ⟨hmul, hloc⟩ => by
        rcases hqp.mem_or_mem hmul with hu | hr
        · exact hcop_uinv q hqh ⟨hu, hloc⟩
        · exact hcop_revQ q hqh ⟨hr, hloc⟩
      have hcop_revS : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (revS ∈ q ∧ kZy S' Q C_i' ∈ q) := fun q hqp _ ⟨hmem, _⟩ =>
        hqp.ne_top (Ideal.eq_top_of_isUnit_mem q hmem hrevS_u)
      have hlen_x : k4H Q.1 x (kZy S' Q C_i') = 1 := by
        rw [k4I]; exact k4K hmax
      have hlen_revS : k4H Q.1 revS (kZy S' Q C_i') = 0 := by
        unfold k4H
        have htop : Ideal.span ({revS, kZy S' Q C_i'} : Set Q.1) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hrevS_u
        rw [htop]
        have : Subsingleton (Q.1 ⧸ (⊤ : Ideal Q.1)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
      have hle_d : k4H Q.1 uinv (kZy S' Q C_i') + d_star ≤ d := by
        calc k4H Q.1 uinv (kZy S' Q C_i') + d_star
            ≤ (k4H Q.1 uinv (kZy S' Q C_i') +
                k4H Q.1 revQ (kZy S' Q C_i')) +
                d_star * k4H Q.1 x (kZy S' Q C_i') := by
                rw [hlen_x, mul_one]; omega
          _ = k4H Q.1 (uinv * revQ) (kZy S' Q C_i') +
                k4H Q.1 (x ^ d_star) (kZy S' Q C_i') := by
                rw [k4J huinv0 hrevQ0 (k8x S' Q C_i') hcop_uinv hcop_revQ,
                  lwX hx0 (k8x S' Q C_i') hcop_x d_star]
          _ = k4H Q.1 (uinv * revQ * x ^ d_star) (kZy S' Q C_i') :=
                (k4J (mul_ne_zero huinv0 hrevQ0) (pow_ne_zero d_star hx0)
                  (k8x S' Q C_i') hcop_uinv_revQ (hcop_pow d_star)).symm
          _ = k4H Q.1 (x ^ d * revS) (kZy S' Q C_i') :=
                lwW hdiff_in
          _ = k4H Q.1 (x ^ d) (kZy S' Q C_i') +
                k4H Q.1 revS (kZy S' Q C_i') :=
                k4J (pow_ne_zero d hx0) hrevS_u.ne_zero
                  (k8x S' Q C_i') (hcop_pow d) hcop_revS
          _ = d := by
                rw [lwX hx0 (k8x S' Q C_i') hcop_x d,
                  hlen_x, mul_one, hlen_revS, add_zero]
      rw [← hlen_eq]
      exact_mod_cast le_trans hle_d hqQ_deg
  let finPts : Finset S'.toProjModel.k6E := pts.filter fun Q => Xk C K ∈ Q.1
  let infPts : Finset S'.toProjModel.k6E := pts.filter fun Q => Xk C K ∉ Q.1
  have hfin_sum_le : ∑ Q ∈ finPts, lwM Q ≤ (d_star : ℤ) := by
    calc ∑ Q ∈ finPts, lwM Q
        ≤ ∑ Q ∈ finPts, ∑ W ∈ D_q.support, D_q W * (laJ S' Q W C_i' : ℤ) :=
          Finset.sum_le_sum fun Q hQ => (hcost_bound Q (Finset.mem_filter.mp hQ).1).1
            (Finset.mem_filter.mp hQ).2
      _ = ∑ W ∈ D_q.support, D_q W * ∑ Q ∈ finPts, (laJ S' Q W C_i' : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ W ∈ D_q.support, D_q W * la0 S' W C_i' := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hW_nn : 0 ≤ D_q W := lu8 hDq_nn W
          have hne : W ≠ C_i' := fun hEq => hDq_C_not_supp (hEq ▸ hW)
          rw [la8 S' hne]
          refine mul_le_mul_of_nonneg_left ?_ hW_nn
          let comm := (lap S' hne).toFinset
          rw [la3 S' hne (finPts ∪ comm)
            (fun Q hQW hQC => Finset.mem_union_right _
              ((lap S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = inter S' D_q (Finsupp.single C_i' 1) := by rw [laD, Finsupp.sum]
      _ = (d_star : ℤ) := hDq_inter
  have hinf_card_le : infPts.card ≤ 1 := by
    have hA_ge : ∀ Q ∈ infPts, (1 : ℤ) ≤ ∑ W ∈ (gf0 S').support,
        gf0 S' W * (laJ S' Q W C_i' : ℤ) := fun Q hQ => by
      have hQ_pts : Q ∈ pts := (Finset.mem_filter.mp hQ).1
      have hQC : Q.k7O C_i' := hpts_onC Q hQ_pts
      have hXnotQ : Xk C K ∉ Q.1 := (Finset.mem_filter.mp hQ).2
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := (hnoX Q).resolve_left hXnotQ
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinvQ⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero lu2 (congr_arg Subtype.val h)
      have hxinv_m : xinv ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := lve hnot
        rw [show xinv.1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      have hxinv_ordC : S'.k7P C_i' xinv.1 = 0 := by
        have hnv : ¬ (S'.k7P C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.k7P C_i' (Xk C K - algebraMap C K c₀)) := by
          rw [lvy S' geV.liu hnoX C_i',
            lgY S', hG.2]; omega
        push Not at hnv
        have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
        have hordX : S'.k7P C_i' (Xk C K) = 0 := by omega
        rw [show S'.k7P C_i' xinv.1 = -S'.k7P C_i' (Xk C K) from
          gfm.k62 C_i'.1 (Xk C K), hordX, neg_zero]
      have hT : ∀ W : S'.toProjModel.gfg, Q.k7O W → S'.k7P W xinv.1 ≠ 0 →
          W ∈ (gf0 S').support := fun W hQW hne0 => by
        have hnn : 0 ≤ S'.k7P W xinv.1 :=
          (gfm.k64 W.1 (inv_ne_zero lu2)).mpr (hQW hXinvQ)
        have hord : S'.k7P W xinv.1 = -S'.k7P W (Xk C K) :=
          gfm.k62 W.1 (Xk C K)
        dsimp only [Xk] at hord
        exact Finsupp.mem_support_iff.mpr (by rw [lct]; omega)
      have hlen_sum := laK S' Q C_i' hQC hxinv0 hxinv_ordC (gf0 S').support hT
      have hsum_eq : ∑ W ∈ (gf0 S').support, S'.k7P W xinv.1 * (laJ S' Q W C_i' : ℤ) =
          ∑ W ∈ (gf0 S').support, gf0 S' W * (laJ S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.k7O W
        · have hnn : 0 ≤ S'.k7P W xinv.1 :=
            (gfm.k64 W.1 (inv_ne_zero lu2)).mpr (hQW hXinvQ)
          have hord : S'.k7P W xinv.1 = -S'.k7P W (Xk C K) :=
            gfm.k62 W.1 (Xk C K)
          dsimp only [Xk] at hord
          rw [lct, ← hord, max_eq_right hnn]
        · rw [laP S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hsum_eq, ← hlen_sum]
      have hcop := lsp S' C_i' hQC hxinv0 hxinv_ordC
      have hI_le : Ideal.span ({xinv, kZy S' Q C_i'} : Set Q.1) ≤ maximalIdeal Q.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hxinv_m, IsLocalRing.le_maximalIdeal
          (k8z S' Q C_i' hQC ▸ (k8H S' Q C_i' hQC).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({xinv, kZy S' Q C_i'} : Set Q.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := k4t.k4G hxinv0 hcop
      have hne0 : Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, kZy S' Q C_i'} : Set Q.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, kZy S' Q C_i'} : Set Q.1))).toNat ≠ 0 :=
        fun h0' => hne0 ((ENat.toNat_eq_zero.mp h0').resolve_right hlen_ne)
      unfold k4H; omega
    have hsum_le_1 : (infPts.card : ℤ) ≤ inter S' (gf0 S') (Finsupp.single C_i' 1) := by
      calc (infPts.card : ℤ) = ∑ _ ∈ infPts, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ infPts, ∑ W ∈ (gf0 S').support,
              gf0 S' W * (laJ S' Q W C_i' : ℤ) := Finset.sum_le_sum hA_ge
        _ = ∑ W ∈ (gf0 S').support, gf0 S' W *
              ∑ Q ∈ infPts, (laJ S' Q W C_i' : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ W ∈ (gf0 S').support, gf0 S' W * la0 S' W C_i' := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hW_nn : 0 ≤ gf0 S' W := by rw [lct]; exact le_max_left 0 _
            have hne : W ≠ C_i' := fun hEq => hAC_not_supp (hEq ▸ hW)
            rw [la8 S' hne]
            refine mul_le_mul_of_nonneg_left ?_ hW_nn
            let comm := (lap S' hne).toFinset
            rw [la3 S' hne (infPts ∪ comm)
              (fun Q hQW hQC => Finset.mem_union_right _
                ((lap S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = inter S' (gf0 S') (Finsupp.single C_i' 1) := by
            rw [laD, Finsupp.sum]
    rw [hG.2] at hsum_le_1; omega
  rw [hinter_eq, ← Finset.sum_filter_add_sum_filter_not pts (fun Q => Xk C K ∈ Q.1) lwM]
  change ∑ Q ∈ finPts, lwM Q + ∑ Q ∈ infPts, lwM Q ≤ (lam : ℤ)
  have hd_star_le : (d_star : ℤ) ≤ (lam : ℤ) := by exact_mod_cast hq_star_deg
  by_cases hinf0 : infPts = ∅
  · rw [hinf0, Finset.sum_empty, add_zero]; linarith
  · obtain ⟨Q_inf, hQ_inf⟩ := Finset.nonempty_iff_ne_empty.mpr hinf0
    have hinf_eq : infPts = {Q_inf} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ_inf, fun Q hQ =>
        Finset.card_le_one.mp hinf_card_le Q hQ Q_inf hQ_inf⟩
    rw [hinf_eq, Finset.sum_singleton]
    have hinf_le := (hcost_bound Q_inf (Finset.mem_filter.mp hQ_inf).1).2
      (Finset.mem_filter.mp hQ_inf).2
    linarith
omit [FiniteDimensional (k74 C) K] [Algebra.IsSeparable (k74 C) K] in
theorem lxn {S : k6J C K}
    (hnoX : lgd S (Xk C K)) (hnoZ : lgd S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.gfg)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, ge7 S (z i) (C_i i))
    (lam : ℕ)
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q))) :
    let D_S := gfP S S_fin hne
    ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S D_S D_S ∧
      ∑ i ∈ I, inter S D_S (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
  dsimp only
  have ⟨m_base, hm_base⟩ := hne
  have hm_base_ne : m_base ≠ 0 := h0 m_base hm_base
  let S_0 : Finset K := S_fin.image (· / m_base)
  have h1_0 : (1 : K) ∈ S_0 := Finset.mem_image.mpr ⟨m_base, hm_base, div_self hm_base_ne⟩
  have h0_0 : ∀ u ∈ S_0, u ≠ 0 := fun u hu => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    exact div_ne_zero (h0 m hm) hm_base_ne
  have k5r : ∀ (n : ℕ) (S_cur : k6J C K) (Dm : S_cur.Div)
      (C_cur : ι → S_cur.toProjModel.gfg),
      lgd S_cur (Xk C K) →
      lgd S_cur (zk C K) →
      lwQ S_cur S_0 Dm →
      (inter S_cur Dm Dm).toNat ≤ n →
      (∀ i ∈ I, ge7 S_cur (z i) (C_cur i)) →
      (∀ i ∈ I, ∃ g : C[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_cur i).1, IsLocalRing.residue (C_cur i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_cur i).1) (hXC : Xk C K ∈ (C_cur i).1),
          q.natDegree ≤ lam ∧
          IsLocalRing.residue (C_cur i).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_cur i).1 ⟨Xk C K, hXC⟩) (g * q))) →
      ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S_cur Dm Dm ∧
        ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) ≤
          (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S_cur Dm C_cur hnoX_c hnoZ_c hmob_c hle_n hG_c hpoly_c
      have hself_nn : 0 ≤ inter S_cur Dm Dm := lwU S_cur hmob_c
      by_cases hbpf : lwP S_cur S_0 Dm
      · refine ⟨0, by simpa using hself_nn, ?_⟩
        rw [Nat.cast_zero, add_zero]
        calc ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1)
            ≤ ∑ _ ∈ I, (lam : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨g, ⟨m_star, hm_star, hm_star_C, hres_star⟩, hpoly_i⟩ := hpoly_c i hi
              have hm_star_ne : m_star ≠ 0 := h0 m_star hm_star
              let u_star : K := m_star / m_base
              have hu_star_ne : u_star ≠ 0 := div_ne_zero hm_star_ne hm_base_ne
              let D_plus : S_cur.Div := Dm + S_cur.k3D u_star
              have hdiv_shift : ∀ m ∈ S_fin,
                  D_plus + S_cur.k3D (m / m_star) = Dm + S_cur.k3D (m / m_base) := fun m hm => by
                dsimp only [D_plus, u_star]
                have hm_ne : m ≠ 0 := h0 m hm
                have hmul : (m_star / m_base) * (m / m_star) = m / m_base := by
                  field_simp [hm_star_ne, hm_base_ne]
                have hp : S_cur.k3D (m_star / m_base) + S_cur.k3D (m / m_star) =
                    S_cur.k3D (m / m_base) := by
                  ext W
                  rw [Finsupp.add_apply, S_cur.k3E hu_star_ne,
                    S_cur.k3E (div_ne_zero hm_ne hm_star_ne),
                    S_cur.k3E (div_ne_zero hm_ne hm_base_ne), ← hmul]
                  exact (gfm.k63 W.1 hu_star_ne (div_ne_zero hm_ne hm_star_ne)).symm
                rw [add_assoc, hp]
              have hmob_plus : lwQ S_cur (S_fin.image (· / m_star)) D_plus := by
                refine ⟨Finset.mem_image.mpr ⟨m_star, hm_star, div_self hm_star_ne⟩, ?_, ?_⟩
                · intro u hu
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
                  rw [hdiv_shift m hm]
                  exact ⟨div_ne_zero (h0 m hm) hm_star_ne,
                    (hmob_c.2.1 (m / m_base) (Finset.mem_image_of_mem _ hm)).2⟩
                · intro W
                  obtain ⟨v, hv_mem, hv0⟩ := hmob_c.2.2 W
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                  refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                  rw [hdiv_shift m hm]; exact hv0
              have hbpf_plus : lwP S_cur (S_fin.image (· / m_star)) D_plus := fun Q => by
                obtain ⟨v, hv_mem, hv0⟩ := hbpf Q
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                rw [hdiv_shift m hm]; exact hv0
              have hinter_eq : inter S_cur Dm (Finsupp.single (C_cur i) 1) =
                  inter S_cur D_plus (Finsupp.single (C_cur i) 1) := by
                dsimp only [D_plus]
                rw [map_add, LinearMap.add_apply, laz S_cur u_star, add_zero]
              rw [hinter_eq]
              exact lxh hnoX_c h0 hm_star
                hmob_plus hbpf_plus (hG_c i hi) lam g ⟨hm_star_C, hres_star⟩ hpoly_i
          _ = (I.card : ℤ) * (lam : ℤ) := by simp
      · unfold lwP at hbpf; push Not at hbpf
        obtain ⟨Q, hQ⟩ := hbpf
        have hbase : ∀ u ∈ S_0, 1 ≤ lwR S_cur Q (Dm + S_cur.k3D u) := fun u hu => by
          have := hQ u hu; omega
        obtain ⟨hbQ_ge1, hmob', hself', hcurve⟩ := lwY S_cur S_0 Dm hmob_c Q hbase
        let S' := k89 S_cur Q
        let hdom := k9e S_cur Q
        let bQ : ℕ := S_0.inf' ⟨1, hmob_c.1⟩ fun u => lwR S_cur Q (Dm + S_cur.k3D u)
        let Dm' : S'.Div := k8J S' S_cur Dm - (bQ : ℤ) • Finsupp.single (k9n S_cur Q) 1
        let C_next : ι → S'.toProjModel.gfg := fun i => laa S' S_cur hdom (C_cur i)
        have hself'_nn : 0 ≤ inter S' Dm' Dm' := lwU S' hmob'
        have hbQ_sq_ge : (1 : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
        have hlt_n : (inter S' Dm' Dm').toNat < n := by
          have hlt_z : inter S' Dm' Dm' < inter S_cur Dm Dm := by linarith
          omega
        have hnoX' : lgd S' (Xk C K) := lvH hnoX_c Q
        have hnoZ' : lgd S' (zk C K) := lvH hnoZ_c Q
        have hG' : ∀ i ∈ I, ge7 S' (z i) (C_next i) := fun i hi =>
          lwV hnoX_c Q (hG_c i hi)
        have hpoly' : ∀ i ∈ I, ∃ g : C[X],
            (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_next i).1, IsLocalRing.residue (C_next i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
            (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_next i).1) (hXC : Xk C K ∈ (C_next i).1),
              q.natDegree ≤ lam ∧
              IsLocalRing.residue (C_next i).1 ⟨m, hmC⟩ =
                Polynomial.aeval (IsLocalRing.residue (C_next i).1 ⟨Xk C K, hXC⟩) (g * q)) := fun i hi => by
          obtain ⟨g, hstar_i, hpoly_i⟩ := hpoly_c i hi
          have hval : (C_next i).1 = (C_cur i).1 := lad S' S_cur hdom (C_cur i)
          have htrans_all : ∀ (R₁ R₂ : Subalgebra C K) (_ : R₁ = R₂)
              [IsLocalRing R₁] [IsLocalRing R₂],
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₂, IsLocalRing.residue R₂ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₂) (hXC : Xk C K ∈ R₂),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₂ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₂ ⟨Xk C K, hXC⟩) (g * q))) →
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₁, IsLocalRing.residue R₁ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₁) (hXC : Xk C K ∈ R₁),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₁ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₁ ⟨Xk C K, hXC⟩) (g * q))) := by
            rintro R₁ R₂ rfl _ _ h; exact h
          exact ⟨g, htrans_all (C_next i).1 (C_cur i).1 hval ⟨hstar_i, hpoly_i⟩⟩
        obtain ⟨B', hB'_le, hsum'⟩ := ih (inter S' Dm' Dm').toNat hlt_n S' Dm' C_next
          hnoX' hnoZ' hmob' le_rfl hG' hpoly'
        have hmult_le_one : ∀ i ∈ I, k9H Q.1 (kZy S_cur Q (C_cur i)) ≤ 1 := fun i hi => by
          by_cases hQC : Q.k7O (C_cur i)
          · have hsm := lvl hnoX_c (hG_c i hi) Q hQC
            omega
          · rw [k8y S_cur Q (C_cur i) hQC,
              (k9I one_ne_zero).mpr isUnit_one]; omega
        have hsum_mult_le : ∑ i ∈ I, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ) ≤ 1 := by
          let onQ := I.filter fun i => Q.k7O (C_cur i)
          have hcard : onQ.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne'
            have hzi_ne : z i ≠ z j := fun h => hne' (hz_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
            exact (lvi hnoZ_c hzi_ne (hG_c i (Finset.mem_filter.mp hi).1)
              (hG_c j (Finset.mem_filter.mp hj).1)).2.1 Q
              ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
          have hfilt : ∑ i ∈ I, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ) =
              ∑ i ∈ onQ, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have hnotQ : ¬ Q.k7O (C_cur i) := fun hQ' => hnot (Finset.mem_filter.mpr ⟨hi, hQ'⟩)
            rw [k8y S_cur Q (C_cur i) hnotQ,
              (k9I one_ne_zero).mpr isUnit_one, Nat.cast_zero]
          rw [hfilt]
          calc ∑ i ∈ onQ, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ)
              ≤ ∑ _ ∈ onQ, (1 : ℤ) := Finset.sum_le_sum fun i hi => by
                exact_mod_cast hmult_le_one i (Finset.mem_filter.mp hi).1
            _ = (onQ.card : ℤ) := by simp
            _ ≤ 1 := by omega
        refine ⟨B' + bQ ^ 2, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_step : ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) =
              ∑ i ∈ I, inter S' Dm' (Finsupp.single (C_next i) 1) +
              (bQ : ℤ) * ∑ i ∈ I, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => hcurve (C_cur i)
          have hbQ_le_sq : (bQ : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
          have hmul_le : (bQ : ℤ) * ∑ i ∈ I, (k9H Q.1 (kZy S_cur Q (C_cur i)) : ℤ) ≤ (bQ : ℤ) := by
            nlinarith
          push_cast; linarith
  let D_0 := lwZ S S_0 ⟨1, h1_0⟩
  have hD0_eq : gfP S S_fin hne + S.k3D m_base = D_0 :=
    lxk S S_fin h0 hm_base
  obtain ⟨B_0, hB0_le, hsum_le⟩ := k5r (inter S D_0 D_0).toNat S D_0 C_i hnoX hnoZ
    (lw3 S S_0 h1_0 h0_0) le_rfl hG hpoly
  have hself_eq : inter S D_0 D_0 = inter S (gfP S S_fin hne) (gfP S S_fin hne) := by
    rw [← hD0_eq]
    simp only [map_add, LinearMap.add_apply, laA, laz]
    ring
  have hcurve_eq : ∀ i ∈ I, inter S D_0 (Finsupp.single (C_i i) 1) =
      inter S (gfP S S_fin hne) (Finsupp.single (C_i i) 1) := fun i _ => by
    rw [← hD0_eq, map_add, LinearMap.add_apply, laz S, add_zero]
  refine ⟨B_0, ?_, ?_⟩
  · rwa [← hself_eq]
  · rw [← Finset.sum_congr rfl hcurve_eq]; exact hsum_le
end ScaledMobileSystem
section Case2LargeDifferent
private lemma lxc(N a H_q c_m ε u:ℚ)
  (ha_nn:0≤a)(hHq_nn:0≤H_q)(hHq_le1:H_q≤1)
  (hcm_le_a:c_m≤a)(hcm_le_Hq:c_m≤a*(1-H_q))
  (hε_pos:0<ε)(hε_le_one:ε≤1)
  (hIneq1:N*(u-1)^2≤4*a*H_q*u)
  (hIneq2:N*ε^2≤4*a*u):
  (N+c_m)*ε^2≤4*(1+ε)*a:=by
 have hε2_pos:0<ε^2:=sq_pos_of_pos hε_pos
 have hε2_leε:ε^2≤ε:=by nlinarith
 have hε2_le1:ε^2≤1:=by nlinarith
 by_cases hu_le1:u≤1
 · have hNε2:N*ε^2≤4*a:=by nlinarith
   have hcmε2:c_m*ε^2≤4*ε*a:=by nlinarith
   linarith
 · push Not at hu_le1
   let t:ℚ:=(u-1)/ε
   have ht_pos:0<t:=div_pos (by linarith) hε_pos
   have hu_eq:u=1+ε*t:=by dsimp only[t];field_simp [ne_of_gt hε_pos];ring
   have hu_sub1:u-1=ε*t:=by rw[hu_eq];ring
   by_cases ht2_le:t^2≤H_q
   · have ht_le1:t≤1:=by
      by_contra hgt;push Not at hgt
      have:(1:ℚ)<t^2:=by nlinarith
      linarith
     have hNε2:N*ε^2≤4*a*(1+ε*t):=by rw[←hu_eq];exact hIneq2
     have hcm_t:c_m≤a*(1-t^2):=by
      have:a*(1-H_q)≤a*(1-t^2):=mul_le_mul_of_nonneg_left (by linarith) ha_nn
      exact le_trans hcm_le_Hq this
     have hpoly:4*(1+ε*t)+ε^2*(1-t^2)≤4*(1+ε):=by
      have hid:4*(1+ε)-(4*(1+ε*t)+ε^2*(1-t^2)) =
        (1-t)*(4*ε-ε^2*(1+t)):=by ring
      have hfac1:0≤1-t:=by linarith
      have hfac2:0≤4*ε-ε^2*(1+t):=by nlinarith
      nlinarith
     have hcmε2:c_m*ε^2≤a*(ε^2*(1-t^2)):=by
      have h1:=mul_le_mul_of_nonneg_right hcm_t (le_of_lt hε2_pos)
      linarith
     have hmul_poly:=mul_le_mul_of_nonneg_left hpoly ha_nn
     linarith
   · push Not at ht2_le
     have ht2_pos:0<t^2:=sq_pos_of_pos ht_pos
     let r:ℚ:=H_q/t^2
     have hr_nn:0≤r:=div_nonneg hHq_nn (le_of_lt ht2_pos)
     have hr_lt1:r<1:=(div_lt_one ht2_pos).mpr ht2_le
     have hHq_eq:H_q=r*t^2:=by dsimp only[r];field_simp [ne_of_gt ht2_pos]
     have hNε2:N*ε^2≤4*a*r*(1+ε*t):=by
      rw[←mul_le_mul_iff_left₀ ht2_pos]
      calc (N*ε^2)*t^2=N*(u-1)^2:=by rw[hu_sub1];ring
       _≤4*a*H_q*u:=hIneq1
       _=(4*a*r*(1+ε*t))*t^2:=by rw[hHq_eq,hu_eq];ring
     have hrt_le1:r*t≤1:=by
      have hsq_nn:0≤r*(t-1)^2:=mul_nonneg hr_nn (sq_nonneg _)
      have ham:2*r*t≤r+r*t^2:=by linarith
      rw[←hHq_eq] at ham
      linarith
     have hpoly:4*r*(1+ε*t)+ε^2*(1-r*t^2)≤4*(1+ε):=by
      have h1:4*ε^2*(1-r)≤4*(1-r):=by nlinarith
      have h2:4*ε^2*(1-r*t)≤4*ε*(1-r*t):=by nlinarith
      have hid:4*(1-r)+4*(1-r*t)-(1-r*t^2) =
        6*(1-r)+(1-r*t^2)+2*r*(t-1)^2:=by ring
      have hinner:0≤4*(1-r)+4*(1-r*t)-(1-r*t^2):=by
       rw[hid]
       have hrt2_le:r*t^2≤1:=by rw[←hHq_eq];exact hHq_le1
       have hsq:0≤2*r*(t-1)^2:=mul_nonneg (by linarith) (sq_nonneg _)
       linarith
      have hmul:=mul_nonneg (le_of_lt hε2_pos) hinner
      linarith
     have hcmε2:c_m*ε^2≤a*(ε^2*(1-r*t^2)):=by
      rw[hHq_eq] at hcm_le_Hq
      have h1:=mul_le_mul_of_nonneg_right hcm_le_Hq (le_of_lt hε2_pos)
      linarith
     have hmul_poly:=mul_le_mul_of_nonneg_left hpoly ha_nn
     linarith
private lemma lxb(N a H c_m x y ε U B0 S_DC lam:ℚ)
  (hN_pos:0<N)(ha_nn:0≤a)(hH_nn:0≤H)(hcm_nn:0≤c_m)
  (hmiss:2*c_m+H≤2*a)
  (hx_pos:0<x)(hy_pos:0<y)
  (h2y_ge_x:x≤2*y)(hε_pos:0<ε)(hε_le_one:ε≤1)
  (hU_pos:0<U)(hB0_nn:0≤B0)(hB0_le_2ay:B0≤2*a*y)
  (hlam_lt:lam≤(1-ε)*y)(hS_DC_le:S_DC≤N*lam+B0)
  (hHodge1:(U-N*x)^2≤2*H*x*U)
  (hHodge2:(N*y-S_DC)^2≤(2*a*y-B0)*U):
  N+c_m≤(4*(1+ε)/ε^2)*a:=by
 have hε2_pos:0<ε^2:=sq_pos_of_pos hε_pos
 have ha_pos:0<a:=by
  by_contra ha_le
  have ha0:a=0:=le_antisymm (not_lt.mp ha_le) ha_nn
  have hB0_0:B0=0:=le_antisymm (by rw[ha0] at hB0_le_2ay;linarith) hB0_nn
  rw[ha0,hB0_0] at hHodge2
  rw[hB0_0] at hS_DC_le
  have hsq0:(N*y-S_DC)^2≤0:=by linarith
  have heq0:N*y-S_DC=0:=by nlinarith [sq_nonneg (N*y-S_DC)]
  have hNεy_pos:0<N*ε*y:=by positivity
  nlinarith
 have hcm_le_a:c_m≤a:=by linarith
 have h4_ge:4*a/ε+a≤(4*(1+ε)/ε^2)*a:=by
  have h1:4/ε+1≤4*(1+ε)/ε^2:=by
   have hε_ne:ε≠0:=ne_of_gt hε_pos
   rw[show 4/ε+1=(4*ε+ε^2)/ε^2 by field_simp [hε_ne],
    div_le_div_iff_of_pos_right hε2_pos]
   nlinarith
  calc 4*a/ε+a=(4/ε+1)*a:=by ring
   _≤(4*(1+ε)/ε^2)*a:=mul_le_mul_of_nonneg_right h1 ha_nn
 by_cases hB0_big:N*ε*y≤B0
 · have hN_le:N≤4*a/ε:=by
    rw[le_div_iff₀ hε_pos];nlinarith
   linarith
 · push Not at hB0_big
   have hgap:N*ε*y-B0≤N*y-S_DC:=by nlinarith
   have hquad:(N*ε*y-B0)^2≤(2*a*y-B0)*U:=
    le_trans (by nlinarith) hHodge2
   by_cases hU_small:U≤8*a*y
   · have hNε_le:N*ε*y≤4*a*y:=by
      by_contra hgt;push Not at hgt
      have hsq_gt:(4*a*y-B0)^2<(N*ε*y-B0)^2:=by nlinarith
      have h2ay_sub_nn:0≤2*a*y-B0:=by linarith
      have hmul_le:(2*a*y-B0)*U≤(2*a*y-B0)*(8*a*y):=
       mul_le_mul_of_nonneg_left hU_small h2ay_sub_nn
      nlinarith [sq_nonneg B0]
     have hN_le:N≤4*a/ε:=by
      rw[le_div_iff₀ hε_pos];nlinarith
     linarith
   · push Not at hU_small
     have hNε2_le:(N*ε*y)^2≤2*a*y*U:=by
      by_cases hmid:2*N*ε*y≤U+B0
      · nlinarith
      · push Not at hmid
        have h1:U-B0<2*(N*ε*y-B0):=by linarith
        have h2:0≤U-B0:=by linarith
        have hsq:(U-B0)^2<4*(N*ε*y-B0)^2:=by nlinarith
        nlinarith [sq_nonneg B0]
     let H_q:ℚ:=H/(2*a)
     have hHq_nn:0≤H_q:=div_nonneg hH_nn (by positivity)
     have hHq_le1:H_q≤1:=by
      dsimp only[H_q];rw[div_le_one (by positivity:(0:ℚ)<2*a)];linarith
     have hH_eq:H=2*a*H_q:=by
      dsimp only[H_q];field_simp [ne_of_gt ha_pos]
     have hcm_le_Hq:c_m≤a*(1-H_q):=by
      rw[hH_eq] at hmiss;linarith
     let u:ℚ:=U/(N*x)
     have hNx_pos:0<N*x:=mul_pos hN_pos hx_pos
     have hu_pos:0<u:=div_pos hU_pos hNx_pos
     have hU_eq:U=N*x*u:=by dsimp only[u];field_simp [ne_of_gt hNx_pos]
     have hIneq1:N*(u-1)^2≤4*a*H_q*u:=by
      have hNx2:0<N*x^2:=mul_pos hN_pos (sq_pos_of_pos hx_pos)
      rw[←mul_le_mul_iff_left₀ hNx2]
      calc (N*(u-1)^2)*(N*x^2)=(U-N*x)^2:=by rw[hU_eq];ring
       _≤2*H*x*U:=hHodge1
       _=(4*a*H_q*u)*(N*x^2):=by rw[hU_eq,hH_eq];ring
     have hIneq2:N*ε^2≤4*a*u:=by
      have h1:N^2*ε^2*y≤2*a*U:=by
       rw[←mul_le_mul_iff_left₀ hy_pos]
       calc (N^2*ε^2*y)*y=(N*ε*y)^2:=by ring
        _≤2*a*y*U:=hNε2_le
        _=(2*a*U)*y:=by ring
      rw[←mul_le_mul_iff_left₀ hNx_pos]
      calc (N*ε^2)*(N*x)=(N^2*ε^2)*x:=by ring
       _≤(N^2*ε^2)*(2*y):=mul_le_mul_of_nonneg_left h2y_ge_x (by positivity)
       _=2*(N^2*ε^2*y):=by ring
       _≤2*(2*a*U):=by linarith
       _=(4*a*u)*(N*x):=by rw[hU_eq];ring
     rw[show(4*(1+ε)/ε^2)*a=4*(1+ε)*a/ε^2 by ring,
      le_div_iff₀ hε2_pos]
     exact lxc N a H_q c_m ε u ha_nn hHq_nn hHq_le1 hcm_le_a
      hcm_le_Hq hε_pos hε_le_one hIneq1 hIneq2
theorem lxe{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (abw:0<ringChar C ∧
   647*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S) <
    2500*inter S (gfB S) (gf1 S))
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (gfP S S_fin hne) (gf0 S)≤(a:ℤ))
  (hDB:inter S (gfP S S_fin hne) (gf1 S)=(b_0:ℤ))
  (hG_le:inter S (gfB S) (gf1 S)≤2*(b_0:ℤ))
  (lam raw:ℕ)(hscale:645*raw≤647*lam)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤raw ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(a:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤(4*(1+ε)/ε^2)*(a:ℚ):=by
 dsimp only
 let p_q:ℚ:=(ringChar C:ℚ)
 have hp_pos:(0:ℚ)<p_q:=Nat.cast_pos.mpr abw.1
 let ε:ℚ:=1-(1000*(lam:ℚ))/(129*p_q)
 have hε_pos:(0:ℚ)<ε:=by
  dsimp only[ε]
  rw[sub_pos,div_lt_one (by positivity:(0:ℚ)<129*p_q)]
  have hlt:((1000*lam:ℕ):ℚ)<((129*ringChar C:ℕ):ℚ):=Nat.cast_lt.mpr heps_pos
  push_cast at hlt;exact hlt
 have hε_le_one:ε≤1:=by
  dsimp only[ε]
  have hnn:(0:ℚ)≤(1000*(lam:ℚ))/(129*p_q):=by positivity
  linarith
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 have hcm_nn:(0:ℚ)≤(c_missing:ℚ):=Nat.cast_nonneg c_missing
 have hRA_nn:0≤ inter S (gfB S) (gf0 S):=by
  rw[inter_comm]
  conv_rhs=>rw[←Finsupp.sum_single (gfB S)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (gfB S W)=(gfB S W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (lu8 (liP S) W) ?_
  rw[←lgY S];exact lgP S geV.liu W
 have hRA_nn_q:(0:ℚ)≤(inter S (gfB S) (gf0 S):ℚ):=by exact_mod_cast hRA_nn
 have hmiss_q:2*(c_missing:ℚ)+(inter S (gfB S) (gf0 S):ℚ)≤2*(a:ℚ):=by
  exact_mod_cast hmiss
 by_cases hI0:I.card=0
 · push_cast;rw[hI0,Nat.cast_zero,zero_add]
   have hcm_le_a:(c_missing:ℚ)≤(a:ℚ):=by linarith
   have h1_le:(1:ℚ)≤4*(1+ε)/ε^2:=by
    rw[le_div_iff₀ (sq_pos_of_pos hε_pos)];nlinarith
   calc (c_missing:ℚ)≤1*(a:ℚ):=by linarith
    _≤(4*(1+ε)/ε^2)*(a:ℚ):=mul_le_mul_of_nonneg_right h1_le ha_nn
 have hN_pos:(0:ℚ)<(I.card:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
 let A:=gf0 S
 let B:=gf1 S
 let R:=gfB S
 let D_S:=gfP S S_fin hne
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 let N:ℚ:=(I.card:ℚ)
 let x:ℚ:=(inter S R B:ℚ)/d
 let y:ℚ:=(b_0:ℚ)/d
 have hx_gt:647*p_q/2500<x:=by
  dsimp only[x]
  rw[div_lt_div_iff₀ (by norm_num) hd_pos]
  have hlt:647*p_q*d<2500*(inter S R B:ℚ):=by
   dsimp only[p_q,d,A,B,R]
   have hcast:((647*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S):ℤ):ℚ) <
     ((2500*inter S (gfB S) (gf1 S):ℤ):ℚ):=Int.cast_lt.mpr abw.2
   push_cast at hcast;exact hcast
  linarith
 have hx_pos:(0:ℚ)<x:=lt_trans (by positivity) hx_gt
 have h2y_ge_x:x≤2*y:=by
  dsimp only[x,y]
  rw[show 2*((b_0:ℚ)/d)=(2*(b_0:ℚ))/d by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
 have hy_gt:647*p_q/5000<y:=by linarith
 have hy_pos:(0:ℚ)<y:=lt_trans (by positivity) hy_gt
 have hlam_lt:(raw:ℚ)≤(1-ε)*y:=by
  have hr:645*(raw:ℚ)≤647*(lam:ℚ):=by exact_mod_cast hscale
  have hlam_eq:647*(lam:ℚ)=645*((1-ε)*(647*p_q/5000)):=by
   dsimp only[ε];field_simp [ne_of_gt hp_pos];ring
  have h1m_nn:0≤1-ε:=by linarith
  linarith only[hr,hlam_eq,mul_le_mul_of_nonneg_left hy_gt.le h1m_nn]
 have hℓ_pos:∀i∈I,(1:ℚ)≤(inter S R (Finsupp.single (C_i i) 1):ℚ):=fun i hi=>by
  have hpos:(1:ℤ)≤ inter S R (Finsupp.single (C_i i) 1):=
   lvj hnoX hnoZ hAA hBB (gfs.lja S hnoX)
    hnef hG_pos (hG i hi)
  exact_mod_cast hpos
 let U:ℚ:= ∑i∈I,(inter S R (Finsupp.single (C_i i) 1):ℚ)
 have hU_ge_N:N≤U:=by
  calc N= ∑_∈I,(1:ℚ):=by simp[N]
   _≤U:=Finset.sum_le_sum hℓ_pos
 have hU_pos:(0:ℚ)<U:=lt_of_lt_of_le hN_pos hU_ge_N
 have hU_ne0:U≠0:=ne_of_gt hU_pos
 obtain⟨B_0_nat,hB0_le_DS2,hsum_DS_le⟩:=
  lxn hnoX hnoZ S_fin hne h0 I z C_i hz_inj hG raw hpoly
 let B0:ℚ:=(B_0_nat:ℚ)
 have hB0_nn:(0:ℚ)≤B0:=Nat.cast_nonneg B_0_nat
 have hB0_le_DS2_q:B0≤(inter S D_S D_S:ℚ):=by
  dsimp only[B0,D_S];exact_mod_cast hB0_le_DS2
 have hDA_q:(inter S D_S A:ℚ)≤(a:ℚ):=by exact_mod_cast hDA
 have hDS2_le_2ay:(inter S D_S D_S:ℚ)≤2*(a:ℚ)*y:=by
  have h:=lqG.lqN S A B D_S hAA hBB hAB
  rw[hDB] at h
  dsimp only[y,d]
  have h2:2*(inter S D_S A:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)) ≤
    2*(a:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)):=
   mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg b_0) (le_of_lt hd_pos))
  have hcast:(inter S D_S D_S:ℚ)≤2*(inter S D_S A:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)):=by
   push_cast at h ⊢;rw[←mul_div_assoc];exact h
  exact le_trans hcast h2
 have hB0_le_2ay:B0≤2*(a:ℚ)*y:=le_trans hB0_le_DS2_q hDS2_le_2ay
 have hRR_nn:(0:ℚ)≤(inter S R R:ℚ):=by
  have h:=(lxa hnef).1
  exact_mod_cast h
 have hHodge1:(U-N*x)^2≤2*(inter S R A:ℚ)*x*U:=by
  let w1:ℚ:=(U-N*x)/U
  have hH:=lw9 hnoX hnoZ hAA hBB hAB R I z C_i hz_inj hG (fun _=>w1)
  have hsum1: ∑i∈I,w1*((inter S R (Finsupp.single (C_i i) 1):ℚ)-x)=w1*(U-N*x):=by
   rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hsum2: ∑i∈I,w1^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)=w1^2*U:=by
   rw[←Finset.mul_sum]
  change (inter S R R:ℚ)-2*(inter S R A:ℚ)*x +
    2 * ∑i∈I,w1*((inter S R (Finsupp.single (C_i i) 1):ℚ)-x) -
    ∑i∈I,w1^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)≤0 at hH
  rw[hsum1,hsum2] at hH
  have hcomb:2*(w1*(U-N*x))-w1^2*U=(U-N*x)^2/U:=by
   dsimp only[w1];field_simp [hU_ne0];ring
  have hdiv_le:(U-N*x)^2/U≤2*(inter S R A:ℚ)*x:=by linarith
  rwa[div_le_iff₀ hU_pos] at hdiv_le
 let S_DC:ℚ:= ∑i∈I,(inter S D_S (Finsupp.single (C_i i) 1):ℚ)
 have hHodge2:(N*y-S_DC)^2≤(2*(a:ℚ)*y-B0)*U:=by
  let w2:ℚ:=(S_DC-N*y)/U
  have hH:=lw9 hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _=>w2)
  have hDB_q:(inter S D_S B:ℚ)/d=y:=by rw[hDB];rfl
  have hsum1: ∑i∈I,w2*((inter S D_S (Finsupp.single (C_i i) 1):ℚ)-y)=w2*(S_DC-N*y):=by
   rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hsum2: ∑i∈I,w2^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)=w2^2*U:=by
   rw[←Finset.mul_sum]
  change (inter S D_S D_S:ℚ)-2*(inter S D_S A:ℚ)*((inter S D_S B:ℚ)/d) +
    2 * ∑i∈I,w2*((inter S D_S (Finsupp.single (C_i i) 1):ℚ)-(inter S D_S B:ℚ)/d) -
    ∑i∈I,w2^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)≤0 at hH
  rw[hDB_q,hsum1,hsum2] at hH
  have hcomb:2*(w2*(S_DC-N*y))-w2^2*U=(N*y-S_DC)^2/U:=by
   dsimp only[w2];field_simp [hU_ne0];ring
  have h2DA_le:2*(inter S D_S A:ℚ)*y≤2*(a:ℚ)*y:=
   mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hy_pos)
  have hdiv_le:(N*y-S_DC)^2/U≤2*(a:ℚ)*y-B0:=by linarith
  rwa[div_le_iff₀ hU_pos] at hdiv_le
 have hS_DC_le:S_DC≤N*(raw:ℚ)+B0:=by
  dsimp only[S_DC,N,B0,D_S]
  have hcast:((∑i∈I,inter S (gfP S S_fin hne) (Finsupp.single (C_i i) 1):ℤ):ℚ) ≤
    (((I.card:ℤ)*(raw:ℤ)+(B_0_nat:ℤ):ℤ):ℚ):=Int.cast_le.mpr hsum_DS_le
  push_cast at hcast;exact hcast
 push_cast
 exact lxb N (a:ℚ) (inter S R A:ℚ) (c_missing:ℚ) x y ε U B0 S_DC (raw:ℚ)
  hN_pos ha_nn hRA_nn_q hcm_nn hmiss_q hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos
  hB0_nn hB0_le_2ay hlam_lt hS_DC_le hHodge1 hHodge2
end Case2LargeDifferent
section UnifiedCoreMode1
theorem lxg{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (hp_pos:0<ringChar C)
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (gfP S S_fin hne) (gf0 S)≤(a:ℤ))
  (hDB:inter S (gfP S S_fin hne) (gf1 S)=(b_0:ℤ))
  (hG_le:inter S (gfB S) (gf1 S)≤2*(b_0:ℤ))
  (lam raw:ℕ)(hscale:645*raw≤647*lam)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤raw ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(a:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2)*(a:ℚ):=by
 dsimp only
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 by_cases hsmall:2500*inter S (gfB S) (gf1 S) ≤
   647*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S)
 · have h1:=lxd hnoX hnoZ htame hnef hAA hBB hAB hG_pos
    (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
   exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
 · push Not at hsmall
   have h2:=lxe hnoX hnoZ hnef hAA hBB hAB hG_pos
    ⟨hp_pos,hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam raw hscale heps_pos I z C_i hz_inj hG
    hpoly c_missing hmiss
   exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)
theorem lxf{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (hp_pos:0<ringChar C)
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (gfP S S_fin hne) (gf0 S)≤(a:ℤ))
  (hDB:inter S (gfP S S_fin hne) (gf1 S)=(b_0:ℤ))
  (hG_le:inter S (gfB S) (gf1 S)≤2*(b_0:ℤ))
  (lam:ℕ)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤lam ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(a:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2)*(a:ℚ):=by
 exact lxg hnoX hnoZ htame hnef hAA hBB hAB hG_pos
  hp_pos S_fin hne h0 a b_0 hDA hDB hG_le lam lam (by omega) heps_pos I z C_i hz_inj hG
  hpoly c_missing hmiss
end UnifiedCoreMode1
end
end geZ

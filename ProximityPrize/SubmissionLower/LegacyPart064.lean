-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart059
import ProximityPrize.SubmissionLower.LegacyPart063
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace geY
set_option autoImplicit false
open gfm gfn k8T gfq gfo
open ge0 gfs lqG
open geV lvB gfa
open scoped BigOperators Classical Polynomial
noncomputable section
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
section HodgeWrapper
theorem lw9{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (M:S.Div)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (w:ι→ℚ):
  let A:=gf0 S
  let B:=gf1 S
  let d:ℚ:=(inter S A B:ℚ)
  let x:ℚ:=(inter S M B:ℚ)/d
  (inter S M M:ℚ)-2*(inter S M A:ℚ)*x +
   2 * ∑i∈I,w i*((inter S M (Finsupp.single (C_i i) 1):ℚ)-x) -
   ∑i∈I,(w i)^2*(inter S (gfB S) (Finsupp.single (C_i i) 1):ℚ)≤0:=by
 dsimp only
 let A:=gf0 S
 let B:=gf1 S
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 have hd_ne0:d≠0:=ne_of_gt hd_pos
 let x:ℚ:=(inter S M B:ℚ)/d
 let Wsum:ℚ:= ∑i:{j // j∈I},w i.1
 let uA:ℚ:= -x
 let uB:ℚ:= -((inter S M A:ℚ)+Wsum)/d
 let Idx:=Fin 3 ⊕ {j // j∈I}
 let coeff:Idx→ℚ:=fun t=>match t with
  | Sum.inl 0=>1
  | Sum.inl 1=>uA
  | Sum.inl 2=>uB
  | Sum.inr i=>w i.1
 let divs:Idx→ S.Div:=fun t=>match t with
  | Sum.inl 0=>M
  | Sum.inl 1=>A
  | Sum.inl 2=>B
  | Sum.inr i=>Finsupp.single (C_i i.1) 1
 have hCA:∀i:{j // j∈I},inter S (Finsupp.single (C_i i.1) 1) A=1:=fun i=>by
  rw[inter_comm];exact(hG i.1 i.2).2
 have hCB:∀i:{j // j∈I},inter S (Finsupp.single (C_i i.1) 1) B=0:=fun i=>by
  rw[inter_comm];exact lvk hnoZ (hG i.1 i.2)
 have hCC:∀i j:{k // k∈I},
   inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) =
    if i=j then -(inter S (gfB S) (Finsupp.single (C_i i.1) 1)) else 0:=fun i j=>by
  by_cases hij:i=j
  · subst hij;rw[ite_eq_left rfl]
    have hadj:=(lvh hnoX hnoZ (hG i.1 i.2)).2
    linarith
  · rw[ite_eq_right hij]
    have hne_z:z i.1≠z j.1:=fun h=>hij (Subtype.ext (hz_inj i.2 j.2 h))
    exact(lvi hnoZ hne_z (hG i.1 i.2) (hG j.1 j.2)).2.2
 have hAA':inter S A A=0:=hAA
 have hBB':inter S B B=0:=hBB
 have hBA':inter S B A=inter S A B:=inter_comm S B A
 have hd_eq:(inter S A B:ℚ)=d:=rfl
 have hperpA: ∑t:Idx,coeff t*(inter S (divs t) A:ℚ)=0:=by
  rw[Fintype.sum_sum_type,Fin.sum_univ_three]
  dsimp only[coeff,divs]
  simp only[hAA',hBA',hCA,Int.cast_zero,Int.cast_one,mul_zero,mul_one,one_mul,add_zero]
  rw[hd_eq]
  have hW: ∑x:{j // j∈I},w x.1=Wsum:=rfl
  rw[hW];dsimp only[uB];field_simp [hd_ne0];ring
 have hperpB: ∑t:Idx,coeff t*(inter S (divs t) B:ℚ)=0:=by
  rw[Fintype.sum_sum_type,Fin.sum_univ_three]
  dsimp only[coeff,divs]
  simp only[hBB',hCB,Int.cast_zero,mul_zero,one_mul,add_zero,Finset.sum_const_zero]
  rw[hd_eq];dsimp only[uA,x];field_simp [hd_ne0];ring
 have hform:=lqG.lqM S A B hAA hBB hAB coeff divs hperpA hperpB
 have hexp: ∑t:Idx, ∑s:Idx,coeff t*coeff s*(inter S (divs t) (divs s):ℚ) =
   (inter S M M:ℚ)-2*(inter S M A:ℚ)*x +
   2 * ∑i∈I,w i*((inter S M (Finsupp.single (C_i i) 1):ℚ)-x) -
   ∑i∈I,(w i)^2*(inter S (gfB S) (Finsupp.single (C_i i) 1):ℚ):=by
  have hinner_gen:∀(c0:ℚ) (D0:S.Div),
    ∑s:Idx,c0*coeff s*(inter S D0 (divs s):ℚ) =
    c0*((inter S D0 M:ℚ) +
     uA*(inter S D0 A:ℚ) +
     uB*(inter S D0 B:ℚ) +
     ∑i:{j // j∈I},w i.1*(inter S D0 (Finsupp.single (C_i i.1) 1):ℚ)):=fun c0 D0=>by
   rw[Fintype.sum_sum_type,Fin.sum_univ_three]
   dsimp only[coeff,divs]
   rw[mul_add,mul_add,mul_add,Finset.mul_sum]
   congr 1
   · ring
   · refine Finset.sum_congr rfl fun i _=>by ring
  have hinner_inr:∀i:{j // j∈I},
    ∑s:Idx,coeff (Sum.inr i)*coeff s*(inter S (divs (Sum.inr i)) (divs s):ℚ) =
    w i.1*((inter S M (Finsupp.single (C_i i.1) 1):ℚ)+uA) -
    (w i.1)^2*(inter S (gfB S) (Finsupp.single (C_i i.1) 1):ℚ):=fun i=>by
   rw[Fintype.sum_sum_type,Fin.sum_univ_three]
   dsimp only[coeff,divs]
   simp only[hCA,hCB,Int.cast_one,Int.cast_zero,mul_one,mul_zero,add_zero,
    inter_comm S (Finsupp.single (C_i i.1) 1) M]
   have hdiag: ∑j:{k // k∈I},w i.1*w j.1 *
     (inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1):ℚ) =
     -(w i.1)^2*(inter S (gfB S) (Finsupp.single (C_i i.1) 1):ℚ):=by
    rw[Finset.sum_eq_single i]
    · rw[hCC i i,ite_eq_left rfl,Int.cast_neg];ring
    · intro j _ hji;rw[hCC i j,ite_eq_right hji.symm,Int.cast_zero,mul_zero]
    · intro h;exact absurd (Finset.mem_univ i) h
   rw[hdiag];ring
  rw[Fintype.sum_sum_type,Fin.sum_univ_three]
  simp_rw [hinner_inr,hinner_gen]
  dsimp only[coeff,divs]
  simp only[hAA',hBB',hBA',inter_comm S A M,inter_comm S B M,
   inter_comm S A (Finsupp.single (C_i _) 1),inter_comm S B (Finsupp.single (C_i _) 1),
   hCA,hCB,Int.cast_zero,Int.cast_one,mul_zero,mul_one,one_mul,add_zero,
   Finset.sum_const_zero,Finset.sum_sub_distrib]
  have hsum_att1: ∑i:{j // j∈I},w i.1*(inter S M (Finsupp.single (C_i i.1) 1):ℚ) =
    ∑i∈I,w i*(inter S M (Finsupp.single (C_i i) 1):ℚ):=by
   rw[←Finset.sum_attach I fun i=>w i*(inter S M (Finsupp.single (C_i i) 1):ℚ)];rfl
  have hsum_att2: ∑i:{j // j∈I},(w i.1)^2 *
    (inter S (gfB S) (Finsupp.single (C_i i.1) 1):ℚ) =
    ∑i∈I,(w i)^2*(inter S (gfB S) (Finsupp.single (C_i i) 1):ℚ):=by
   rw[←Finset.sum_attach I fun i=>(w i)^2*(inter S (gfB S) (Finsupp.single (C_i i) 1):ℚ)];rfl
  have hsum_att3: ∑i:{j // j∈I},w i.1*((inter S M (Finsupp.single (C_i i.1) 1):ℚ)+uA) =
    ∑i∈I,w i*(inter S M (Finsupp.single (C_i i) 1):ℚ)+uA*Wsum:=by
   simp_rw [mul_add,Finset.sum_add_distrib, ←Finset.sum_mul,hsum_att1]
   dsimp only[Wsum];ring
  have hsum_rhs: ∑i∈I,w i*((inter S M (Finsupp.single (C_i i) 1):ℚ)-x) =
    ∑i∈I,w i*(inter S M (Finsupp.single (C_i i) 1):ℚ)-x*Wsum:=by
   simp_rw [mul_sub,Finset.sum_sub_distrib, ←Finset.sum_mul]
   have hW: ∑i∈I,w i=Wsum:=by rw[←Finset.sum_attach I w];rfl
   rw[hW];ring
  rw[hsum_att1,hsum_att2,hsum_att3,hsum_rhs]
  have hMB:(inter S M B:ℚ)=x*d:=by dsimp only[x];field_simp [hd_ne0]
  have hd_eq:(inter S A B:ℚ)=d:=rfl
  have huA_eq:uA= -x:=rfl
  rw[hd_eq,hMB,huA_eq];ring
 linarith
lemma lxa{S:k6J C K}
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1)):
  let R:=gfB S
  let D:=lvo S
  let E:=lvu S
  (0≤ inter S R R) ∧
  (inter S D D≤ inter S R R) ∧
  (inter S R D≤ inter S R R) ∧
  (inter S D (gf0 S)≤ inter S R (gf0 S)-inter S E (gf0 S)) ∧
  (inter S D (gf1 S)≤ inter S R (gf1 S)) ∧
  (0≤ inter S D (gf1 S)):=by
 dsimp only
 let R:=gfB S
 let R_h:=lu9 S
 let D:=lvo S
 let E:=lvu S
 have hR_nn:0≤R:=liP S
 have hE_nn:0≤E:=lvw S
 have hD_nn:0≤D:=lvr S
 have hRh_sub_D:0≤R_h-D:=fun W=>by
  change (0:ℤ)≤R_h W-D W
  have hle:D W≤R_h W:=lvq S W
  omega
 have hR_split:R=R_h+E:=lu4 S
 have hnef_eff:∀F:S.Div,0≤F→0≤ inter S R F:=fun F hF=>by
  conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (lu8 hF W) (hnef W)
 have hRR_nn:0≤ inter S R R:=hnef_eff R hR_nn
 have hRE_nn:0≤ inter S R E:=hnef_eff E hE_nn
 have hR_Rh_sub_D:0≤ inter S R (R_h-D):=hnef_eff (R_h-D) hRh_sub_D
 have hED_nn:0≤ inter S E D:=by
  refine lvc hE_nn hD_nn (Finset.disjoint_left.mpr fun W hWE hWD=> ?_)
  have hneE:=Finsupp.mem_support_iff.mp hWE
  rw[lvv] at hneE
  have hW_Rh:W∈R_h.support:=lvs S ▸ hWD
  have hneRh:=Finsupp.mem_support_iff.mp hW_Rh
  rw[lva] at hneRh
  have hBpos:0< inter S (gf1 S) (Finsupp.single W 1):=by
   by_contra hle;rw[ite_eq_right hle] at hneRh;exact hneRh rfl
  rw[ite_eq_right (not_not.mpr hBpos)] at hneE
  exact hneE rfl
 have hRD_Dj_nn:∀D_j∈D.support,0≤ inter S (R+D) (Finsupp.single D_j 1):=fun D_j hDj=>by
  have hDj_Rh:D_j∈R_h.support:=lvs S ▸ hDj
  have hB_pos:0< inter S (gf1 S) (Finsupp.single D_j 1):=by
   have hne:=Finsupp.mem_support_iff.mp hDj_Rh
   rw[lva] at hne
   by_contra hle;rw[ite_eq_right hle] at hne;exact hne rfl
  have hA_nn:0≤ inter S (gf0 S) (Finsupp.single D_j 1):=by
   rw[←lgY S]
   exact lgP S geV.liu D_j
  have hadj_ge:(-2:ℤ)≤ inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1):=by
   obtain⟨ψ,hfin,hsep⟩:=lcD.lcK S D_j
   let:Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1):=ψ.toRingHom.toAlgebra
   have:IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
   let:Algebra C[X] (IsLocalRing.ResidueField D_j.1):=
    ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
   have:IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun _=>rfl
   have:IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun c=>by
     change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
      algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1) (algebraMap C[X] (RatFunc C) (Polynomial.C c))
     rw[←Polynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply C C[X] (RatFunc C),
      ←IsScalarTower.algebraMap_apply C (RatFunc C)]
   let:Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=
    ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp
     (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
   have:IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun _=>rfl
   have:IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun c=>by
     change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
      algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)
       (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
     rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C),
      ←IsScalarTower.algebraMap_apply C (RatFunc C)]
   have:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin
   have:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep
   have hdef:=lvD S D_j
   unfold lvC at hdef;omega
  have hDsub_nn:0≤D-Finsupp.single D_j 1:=fun W=>by
   change (0:ℤ)≤D W-Finsupp.single D_j 1 W
   by_cases hWD:W=D_j
   · subst hWD;rw[Finsupp.single_eq_same,lvp,ite_eq_left hDj_Rh,sub_self]
   · rw[Finsupp.single_eq_of_ne hWD,sub_zero];exact lu8 hD_nn W
  have hDsub_inter:0≤ inter S (D-Finsupp.single D_j 1) (Finsupp.single D_j 1):=by
   refine lvc hDsub_nn (Finsupp.single_nonneg.mpr (by omega))
    (Finset.disjoint_right.mpr fun W hW=> ?_)
   have hEq:W=D_j:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
   subst hEq
   rw[Finsupp.notMem_support_iff,Finsupp.sub_apply,lvp,
    ite_eq_left hDj_Rh,Finsupp.single_eq_same,sub_self]
  have hsplit:R+D=(k1G S+Finsupp.single D_j 1) +
    (2:ℤ)•gf0 S+(2:ℤ)•gf1 S+(D-Finsupp.single D_j 1):=by
   dsimp only[R];unfold gfB;abel
  rw[hsplit]
  simp only[map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only[map_add,LinearMap.add_apply] at hadj_ge
  linarith
 have hprod_nn:0≤ inter S (R+D) (R_h-D):=by
  conv_rhs=>rw[←Finsupp.sum_single (R_h-D)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W hW=> ?_
  have hW_D:W∈D.support:=by
   rw[lvs S,Finsupp.mem_support_iff]
   intro h0
   have hne:=Finsupp.mem_support_iff.mp hW
   rw[Finsupp.sub_apply,h0,lvp,
    ite_eq_right (Finsupp.notMem_support_iff.mpr h0),sub_zero] at hne
   exact hne rfl
  rw[show Finsupp.single W ((R_h-D) W)=((R_h-D) W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (lu8 hRh_sub_D W) (hRD_Dj_nn W hW_D)
 have hDD_le:inter S D D≤ inter S R R:=by
  have h1:inter S (R+D) (R_h-D)=inter S R R-inter S R E-inter S E D-inter S D D:=by
   have hRh_eq:R_h=R-E:=by rw[hR_split];abel
   rw[hRh_eq]
   simp only[map_add,map_sub,LinearMap.add_apply,inter_comm S D R]
   rw[inter_comm S D E]
   ring
  linarith
 have hRD_le:inter S R D≤ inter S R R:=by
  have h1:inter S R (R_h-D)=inter S R R-inter S R E-inter S R D:=by
   have hRh_eq:R_h=R-E:=by rw[hR_split];abel
   rw[hRh_eq];simp only[map_sub]
  linarith
 have hA_eff:∀F:S.Div,0≤F→0≤ inter S F (gf0 S):=fun F hF=>by
  rw[inter_comm];conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (lu8 hF W) ?_
  rw[←lgY S];exact lgP S geV.liu W
 have hB_eff:∀F:S.Div,0≤F→0≤ inter S F (gf1 S):=fun F hF=>by
  rw[inter_comm];conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (lu8 hF W) ?_
  rw[←lg1 S];exact lgP S geV.ljw W
 have hDA_le:inter S D (gf0 S)≤ inter S R (gf0 S)-inter S E (gf0 S):=by
  have hnn:=hA_eff (R_h-D) hRh_sub_D
  have h1:inter S (R_h-D) (gf0 S) =
    inter S R (gf0 S)-inter S E (gf0 S)-inter S D (gf0 S):=by
   have hRh_eq:R_h=R-E:=by rw[hR_split];abel
   rw[hRh_eq];simp only[map_sub,LinearMap.sub_apply]
  linarith
 have hDB_le:inter S D (gf1 S)≤ inter S R (gf1 S):=by
  have hnn1:=hB_eff (R_h-D) hRh_sub_D
  have hnn2:=hB_eff E hE_nn
  have h1:inter S R (gf1 S)=inter S (R_h-D) (gf1 S) +
    inter S D (gf1 S)+inter S E (gf1 S):=by
   have hsplit2:R=(R_h-D)+D+E:=by rw[hR_split];abel
   rw[hsplit2];simp only[map_add,LinearMap.add_apply]
  linarith
 exact⟨hRR_nn,hDD_le,hRD_le,hDA_le,hDB_le,hB_eff D hD_nn⟩
end HodgeWrapper
end
end geY

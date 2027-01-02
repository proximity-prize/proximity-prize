-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart047
import ProximityPrize.SubmissionLower.LegacyPart053
import ProximityPrize.SubmissionLower.LegacyPart056
import Mathlib.RingTheory.Localization.Away.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace geW
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open IsLocalRing k4t gfm gfn k8T gfq
open gfo hiding lco lcj lcr
open lcD lc8 ge0 gfs
open ljF lln los lpK lqG
open lqV lrO lsg ltV
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
section BasicHelpers
theorem luQ
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (S:k6J C K)(C₀:S.toProjModel.gfg)
  (hadj:inter S (k1G S+Finsupp.single C₀ 1) (Finsupp.single C₀ 1)= -2):
  lcC S C₀:=by
 intro P hPC₀
 have hpos:1≤k9H P.1 (kZy S P C₀):=
  (k9K (k8x S P C₀)).mpr
   (IsLocalRing.le_maximalIdeal (k8z S P C₀ hPC₀ ▸
    (k8H S P C₀ hPC₀).1).ne_top (Ideal.subset_span rfl))
 by_contra hne1
 have hm2:2≤k9H P.1 (kZy S P C₀):=by omega
 have hdrop:=lbi S P C₀
 have hge:=ldG (k89 S P)
  (laa (k89 S P) S (k9e S P) C₀)
 have hm_int:(2:ℤ)≤(k9H P.1 (kZy S P C₀):ℤ):=by exact_mod_cast hm2
 nlinarith
theorem luU
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (S:k6J C K)(E:S.toProjModel.gfg)
  (hneg:inter S (gfB S) (Finsupp.single E 1)<0):
  (1≤gfB S E) ∧
  (inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1) ∧
  (inter S (k1G S) (Finsupp.single E 1)= -1) ∧
  (inter S (gf0 S) (Finsupp.single E 1)=0) ∧
  (inter S (gf1 S) (Finsupp.single E 1)=0) ∧
  lcC S E:=by
 have hR_nn:0≤gfB S:=liP S
 have hA_nn:0≤ inter S (gf0 S) (Finsupp.single E 1):=by
  rw[←lgY S];exact lgP S liu E
 have hB_nn:0≤ inter S (gf1 S) (Finsupp.single E 1):=by
  rw[←lg1 S];exact lgP S ljw E
 have hRE_exp:inter S (gfB S) (Finsupp.single E 1) =
   ∑D∈(gfB S).support,gfB S D*inter S (Finsupp.single D 1) (Finsupp.single E 1):=by
  conv_lhs=>arg 1;rw[←Finsupp.sum_single (gfB S)]
  rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun D _=> ?_
  rw[show Finsupp.single D (gfB S D)=gfB S D•Finsupp.single D (1:ℤ) from by
   rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 have hother_nn:∀D:S.toProjModel.gfg,D≠E →
   0≤gfB S D*inter S (Finsupp.single D 1) (Finsupp.single E 1):=fun D hDE=>by
  rw[laE S D E,one_mul,one_mul,la8 S hDE]
  exact mul_nonneg (hR_nn D) (Nat.cast_nonneg _)
 have hRE_pos:1≤gfB S E:=by
  by_contra hlt
  have hE0:(0:ℤ)≤gfB S E:=hR_nn E
  have h0:gfB S E=0:=by omega
  have hnn:0≤ inter S (gfB S) (Finsupp.single E 1):=by
   rw[hRE_exp]
   refine Finset.sum_nonneg fun D _=> ?_
   by_cases hDE:D=E
   · rw[hDE,h0,zero_mul]
   · exact hother_nn D hDE
  omega
 have hE2_neg:inter S (Finsupp.single E 1) (Finsupp.single E 1)<0:=by
  by_contra hnn
  push Not at hnn
  have hsum_nn:0≤ inter S (gfB S) (Finsupp.single E 1):=by
   rw[hRE_exp]
   refine Finset.sum_nonneg fun D _=> ?_
   by_cases hDE:D=E
   · rw[hDE];exact mul_nonneg (hR_nn E) hnn
   · exact hother_nn D hDE
  omega
 have hR_split:inter S (gfB S) (Finsupp.single E 1) =
   inter S (k1G S) (Finsupp.single E 1) +
   2*inter S (gf0 S) (Finsupp.single E 1) +
   2*inter S (gf1 S) (Finsupp.single E 1):=by
  unfold gfB
  simp only[map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 have hadj_ge:=ldG S E
 rw[map_add,LinearMap.add_apply] at hadj_ge
 have hKE:inter S (k1G S) (Finsupp.single E 1)= -1:=by omega
 have hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1:=by omega
 have hAE:inter S (gf0 S) (Finsupp.single E 1)=0:=by omega
 have hBE:inter S (gf1 S) (Finsupp.single E 1)=0:=by omega
 have hadj_eq:inter S (k1G S+Finsupp.single E 1) (Finsupp.single E 1)= -2:=by
  rw[map_add,LinearMap.add_apply,hKE,hE2];omega
 exact⟨hRE_pos,hE2,hKE,hAE,hBE,luQ S E hadj_eq⟩
omit [IsAlgClosed C] in
private lemma luP{R:Subalgebra C K}{x:K}(hx:x∈R)
  (hu:IsUnit (⟨x,hx⟩:R)):x⁻¹∈R:=by
 have hx0:x≠0:=fun h0=>by
  have h0R:(⟨x,hx⟩:R)=0:=Subtype.ext h0
  exact not_isUnit_zero (h0R ▸ hu)
 obtain⟨u,hu_eq⟩:=hu
 have h1:u.1.1*(u⁻¹:Rˣ).1.1=1:=congr_arg Subtype.val u.mul_inv
 have h2:u.1.1=x:=congr_arg Subtype.val hu_eq
 have heq:x⁻¹=(u⁻¹:Rˣ).1.1:=by
  apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1.symm
 exact heq ▸ (u⁻¹:Rˣ).1.2
omit [IsAlgClosed C] in
private lemma lu0{R:Subalgebra C K}{x:K}(hx:x∈R)
  {u:Rˣ}(hu:(u:R)=⟨x,hx⟩)(hx0:x≠0):
  (u⁻¹:Rˣ).1.1=x⁻¹:=by
 have h1:u.1.1*(u⁻¹:Rˣ).1.1=1:=congr_arg Subtype.val u.mul_inv
 have h2:u.1.1=x:=congr_arg Subtype.val hu
 apply mul_left_cancel₀ hx0;rw[mul_inv_cancel₀ hx0, ←h2];exact h1
lemma luk(S:k6J C K)(P:S.toProjModel.k6E)
  {a b:K}(ha:a≠0)(hb:b≠0)
  (hord:∀D:S.toProjModel.gfg,P.k7O D→ S.k7P D a=S.k7P D b):
  ∃h:a/b∈P.1,IsUnit (⟨a/b,h⟩:P.1):=by
 have hab:a/b∈P.1:=lqu S P (Or.inr fun D hPD=>by
  rw[lci S D ha hb,hord D hPD,sub_self])
 have hba:b/a∈P.1:=lqu S P (Or.inr fun D hPD=>by
  rw[lci S D hb ha,hord D hPD,sub_self])
 refine⟨hab,isUnit_iff_exists_inv.mpr ⟨⟨b/a,hba⟩,Subtype.ext ?_⟩⟩
 change (a/b)*(b/a)=1;field_simp [ha,hb]
private lemma luo{A:Type*} [CommRing A][Algebra C A]
  [Algebra.FiniteType C A](p:Ideal A) [hp:p.IsPrime]{f:A}(hf:f∉p):
  ∃m:Ideal A,m.IsMaximal∧p≤ m∧f∉m:=by
 let R:=A ⧸ p
 have:IsDomain R:=(Ideal.Quotient.isDomain_iff_prime p).mpr hp
 have:Algebra.FiniteType C R:=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C p) Ideal.Quotient.mk_surjective
 let fR:R:=Ideal.Quotient.mk p f
 have hfR:fR≠0:=fun h0=>hf (Ideal.Quotient.eq_zero_iff_mem.mp h0)
 let B:=Localization.Away fR
 have hnt:Nontrivial B:=⟨⟨0,1,fun h01=>by
  have h01':algebraMap R B 0=algebraMap R B 1:=by rw[map_zero,map_one];exact h01
  obtain⟨⟨_,k,rfl⟩,hk⟩:=(IsLocalization.eq_iff_exists (Submonoid.powers fR) B).mp h01'
  simp only[mul_zero,mul_one] at hk
  exact pow_ne_zero k hfR hk.symm⟩⟩
 have:Algebra.FiniteType C B:=
  Algebra.FiniteType.trans (inferInstance:Algebra.FiniteType C R)
   (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers fR) B)
 obtain⟨M,hM_max⟩:=Ideal.exists_maximal B
 let φ:A →ₐ[C] B:=(IsScalarTower.toAlgHom C R B).comp (Ideal.Quotient.mkₐ C p)
 let m:Ideal A:=M.comap φ.toRingHom
 have hpm:p≤ m:=fun a ha=>by
  change φ a∈M
  have h0:φ a=0:=by
   dsimp only[φ];rw[AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  rw[h0];exact M.zero_mem
 have hf_notm:f∉m:=fun hfm=>by
  have hu:IsUnit (φ f):=IsLocalization.Away.algebraMap_isUnit fR
  exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hfm hu)
 have hm_max:m.IsMaximal:=by
  have hbij:=k7Y (C:=C) (A:=B) M
  let ψ:A →ₐ[C] (B ⧸ M):=(Ideal.Quotient.mkₐ C M).comp φ
  have hker:RingHom.ker ψ.toRingHom=m:=by ext a;exact Ideal.Quotient.eq_zero_iff_mem
  have hsurj:Function.Surjective ψ.toRingHom:=fun y=>by
   obtain⟨c,rfl⟩:=hbij.2 y
   exact⟨algebraMap C A c,ψ.commutes c⟩
  let:Field (B ⧸ M):=Ideal.Quotient.field M
  rw[←hker]
  exact RingHom.ker_isMaximal_of_surjective ψ.toRingHom hsurj
 exact⟨m,hm_max,hpm,hf_notm⟩
lemma lrV(S:k6J C K)
  {D E:S.toProjModel.gfg}(hne:D≠E):
  ∃P:S.toProjModel.k6E,P.k7O D∧ ¬ P.k7O E:=by
 obtain⟨j,p,hp,_,_,hD_O⟩:=D.2
 have hAjD:S.k6K j≤D.1:=hD_O.symm ▸ k7z (S.k6K j) p
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 by_cases hAjE:S.k6K j≤E.1
 · obtain⟨hpD,_,_,hD_loc⟩:=D.k7a j hAjD
   obtain⟨hpE,hpE_ne_bot,_,hE_loc⟩:=E.k7a j hAjE
   set pD:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAjD).toRingHom
   set pE:=(maximalIdeal E.1).comap (Subalgebra.inclusion hAjE).toRingHom
   have hnot_le:¬ (pE≤pD):=fun hle=>by
    have hEq:=k6J.gfg.k7M S D j hAjD hpE_ne_bot hle
    exact hne (Subtype.ext (hD_loc.trans ((k7E _ _ _).mpr hEq.symm |>.trans hE_loc.symm)))
   obtain⟨f,hfE,hfD⟩:∃f∈pE,f∉pD:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have:pD.IsPrime:=hpD
   obtain⟨m,hm_max,hpDm,hf_notm⟩:=luo (C:=C) pD hfD
   let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm_max,rfl⟩
   refine⟨P, ?_, ?_⟩
   · change P.1≤D.1;rw[hD_loc]
     rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpDm h),rfl⟩
   · intro hPE
     have hfu:IsUnit (⟨f.1,k7z (S.k6K j) m f.2⟩:P.1):=
      not_not.mp ((k7L (S.k6K j) m f).not.mp hf_notm)
     exact(IsLocalRing.mem_maximalIdeal _).mp hfE (hfu.map (Subalgebra.inclusion hPE).toRingHom)
 · obtain⟨m,hm_max,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
   let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm_max,rfl⟩
   refine⟨P, ?_,fun hPE=>hAjE (le_trans (k7z (S.k6K j) m) hPE)⟩
   change P.1≤D.1;rw[hD_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm h),rfl⟩
lemma luq(S:k6J C K)(E:S.toProjModel.gfg):
  ∃P_u P_v:S.toProjModel.k6E,P_u.k7O E∧P_v.k7O E∧P_u≠P_v:=by
 obtain⟨j,p,hp,_,hp_nmax,hE_O⟩:=E.2
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 obtain⟨m₁,hm₁_max,hpm₁⟩:=Ideal.exists_le_maximal p hp.ne_top
 have hne_pm₁:p≠m₁:=fun h=>hp_nmax (h ▸ hm₁_max)
 obtain⟨f,hfm₁,hfp⟩:∃f∈m₁,f∉p:=IsConcreteLE.not_le_iff_exists.mp fun hle=>hne_pm₁ (le_antisymm hpm₁ hle)
 have:p.IsPrime:=hp
 obtain⟨m₂,hm₂_max,hpm₂,hf_notm₂⟩:=luo (C:=C) p hfp
 let P_u:S.toProjModel.k6E:=⟨k7A (S.k6K j) m₁,j,m₁,hm₁_max,rfl⟩
 let P_v:S.toProjModel.k6E:=⟨k7A (S.k6K j) m₂,j,m₂,hm₂_max,rfl⟩
 refine⟨P_u,P_v, ?_, ?_, ?_⟩
 · change P_u.1≤E.1;rw[hE_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm₁ h),rfl⟩
 · change P_v.1≤E.1;rw[hE_O]
   rintro x ⟨a,s,hs,rfl⟩;exact⟨a,s,fun h=>hs (hpm₂ h),rfl⟩
 · intro hEq
   have hmEq:m₁=m₂:=(k7E (S.k6K j) m₁ m₂).mp (congr_arg Subtype.val hEq)
   exact hf_notm₂ (hmEq ▸ hfm₁)
end BasicHelpers
section ContractionSystem
private lemma lug{S:k6J C K}(π:ljD S)
  (i:Fin (S.k7N+1)):
  S.coords i/π.y 0∈lov S (π.lka 0):=by
 right;intro D
 obtain⟨a,hBa⟩:=π.ljN D
 have h1:0≤S.k7P D (S.coords i/π.y a):=
  (lpy S D (div_ne_zero (S.k6P i) (π.lkI a))).mpr
   (hBa (Algebra.subset_adjoin ⟨i,rfl⟩))
 have h2:S.k7P D (π.y a/π.y 0)= -π.lka 0 D:=by
  have hlin:=congr_arg (fun div:S.Div=>div D) (π.lkc 0 a)
  rw[Finsupp.add_apply,(π.lkd a D).mpr hBa,
   S.k3E (div_ne_zero (π.lkI a) (π.lkI 0))] at hlin
  omega
 have heq:S.coords i/π.y 0=(S.coords i/π.y a)*(π.y a/π.y 0):=by
  field_simp [π.lkI 0,π.lkI a]
 rw[heq,lco S D (div_ne_zero (S.k6P i) (π.lkI a))
  (div_ne_zero (π.lkI a) (π.lkI 0)),h2]
 omega
private lemma luh{S:k6J C K}(π:ljD S)
  (r:Fin (S.k7N+1))(D:S.toProjModel.gfg)(hAr:S.k6K r≤D.1):
  S.k7P D (S.coords r/π.y 0)= -π.lka 0 D:=by
 obtain⟨a,hBa⟩:=π.ljN D
 have hya_r:π.y a/S.coords r∈D.1:=hAr (ljF.lkq S.toProjModel (π.coeff a) r)
 have hr_ya:S.coords r/π.y a∈D.1:=hBa (Algebra.subset_adjoin ⟨r,rfl⟩)
 have hord0:S.k7P D (S.coords r/π.y a)=0:=by
  have h1:=(lpy S D (div_ne_zero (S.k6P r) (π.lkI a))).mpr hr_ya
  have h2:=(lpy S D (div_ne_zero (π.lkI a) (S.k6P r))).mpr hya_r
  rw[show π.y a/S.coords r=(S.coords r/π.y a)⁻¹ from (inv_div _ _).symm,lcj] at h2
  omega
 have h2:S.k7P D (π.y a/π.y 0)= -π.lka 0 D:=by
  have hlin:=congr_arg (fun div:S.Div=>div D) (π.lkc 0 a)
  rw[Finsupp.add_apply,(π.lkd a D).mpr hBa,
   S.k3E (div_ne_zero (π.lkI a) (π.lkI 0))] at hlin
  omega
 have heq:S.coords r/π.y 0=(S.coords r/π.y a)*(π.y a/π.y 0):=by
  field_simp [π.lkI 0,π.lkI a]
 rw[heq,lco S D (div_ne_zero (S.k6P r) (π.lkI a))
  (div_ne_zero (π.lkI a) (π.lkI 0)),hord0,h2,zero_add]
private lemma lur{S:k6J C K}(π:ljD S)
  (E:S.toProjModel.gfg)(hBE:∀a:Fin 3,π.B a≤E.1)
  (m e:ℕ){N:ℕ}
  (t:Fin N→lov S ((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single E 1))
  (hgen:∀(a:Fin 3)(x:K),
   lpS π a ((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single E 1) x →
   ∃c:Fin N→π.P a,x= ∑j,(c j).1*(t j).1):
  let De:S.Div:=(m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single E 1
  (∀P:S.toProjModel.k6E, ¬ P.k7O E →
   ∃j:Fin N,(t j).1≠0 ∧
    IsUnit (⟨(t j).1/lqr S P De,lrT S P De (t j).2⟩:P.1)) ∧
  (∀D':S.toProjModel.gfg,D'≠E →
   ∃j:Fin N,(t j).1≠0∧S.k7P D' (t j).1= -De D'):=by
 intro De
 have hord_ya_pow:∀(a:Fin 3) (D':S.toProjModel.gfg),π.B a≤D'.1 →
   S.k7P D' ((π.y a/π.y 0)^m)= -((m:ℤ)•π.lka 0) D':=fun a D' hBa=>by
  have hlin:=congr_arg (fun div:S.Div=>div D') (π.lkc 0 a)
  rw[Finsupp.add_apply,(π.lkd a D').mpr hBa,
   S.k3E (div_ne_zero (π.lkI a) (π.lkI 0))] at hlin
  rw[lcr S D' (div_ne_zero (π.lkI a) (π.lkI 0)) m,Finsupp.smul_apply,smul_eq_mul]
  have hord1:S.k7P D' (π.y a/π.y 0)= -π.lka 0 D':=by omega
  rw[hord1];ring
 constructor
 · intro P hnotE
   obtain⟨a,hBaP⟩:=π.ljM P
   let pE:Ideal (π.B a):=(maximalIdeal E.1).comap (Subalgebra.inclusion (hBE a)).toRingHom
   let mP:Ideal (π.B a):=(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom
   have hnot_le:¬ (pE≤ mP):=fun hle=>by
    apply hnotE
    have hPloc:=(lpK.lqq π a P hBaP).2
    have hEloc:=(los.lpp π a E (hBE a)).2.2
    change P.1≤E.1;rw[hPloc,hEloc]
    rintro z ⟨r,s,hs,rfl⟩;exact⟨r,s,fun h=>hs (hle h),rfl⟩
   obtain⟨f,hfE,hfP⟩:∃f∈pE,f∉mP:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have hf0:f.1≠0:=fun h0=>hfP (by rw[show f=0 from Subtype.ext h0];exact mP.zero_mem)
   let x:K:=(π.y a/π.y 0)^m*f.1^e
   have hx0:x≠0:=mul_ne_zero (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0)
   have hx_pred:lpS π a De x:=by
    right;intro D' hBa'
    rw[lco S D' (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D' hBa',lcr S D' hf0 e]
    by_cases hDE:D'=E
    · subst hDE
      have hpos:0<S.k7P D' f.1:=(k67 D'.1 hf0).mpr ⟨hBE a f.2,hfE⟩
      change -(((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single D' 1:S.Div) D')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
      nlinarith
    · have hnn:0≤S.k7P D' f.1:=(lpy S D' hf0).mpr (hBa' f.2)
      change -(((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single E 1:S.Div) D')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hDE,smul_zero,sub_zero]
      nlinarith
   obtain⟨c,hc⟩:=hgen a x hx_pred
   have hx_unit:IsUnit (⟨x/lqr S P De,lqg π a P hBaP De hx_pred⟩:P.1):=by
    obtain⟨hmem,hu⟩:=luk S P hx0 (lqs S P De) fun D' hPD'=>by
     have hD'E:D'≠E:=fun hEq=>hnotE (hEq ▸ hPD')
     have hfu:IsUnit (⟨f.1,hBaP f.2⟩:P.1):=IsLocalRing.notMem_maximalIdeal.mp hfP
     have hford0:S.k7P D' f.1=0:=
      (k61 D'.1 hf0).mpr ⟨hPD' (hBaP f.2),hfu.map (Subalgebra.inclusion hPD').toRingHom⟩
     rw[lqz S P De D' hPD',
      lco S D' (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0),
      hord_ya_pow a D' (le_trans hBaP hPD'),lcr S D' hf0 e,hford0,mul_zero,add_zero]
     simp only[De,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
    exact hu
   by_contra hall;push Not at hall
   have hsum_m:(⟨x/lqr S P De,lqg π a P hBaP De hx_pred⟩:P.1)∈maximalIdeal P.1:=by
    have heq:(⟨x/lqr S P De,lqg π a P hBaP De hx_pred⟩:P.1) =
      ∑j:Fin N,(⟨(c j).1,hBaP (π.ljE a (c j).2)⟩:P.1) *
       ⟨(t j).1/lqr S P De,lrT S P De (t j).2⟩:=by
     apply Subtype.ext
     change x/lqr S P De=(Subalgebra.val P.1) (∑j:Fin N,_)
     rw[map_sum,hc,div_eq_mul_inv,Finset.sum_mul]
     refine Finset.sum_congr rfl fun j _=>by
      change (c j).1*(t j).1*(lqr S P De)⁻¹=(c j).1*((t j).1/lqr S P De);ring
    rw[heq]
    refine(maximalIdeal P.1).sum_mem fun j _=>(maximalIdeal P.1).mul_mem_left _ ?_
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu
    by_cases ht0:(t j).1=0
    · have h0:(⟨(t j).1/lqr S P De,lrT S P De (t j).2⟩:P.1)=0:=
       Subtype.ext (by change (t j).1/lqr S P De=0;rw[ht0,zero_div])
      exact not_isUnit_zero (h0 ▸ hu)
    · exact hall j ht0 hu
   exact(IsLocalRing.mem_maximalIdeal _).mp hsum_m hx_unit
 · intro D' hD'E
   obtain⟨a,hBaD⟩:=π.ljN D'
   let pE:Ideal (π.B a):=(maximalIdeal E.1).comap (Subalgebra.inclusion (hBE a)).toRingHom
   let pD:Ideal (π.B a):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hBaD).toRingHom
   have hnot_le:¬ (pE≤pD):=fun hle=>by
    have hEloc:=(los.lpp π a E (hBE a)).2.2
    have hDloc:=(los.lpp π a D' hBaD).2.2
    have hD_le_E:D'.1≤E.1:=by
     rw[hDloc,hEloc]
     rintro z ⟨r,s,hs,rfl⟩;exact⟨r,s,fun h=>hs (hle h),rfl⟩
    have hdom:ProjModel.k6G D'.1 E.1:=by
     refine⟨hD_le_E,fun z hz=> ?_⟩
     by_contra hnotm
     have hzu:IsUnit (⟨z.1,hD_le_E z.2⟩:E.1):=IsLocalRing.notMem_maximalIdeal.mp hnotm
     have hz0:z.1≠0:=fun h0=>not_isUnit_zero
      (Subtype.ext (show(⟨z.1,hD_le_E z.2⟩:E.1).1=(0:E.1).1 from h0) ▸ hzu)
     have hzinv:z.1⁻¹∈E.1:=luP (hD_le_E z.2) hzu
     have hord_pos:0<k6Q D'.1 z.1:=(k67 D'.1 hz0).mpr ⟨z.2,hz⟩
     obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible E.1
     have hϖ0:ϖ.1≠0:=fun h0=>hϖ.ne_zero (Subtype.ext h0)
     let n:ℕ:=(-k6Q D'.1 ϖ.1⁻¹).toNat
     have hpow:k6Q D'.1 (z.1^n)=(n:ℤ)*k6Q D'.1 z.1:=by
      induction n with
      | zero=>simp[k66]
      | succ k ih=>rw[pow_succ,k63 D'.1 (pow_ne_zero k hz0) hz0,ih];push_cast;ring
     have hmul_D:z.1^n*ϖ.1⁻¹∈D'.1:=(k64 D'.1 (mul_ne_zero (pow_ne_zero n hz0) (inv_ne_zero hϖ0))).mp (by
      rw[k63 D'.1 (pow_ne_zero n hz0) (inv_ne_zero hϖ0),hpow]
      have hn1: -k6Q D'.1 ϖ.1⁻¹≤(n:ℤ):=Int.self_le_toNat _
      have hn2:(0:ℤ)≤(n:ℤ):=Int.natCast_nonneg n
      nlinarith)
     have hϖinv:ϖ.1⁻¹∈E.1:=by
      have heq:ϖ.1⁻¹=(z.1⁻¹)^n*(z.1^n*ϖ.1⁻¹):=by
       rw[inv_pow, ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hz0),one_mul]
      rw[heq];exact E.1.mul_mem (E.1.pow_mem hzinv n) (hD_le_E hmul_D)
     exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨⟨ϖ.1⁻¹,hϖinv⟩,Subtype.ext (mul_inv_cancel₀ hϖ0)⟩)
    exact hD'E (Subtype.ext (lsq hdom))
   obtain⟨f,hfE,hfD⟩:∃f∈pE,f∉pD:=IsConcreteLE.not_le_iff_exists.mp hnot_le
   have hf0:f.1≠0:=fun h0=>hfD (by rw[show f=0 from Subtype.ext h0];exact pD.zero_mem)
   let x:K:=(π.y a/π.y 0)^m*f.1^e
   have hx0:x≠0:=mul_ne_zero (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0)
   have hx_pred:lpS π a De x:=by
    right;intro D'' hBa''
    rw[lco S D'' (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D'' hBa'',lcr S D'' hf0 e]
    by_cases hDE:D''=E
    · subst hDE
      have hpos:0<S.k7P D'' f.1:=(k67 D''.1 hf0).mpr ⟨hBE a f.2,hfE⟩
      change -(((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single D'' 1:S.Div) D'')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
      nlinarith
    · have hnn:0≤S.k7P D'' f.1:=(lpy S D'' hf0).mpr (hBa'' f.2)
      change -(((m:ℤ)•π.lka 0-(e:ℤ)•Finsupp.single E 1:S.Div) D'')≤_
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hDE,smul_zero,sub_zero]
      nlinarith
   obtain⟨c,hc⟩:=hgen a x hx_pred
   have hx_ord:S.k7P D' x= -De D':=by
    have hfu:IsUnit (⟨f.1,hBaD f.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hfD
    have hford0:S.k7P D' f.1=0:=(k61 D'.1 hf0).mpr ⟨hBaD f.2,hfu⟩
    rw[lco S D' (pow_ne_zero m (div_ne_zero (π.lkI a) (π.lkI 0))) (pow_ne_zero e hf0),
     hord_ya_pow a D' hBaD,lcr S D' hf0 e,hford0,mul_zero,add_zero]
    simp only[De,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
   by_contra hall;push Not at hall
   have hgt_all:∀j:Fin N,(c j).1*(t j).1=0∨ -De D'<S.k7P D' ((c j).1*(t j).1):=fun j=>by
    by_cases hcj:(c j).1=0
    · exact Or.inl (by rw[hcj,zero_mul])
    · by_cases htj:(t j).1=0
      · exact Or.inl (by rw[htj,mul_zero])
      · right
        have h1:0≤S.k7P D' (c j).1:=(lpy S D' hcj).mpr (hBaD (π.ljE a (c j).2))
        have h2: -De D'≤S.k7P D' (t j).1:=(lpt.mp (t j).2).resolve_left htj D'
        have hne:=hall j htj
        rw[lco S D' hcj htj];omega
   have hsum_gt:∀T:Finset (Fin N),
     (∑j∈T,(c j).1*(t j).1)=0∨ -De D'<S.k7P D' (∑j∈T,(c j).1*(t j).1):=fun T=>by
    induction T using Finset.induction_on with
    | empty=>exact Or.inl rfl
    | insert j T hj ih=>
     rw[Finset.sum_insert hj]
     by_cases h10:(c j).1*(t j).1=0
     · rw[h10,zero_add];exact ih
     · by_cases h20:(∑k∈T,(c k).1*(t k).1)=0
       · rw[h20,add_zero];exact hgt_all j
       · by_cases h0:(c j).1*(t j).1 + ∑k∈T,(c k).1*(t k).1=0
         · exact Or.inl h0
         · right
           have h1:=(hgt_all j).resolve_left h10
           have h2:=ih.resolve_left h20
           have hmin:=lpv S D' h10 h20 h0
           omega
   rcases hsum_gt Finset.univ with h0 | hgt
   · exact hx0 (hc.trans h0)
   · rw[←hc,hx_ord] at hgt;omega
private lemma luS{S:k6J C K}(π:ljD S)
  (E:S.toProjModel.gfg)(hsmooth:lcC S E)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.k6E // P.k7O E })(a:P.1.1),
   a≠0→ S.k7P E a.1=0 →
    (k4t.k4H P.1.1 a (kZy S P.1 E):ℤ) =
     ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  (Dr:S.Div)
  (hsurj:Function.Surjective (llo.lk7 (lqc (lqm π Dr E))))
  {g:K}(hg0:g≠0)(hnotE:E∉(Dr+S.k3D g).support)
  (f:ge2.k3Y C (IsLocalRing.ResidueField E.1) (lrk S E e (Dr+S.k3D g))):
  ∃x:lov S (Dr+S.k3D g),
   ∃hxE:x.1∈E.1,IsLocalRing.residue E.1 ⟨x.1,hxE⟩=f.1:=by
 obtain⟨Φ,hΦ_compat⟩:=lqQ π E hsmooth e he_len hnotE
 let eO:=lrf π Dr hg0
 let eQ:=lrg π E Dr hg0
 obtain⟨s_Dr,hs_Dr⟩:=hsurj (eQ.lqR (Φ.symm f))
 let s_sh:llo.H0 (loq π (Dr+S.k3D g)):=eO.lqR.symm s_Dr
 let x:lov S (Dr+S.k3D g):=loi π (Dr+S.k3D g) s_sh
 have hcomm:eQ.lqR (llo.lk7 (lqc (lqm π (Dr+S.k3D g) E)) s_sh) =
   llo.lk7 (lqc (lqm π Dr E)) s_Dr:=by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Submodule.Quotient.mk (eO.hom.f0 (eO.inv.f0 s_Dr.1.1))=Submodule.Quotient.mk s_Dr.1.1
    rw[eO.kvJ]
  · change Submodule.Quotient.mk (eO.hom.f1 (eO.inv.f1 s_Dr.1.2.1))=Submodule.Quotient.mk s_Dr.1.2.1
    rw[eO.kvK]
  · change Submodule.Quotient.mk (eO.hom.f2 (eO.inv.f2 s_Dr.1.2.2))=Submodule.Quotient.mk s_Dr.1.2.2
    rw[eO.lrq]
 have hEq:llo.lk7 (lqc (lqm π (Dr+S.k3D g) E)) s_sh=Φ.symm f:=
  eQ.lqR.injective (hcomm.trans hs_Dr)
 have h1:=hΦ_compat x
 rw[LinearEquiv.symm_apply_apply,hEq,Φ.apply_symm_apply] at h1
 exact⟨x,_,h1.symm⟩
private lemma lun{L:Type*} [Field L][Algebra C L]
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (ge2.k1y C) L][IsScalarTower (ge2.k1y C) (RatFunc C) L]
  [IsScalarTower C (ge2.k1y C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (hg0:ge2.k2z C L=0)
  (Δ:ge2.Divisor C L)(hdeg:ge2.Divisor.deg C L Δ=0):
  ∃f:ge2.k3Y C L Δ,f.1≠0 ∧
   ∀v:ge2.Place C L,ge2.Place.ord C L v f.1= -Δ v:=by
 have hrr:=ge2.k3T C L Δ
 have hKsub:ge2.Divisor.deg C L (ge2.k1G C L-Δ)<0:=by
  rw[ge2.Divisor.k1Z,ge2.k1S C L,hg0,hdeg];omega
 have hrrK0:=ge2.k3W C L hKsub
 have hdim1:ge2.k3V C L Δ=1:=by
  rw[hrrK0,hdeg,hg0] at hrr;omega
 have hne_bot:ge2.k3Y C L Δ≠ ⊥ := fun hbot=>by
  have:ge2.k3V C L Δ=0:=by unfold ge2.k3V;rw[hbot,finrank_bot]
  omega
 obtain⟨f,hf_mem,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
 refine⟨⟨f,hf_mem⟩,hf0,fun v=> ?_⟩
 let E_eff:ge2.Divisor C L:=ge2.k3D C L f+Δ
 have hnn:∀w:ge2.Place C L,0≤E_eff w:=fun w=>by
  dsimp only[E_eff]
  rw[Finsupp.add_apply,ge2.k3E C L hf0]
  have hle:=(ge2.Place.k4j C L w hf0 (Δ w)).mp (hf_mem w)
  omega
 have hdegE:ge2.Divisor.deg C L E_eff=0:=by
  dsimp only[E_eff]
  rw[ge2.Divisor.deg_add,ge2.k1X C L hf0,hdeg,zero_add]
 have hEv0:E_eff v=0:=by
  by_contra hne
  have hv_mem:v∈E_eff.support:=Finsupp.mem_support_iff.mpr hne
  have hpos:1≤E_eff v*(ge2.Place.deg C L v:ℤ):=by
   rw[ge2.Place.k1T C L v,Nat.cast_one,mul_one]
   have:=hnn v;omega
  have hsum_ge:=Finset.single_le_sum
   (f:=fun w=>E_eff w*(ge2.Place.deg C L w:ℤ))
   (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
  have hdeg0: ∑w∈E_eff.support,E_eff w*(ge2.Place.deg C L w:ℤ)=0:=hdegE
  linarith
 have h1:ge2.Place.ord C L v f+Δ v=0:=by
  simpa[E_eff,Finsupp.add_apply,ge2.k3E C L hf0] using hEv0
 change ge2.Place.ord C L v f= -Δ v;omega
private lemma luT{S:k6J C K}
  (E:S.toProjModel.gfg)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (e:{ P:S.toProjModel.k6E // P.k7O E } ≃ ge2.Place C (IsLocalRing.ResidueField E.1))
  (he_len:∀(P:{ P:S.toProjModel.k6E // P.k7O E })(a:P.1.1),
   a≠0→ S.k7P E a.1=0 →
    (k4t.k4H P.1.1 a (kZy S P.1 E):ℤ) =
     ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨a.1,P.2 a.2⟩))
  {Dr:S.Div}{g:K}(hg0:g≠0)(hnotE:E∉(Dr+S.k3D g).support)
  {x:lov S (Dr+S.k3D g)}{hxE:x.1∈E.1}
  (hres_ne0:IsLocalRing.residue E.1 ⟨x.1,hxE⟩≠0)
  (P:{ P:S.toProjModel.k6E // P.k7O E })
  {denom:K}(hdenom0:denom≠0)
  (hdenom_ord:∀D':S.toProjModel.gfg,P.1.k7O D'→ S.k7P D' denom= -Dr D'):
  ∃hmem:(g*x.1)/denom∈P.1.1,
   (k4t.k4H P.1.1 ⟨(g*x.1)/denom,hmem⟩ (kZy S P.1 E):ℤ) =
    ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P) (IsLocalRing.residue E.1 ⟨x.1,hxE⟩) +
    lrk S E e (Dr+S.k3D g) (e P):=by
 have hx0:x.1≠0:=fun h0=>hres_ne0 (by rw[show(⟨x.1,hxE⟩:E.1)=0 from Subtype.ext h0,map_zero])
 have hx_ordE:S.k7P E x.1=0:=by
  have hnn:=(lpy S E hx0).mpr hxE
  by_contra hne0
  have hpos:0<S.k7P E x.1:=by omega
  exact hres_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr ((k67 E.1 hx0).mp hpos).2)
 let Dsh:=Dr+S.k3D g
 have hunit_fac:∃hu:(g*lqr S P.1 Dsh)/denom∈P.1.1,
   IsUnit (⟨(g*lqr S P.1 Dsh)/denom,hu⟩:P.1.1):=
  luk S P.1 (mul_ne_zero hg0 (lqs S P.1 Dsh)) hdenom0 fun D' hPD'=>by
   rw[lco S D' hg0 (lqs S P.1 Dsh),lqz S P.1 Dsh D' hPD',
    hdenom_ord D' hPD']
   dsimp only[Dsh];rw[Finsupp.add_apply,S.k3E hg0];ring
 obtain⟨k8s,hu_unit⟩:=hunit_fac
 have ha_mem:x.1/lqr S P.1 Dsh∈P.1.1:=lrT S P.1 Dsh x.2
 let aP:P.1.1:=⟨x.1/lqr S P.1 Dsh,ha_mem⟩
 let uP:P.1.1:=⟨(g*lqr S P.1 Dsh)/denom,k8s⟩
 have hprod_eq:(g*x.1)/denom=aP.1*uP.1:=by
  dsimp only[aP,uP];field_simp [lqs S P.1 Dsh,hdenom0]
 have hmem:(g*x.1)/denom∈P.1.1:=hprod_eq ▸ P.1.1.mul_mem aP.2 uP.2
 refine⟨hmem, ?_⟩
 have hsub_eq:(⟨(g*x.1)/denom,hmem⟩:P.1.1)=aP*uP:=Subtype.ext hprod_eq
 rw[hsub_eq]
 have ha_ne0:aP≠0:=fun h0=>div_ne_zero hx0 (lqs S P.1 Dsh) (congr_arg Subtype.val h0)
 have hu_ne0:uP≠0:=hu_unit.ne_zero
 have hDshE0:Dsh E=0:=Finsupp.notMem_support_iff.mp hnotE
 have ha_ordE:S.k7P E aP.1=0:=by
  change S.k7P E (x.1/lqr S P.1 Dsh)=0
  rw[lci S E hx0 (lqs S P.1 Dsh),hx_ordE,lqz S P.1 Dsh E P.2,hDshE0]
  omega
 have hcop_a:∀(p:Ideal P.1.1) [p.IsPrime],p.height=1→ ¬ (aP∈p∧kZy S P.1 E∈p):=fun p hp hht ⟨hap,hep⟩=>by
  have hq:=k8H S P.1 E P.2
  have hq_span:=k8z S P.1 E P.2
  have hle:Ideal.span ({kZy S P.1 E}:Set P.1.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr hep
  have:(Ideal.span ({kZy S P.1 E}:Set P.1.1)).IsPrime:=hq_span ▸ hq.1
  have hp_lt:p< maximalIdeal P.1.1:=
   lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((k4s.k4A p).mp hht).2
  have hEq_p:=(k4s.k4v (hq_span ▸ hq.2.1) hp_lt hle).symm
  rw[hEq_p] at hap
  obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
  have hq0:q.1≠0:=fun h0=>ha_ne0 (by rw[show q=0 from Subtype.ext h0,mul_zero] at hq_eq;exact hq_eq)
  have hval:aP.1=(kZy S P.1 E).1*q.1:=congr_arg Subtype.val hq_eq
  rw[hval,lco S E (k8A S P.1 E) hq0,k8G S P.1 E P.2] at ha_ordE
  have hq_nn:0≤S.k7P E q.1:=(lpy S E hq0).mpr (P.2 q.2)
  omega
 have hcop_u:∀(p:Ideal P.1.1) [p.IsPrime],p.height=1→ ¬ (uP∈p∧kZy S P.1 E∈p):=
  fun p hp _ ⟨hup,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hup hu_unit)
 rw[k4t.k4J ha_ne0 hu_ne0 (k8x S P.1 E) hcop_a hcop_u,
  k4t.k4L P.1.1 hu_unit,add_zero,he_len P aP ha_ne0 ha_ordE]
 have hld_ordE:S.k7P E (lqr S P.1 Dsh)=0:=by
  rw[lqz S P.1 Dsh E P.2,hDshE0,neg_zero]
 have hld_E:lqr S P.1 Dsh∈E.1:=(lpy S E (lqs S P.1 Dsh)).mp hld_ordE.ge
 have hld_res0:IsLocalRing.residue E.1 ⟨lqr S P.1 Dsh,hld_E⟩≠0:=fun h0=>by
  have hpos:0<S.k7P E (lqr S P.1 Dsh):=
   (k67 E.1 (lqs S P.1 Dsh)).mpr ⟨hld_E,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
  omega
 have hres_div:IsLocalRing.residue E.1 ⟨aP.1,P.2 aP.2⟩ =
   IsLocalRing.residue E.1 ⟨x.1,hxE⟩/IsLocalRing.residue E.1 ⟨lqr S P.1 Dsh,hld_E⟩:=by
  rw[eq_div_iff hld_res0, ←map_mul];congr 1;apply Subtype.ext
  change (x.1/lqr S P.1 Dsh)*lqr S P.1 Dsh=x.1
  exact div_mul_cancel₀ _ (lqs S P.1 Dsh)
 rw[hres_div,ge2.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P) hres_ne0 hld_res0]
 have hld_place:ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
   (IsLocalRing.residue E.1 ⟨lqr S P.1 Dsh,hld_E⟩)= -lrk S E e Dsh (e P):=by
  rw[lrl S E e hnotE P]
  have hprod_ord:∀T:Finset S.toProjModel.gfg,E∉T →
    ∃(hm:(∏D'∈T,(kZy S P.1 D').1^(-Dsh D'))∈E.1),
     IsLocalRing.residue E.1 ⟨∏D'∈T,(kZy S P.1 D').1^(-Dsh D'),hm⟩≠0 ∧
     ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      (IsLocalRing.residue E.1 ⟨∏D'∈T,(kZy S P.1 D').1^(-Dsh D'),hm⟩) =
      ∑D'∈T,(-Dsh D')*(laJ S P.1 D' E:ℤ):=fun T=>by
   induction T using Finset.induction_on with
   | empty=>
    intro _
    refine⟨E.1.one_mem,by change IsLocalRing.residue E.1 1≠0;rw[map_one];exact one_ne_zero, ?_⟩
    simp only[Finset.prod_empty,Finset.sum_empty]
    exact ge2.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
   | insert D' T hD'T ih=>
    intro hEn
    have hD'E:D'≠E:=fun hEq=>hEn (hEq ▸ Finset.mem_insert_self _ _)
    obtain⟨hmT,hresT,hordT⟩:=ih (fun h=>hEn (Finset.mem_insert_of_mem h))
    have hloc_ord0:S.k7P E (kZy S P.1 D').1=0:=k8F S P.1 P.2 hD'E
    have hloc_ne0:=k8A S P.1 D'
    have hpow_ne0:(kZy S P.1 D').1^(-Dsh D')≠0:=zpow_ne_zero _ hloc_ne0
    have hpow_ord0:S.k7P E ((kZy S P.1 D').1^(-Dsh D'))=0:=by
     have hzpow:∀k:ℤ,S.k7P E ((kZy S P.1 D').1^k)=k*S.k7P E (kZy S P.1 D').1:=fun k=>by
      cases k with
      | ofNat n=>change S.k7P E ((kZy S P.1 D').1^(n:ℤ))=_;rw[zpow_natCast,lcr S E hloc_ne0 n];rfl
      | negSucc n=>
       rw[zpow_negSucc,lcj S E ((kZy S P.1 D').1^(n+1)),lcr S E hloc_ne0 (n+1)]
       change -(((n+1:ℕ):ℤ)*_)= -(↑(n+1):ℤ)*_;ring
     rw[hzpow,hloc_ord0,mul_zero]
    have hmPow:(kZy S P.1 D').1^(-Dsh D')∈E.1:=(lpy S E hpow_ne0).mp hpow_ord0.ge
    have hresLoc_ne0:IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩≠0:=fun h0=>by
     have hpos:0<S.k7P E (kZy S P.1 D').1:=
      (k67 E.1 hloc_ne0).mpr ⟨P.2 (kZy S P.1 D').2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
     omega
    have hresPow_gen:∀(k:ℤ) (hk:(kZy S P.1 D').1^k∈E.1),
      IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1^k,hk⟩ =
       (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩)^k:=fun k=>by
     cases k with
     | ofNat n=>
      intro hk
      have heq:(⟨(kZy S P.1 D').1^Int.ofNat n,hk⟩:E.1) =
        ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩^n:=
       Subtype.ext (by change (kZy S P.1 D').1^(n:ℤ)=_;rw[zpow_natCast,Subalgebra.coe_pow])
      rw[heq,map_pow]
      change (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩)^n =
       (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩)^(n:ℤ)
      rw[zpow_natCast]
     | negSucc n=>
      intro hk
      conv_rhs=>rw[zpow_negSucc]
      apply mul_right_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0)
      rw[inv_mul_cancel₀ (pow_ne_zero (n+1) hresLoc_ne0), ←map_pow, ←map_mul]
      have h1:(⟨(kZy S P.1 D').1^Int.negSucc n,hk⟩:E.1) *
        ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩^(n+1)=1:=
       Subtype.ext (by
        change (kZy S P.1 D').1^Int.negSucc n*(kZy S P.1 D').1^(n+1)=1
        rw[zpow_negSucc,inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)])
      rw[h1,map_one]
    have hresPow_eq:=hresPow_gen (-Dsh D') hmPow
    have hresPow_ne0:IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1^(-Dsh D'),hmPow⟩≠0:=by
     rw[hresPow_eq];exact zpow_ne_zero _ hresLoc_ne0
    have hmIns:(∏z∈insert D' T,(kZy S P.1 z).1^(-Dsh z))∈E.1:=by
     rw[Finset.prod_insert hD'T];exact E.1.mul_mem hmPow hmT
    have hresIns:IsLocalRing.residue E.1 ⟨∏z∈insert D' T,(kZy S P.1 z).1^(-Dsh z),hmIns⟩ =
      IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1^(-Dsh D'),hmPow⟩ *
      IsLocalRing.residue E.1 ⟨∏z∈T,(kZy S P.1 z).1^(-Dsh z),hmT⟩:=by
     rw[←map_mul];congr 1;apply Subtype.ext;exact Finset.prod_insert hD'T
    refine⟨hmIns,by rw[hresIns];exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
    have hplace_zpow:∀k:ℤ,ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
      ((IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩)^k) =
      k*ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
       (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩):=fun k=>by
     have hnat:∀n:ℕ,ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
       ((IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩)^n) =
       (n:ℤ)*ge2.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
        (IsLocalRing.residue E.1 ⟨(kZy S P.1 D').1,P.2 (kZy S P.1 D').2⟩):=fun n=>by
      induction n with
      | zero=>simp[ge2.Place.ord_one]
      | succ m ih=>
       rw[pow_succ,ge2.Place.ord_mul C _ (e P) (pow_ne_zero m hresLoc_ne0) hresLoc_ne0,ih]
       push_cast;ring
     cases k with
     | ofNat n=>change ge2.Place.ord C _ (e P) (_^(n:ℤ))=_;rw[zpow_natCast,hnat n];rfl
     | negSucc n=>
      rw[zpow_negSucc,ge2.Place.ord_inv C _ (e P) (pow_ne_zero (n+1) hresLoc_ne0),hnat (n+1)]
      change -(((n+1:ℕ):ℤ)*_)= -(↑(n+1):ℤ)*_;ring
    rw[hresIns,ge2.Place.ord_mul C _ (e P) hresPow_ne0 hresT,hordT,hresPow_eq,hplace_zpow,
     ←he_len P (kZy S P.1 D') (k8x S P.1 D') hloc_ord0,Finset.sum_insert hD'T]
    rfl
  obtain⟨hm,_,hord⟩:=hprod_ord Dsh.support hnotE
  have hEq:(⟨lqr S P.1 Dsh,hld_E⟩:E.1)=⟨∏D'∈Dsh.support,(kZy S P.1 D').1^(-Dsh D'),hm⟩:=rfl
  rw[hEq,hord, ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun D' _=>by ring
 dsimp only[Dsh] at hld_place
 rw[hld_place];omega
private lemma luR(S:k6J C K)(E:S.toProjModel.gfg)
  {P:S.toProjModel.k6E}(hPE:P.k7O E){a:P.1}(ha0:a≠0)(ha_ordE:S.k7P E a.1=0)
  (hlen:k4t.k4H P.1 a (kZy S P E)=0):
  IsUnit a:=by
 by_contra hnu
 have ham:a∈maximalIdeal P.1:=(IsLocalRing.mem_maximalIdeal _).mpr hnu
 have hle_m:Ideal.span ({a,kZy S P E}:Set P.1)≤ maximalIdeal P.1:=by
  rw[Ideal.span_le];rintro z (rfl | rfl)
  · exact ham
  · exact IsLocalRing.le_maximalIdeal (k8z S P E hPE ▸
     (k8H S P E hPE).1).ne_top (Ideal.subset_span rfl)
 have hnt:Nontrivial (P.1 ⧸ Ideal.span ({a,kZy S P E}:Set P.1)):=
  Ideal.Quotient.nontrivial_iff.mpr fun htop=>
   (maximalIdeal.isMaximal P.1).ne_top (eq_top_iff.mpr (htop ▸ hle_m))
 have hfin:Module.length P.1 (P.1 ⧸ Ideal.span ({a,kZy S P E}:Set P.1))≠ ⊤ :=
  k4t.k4G ha0 fun p hp hht ⟨hap,hep⟩=>by
   have hq:=k8H S P E hPE
   have hq_span:=k8z S P E hPE
   have hle:Ideal.span ({kZy S P E}:Set P.1)≤p:=(Ideal.span_singleton_le_iff_mem p).mpr hep
   have:(Ideal.span ({kZy S P E}:Set P.1)).IsPrime:=hq_span ▸ hq.1
   have hp_lt:p< maximalIdeal P.1:=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) ((k4s.k4A p).mp hht).2
   have hEq_p:=(k4s.k4v (hq_span ▸ hq.2.1) hp_lt hle).symm
   rw[hEq_p] at hap
   obtain⟨q,hq_eq⟩:=Ideal.mem_span_singleton.mp hap
   have hq0:q.1≠0:=fun h0=>ha0 (by rw[show q=0 from Subtype.ext h0,mul_zero] at hq_eq;exact hq_eq)
   have hval:a.1=(kZy S P E).1*q.1:=congr_arg Subtype.val hq_eq
   rw[hval,lco S E (k8A S P E) hq0,k8G S P E hPE] at ha_ordE
   have hq_nn:0≤S.k7P E q.1:=(lpy S E hq0).mpr (hPE q.2)
   omega
 have hpos:=(Module.length_pos_iff (R:=P.1)).mpr hnt
 have h0:Module.length P.1 (P.1 ⧸ Ideal.span ({a,kZy S P E}:Set P.1))=0:=by
  rw[←ENat.natCast_toNat hfin]
  change (k4t.k4H P.1 a (kZy S P E):ℕ∞)=0
  rw[hlen];rfl
 exact(ne_of_gt hpos) h0
private lemma add_divSpace_sub_twoE_preserves_E'(S:k6J C K)(E:S.toProjModel.gfg)
  (H':S.Div){s δ:K}(hs0:s≠0)
  (hs:s∈lov S (H'-Finsupp.single E 1))
  (hs_ordE:S.k7P E s= -H' E+1)
  (hδ:δ∈lov S (H'-(2:ℤ)•Finsupp.single E 1)):
  (s+δ∈lov S (H'-Finsupp.single E 1)) ∧
  (s+δ≠0) ∧
  (S.k7P E (s+δ)= -H' E+1) ∧
  (∀(P:S.toProjModel.k6E),P.k7O E →
    ∀(hm1:s/(lqr S P H'*(kZy S P E).1)∈P.1),
   ∃hm2:(s+δ)/(lqr S P H'*(kZy S P E).1)∈P.1,
    (IsUnit (⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩:P.1) →
     IsUnit (⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩:P.1)) ∧
    k4t.k4H P.1
     ⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩ (kZy S P E) =
    k4t.k4H P.1
     ⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩ (kZy S P E)):=by
 have hδ_in_H1:δ∈lov S (H'-Finsupp.single E 1):=by
  by_cases hδ0:δ=0
  · exact Or.inl hδ0
  · right;intro D'
    have h1:=(lpt.mp hδ).resolve_left hδ0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1 ⊢;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1 ⊢;omega
 have hsum_mem:s+δ∈lov S (H'-Finsupp.single E 1):=
  (lov S (H'-Finsupp.single E 1)).add_mem hs hδ_in_H1
 have hsum_ne0:s+δ≠0:=by
  by_cases hδ0:δ=0
  · simpa[hδ0] using hs0
  · intro h0
    have hδ_eq:δ= -s:=eq_neg_of_add_eq_zero_right h0
    have hordδ:=(lpt.mp hδ).resolve_left hδ0 E
    rw[hδ_eq,lcp,hs_ordE,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
     smul_eq_mul,mul_one] at hordδ
    omega
 have hsum_ordE:S.k7P E (s+δ)= -H' E+1:=by
  by_cases hδ0:δ=0
  · simpa[hδ0] using hs_ordE
  · have hordδ: -H' E+2≤S.k7P E δ:=by
     have h1:=(lpt.mp hδ).resolve_left hδ0 E
     rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    have h1:=lpv S E hs0 hδ0 hsum_ne0
    have h2:=lpv S E hsum_ne0 (neg_ne_zero.mpr hδ0) (by simpa using hs0)
    rw[add_neg_cancel_right,lcp] at h2
    omega
 refine⟨hsum_mem,hsum_ne0,hsum_ordE,fun P hPE hm1=> ?_⟩
 have hq_mem:δ/(lqr S P H'*(kZy S P E).1^2)∈P.1:=by
  by_cases hδ0:δ=0
  · rw[hδ0,zero_div];exact P.1.zero_mem
  · refine lqu S P (Or.inr fun D' hPD'=> ?_)
    rw[lci S D' hδ0 (mul_ne_zero (lqs S P H') (pow_ne_zero 2 (k8A S P E))),
     lco S D' (lqs S P H') (pow_ne_zero 2 (k8A S P E)),
     lqz S P H' D' hPD',lcr S D' (k8A S P E) 2]
    have h1:=(lpt.mp hδ).resolve_left hδ0 D'
    by_cases hEq:D'=E
    · subst hEq;rw[k8G S P D' hPE]
      rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · rw[k8F S P hPD' (Ne.symm hEq)]
      rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;omega
 let qP:P.1:=⟨δ/(lqr S P H'*(kZy S P E).1^2),hq_mem⟩
 have hδ_div_eq:δ/(lqr S P H'*(kZy S P E).1)=(kZy S P E).1*qP.1:=by
  dsimp only[qP];field_simp [lqs S P H',k8A S P E]
 have hm2:(s+δ)/(lqr S P H'*(kZy S P E).1)∈P.1:=by
  rw[add_div,hδ_div_eq];exact P.1.add_mem hm1 (P.1.mul_mem (kZy S P E).2 qP.2)
 refine⟨hm2, ?_, ?_⟩
 · intro hu
   have heq:(⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩:P.1) =
     ⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩+kZy S P E*qP:=
    Subtype.ext (by change (s+δ)/_=s/_+(kZy S P E).1*qP.1;rw[add_div,hδ_div_eq])
   rw[heq]
   have hle_m:kZy S P E∈maximalIdeal P.1:=
    IsLocalRing.le_maximalIdeal (k8z S P E hPE ▸
     (k8H S P E hPE).1).ne_top (Ideal.subset_span rfl)
   by_contra hnu
   have hm_sum:(⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩:P.1)+kZy S P E*qP∈maximalIdeal P.1:=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
   have hm_s:(⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩:P.1)∈maximalIdeal P.1:=by
    have:=(maximalIdeal P.1).sub_mem hm_sum ((maximalIdeal P.1).mul_mem_right qP hle_m)
    simpa using this
   exact(IsLocalRing.mem_maximalIdeal _).mp hm_s hu
 · unfold k4t.k4H
   have hspan:Ideal.span ({(⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩:P.1),kZy S P E}:Set P.1) =
     Ideal.span ({(⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩:P.1),kZy S P E}:Set P.1):=by
    apply le_antisymm<;>rw[Ideal.span_le]
    · rintro z (rfl | rfl)
      · have heq:(⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩:P.1) =
          ⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩+qP*kZy S P E:=
         Subtype.ext (by change (s+δ)/_=s/_+qP.1*(kZy S P E).1;rw[add_div,hδ_div_eq];ring)
        rw[heq]
        exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
         (Ideal.mul_mem_left _ qP (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rintro z (rfl | rfl)
      · have heq:(⟨s/(lqr S P H'*(kZy S P E).1),hm1⟩:P.1) =
          ⟨(s+δ)/(lqr S P H'*(kZy S P E).1),hm2⟩-qP*kZy S P E:=
         Subtype.ext (by change s/_=(s+δ)/_-qP.1*(kZy S P E).1;rw[add_div,hδ_div_eq];ring)
        rw[heq]
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
         (Ideal.mul_mem_left _ qP (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   rw[hspan]
private lemma lua{S:k6J C K}(E:S.toProjModel.gfg)
  (H_big H':S.Div)(hH'_off:∀D':S.toProjModel.gfg,D'≠E→H' D'=H_big D')
  (hH'E_ge:(2:ℤ)≤H' E)(hHbigE:H_big E=0)
  (s0 s1_0:K)(luz:s0≠0)(luA:S.k7P E s0= -H' E)
  (luD:s1_0∈lov S H')
  (hgen2:∀D':S.toProjModel.gfg,D'≠E →
   ∃δ∈lov S (H_big-(2:ℤ)•Finsupp.single E 1),δ≠0∧S.k7P D' δ= -H_big D'):
  ∃δ∈lov S (H'-(2:ℤ)•Finsupp.single E 1),
   ∀D':S.toProjModel.gfg,D'∈(H'+S.k3D s0).support →
    s1_0+δ≠0∧S.k7P D' (s1_0+δ)= -H' D':=by
 let V₂:=lov S (H_big-(2:ℤ)•Finsupp.single E 1)
 have hV2_le:∀x∈V₂,x∈lov S (H'-(2:ℤ)•Finsupp.single E 1):=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(lpt.mp hx).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq
      simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,hHbigE] at h1 ⊢
      omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero,
       hH'_off D' hEq] at h1 ⊢
      exact h1
 let Z0:Finset S.toProjModel.gfg:=(H'+S.k3D s0).support
 have hZ0_neE:∀D'∈Z0,D'≠E:=fun D' hD' hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hD'
  rw[Finsupp.add_apply,S.k3E luz,luA] at hne;omega
 let W:S.toProjModel.gfg→ Submodule C V₂:=fun D'=>
  { carrier:={ v:V₂ | v.1=0∨ -H_big D'<S.k7P D' v.1 }
    zero_mem':=Or.inl rfl
    add_mem':=fun {a b} ha hb=>by
     change (a+b).1=0∨ -H_big D'<S.k7P D' (a+b).1
     by_cases ha0:a.1=0
     · rw[show(a+b).1=b.1 by change a.1+b.1=b.1;rw[ha0,zero_add]];exact hb
     · by_cases hb0:b.1=0
       · rw[show(a+b).1=a.1 by change a.1+b.1=a.1;rw[hb0,add_zero]];exact ha
       · by_cases hab:a.1+b.1=0
         · exact Or.inl hab
         · right
           have hmin:=lpv S D' ha0 hb0 hab
           have ha':=ha.resolve_left ha0
           have hb':=hb.resolve_left hb0
           change -H_big D'<S.k7P D' (a.1+b.1);omega
    smul_mem':=fun c {v} hv=>by
     change (c•v).1=0∨ -H_big D'<S.k7P D' (c•v).1
     rw[Submodule.coe_smul,Algebra.smul_def]
     by_cases hc:c=0
     · left;rw[hc,map_zero,zero_mul]
     · by_cases hv0:v.1=0
       · left;rw[hv0,mul_zero]
       · right
         have hcK:algebraMap C K c≠0:=(map_ne_zero_iff _ (algebraMap C K).injective).mpr hc
         have hcu:IsUnit (algebraMap C D'.1 c):=(isUnit_iff_ne_zero.mpr hc).map (algebraMap C D'.1)
         have hc_ord:S.k7P D' (algebraMap C K c)=0:=
          (k61 D'.1 hcK).mpr ⟨D'.1.algebraMap_mem c,hcu⟩
         rw[lco S D' hcK hv0,hc_ord,zero_add]
         exact hv.resolve_left hv0 }
 have hW_proper:∀D'∈Z0,W D'≠ ⊤ := fun D' hD' htop=>by
  obtain⟨δ,hδ_mem,hδ0,hδ_ord⟩:=hgen2 D' (hZ0_neE D' hD')
  have hmem:(⟨δ,hδ_mem⟩:V₂)∈W D':=htop.symm ▸ Submodule.mem_top
  have hgt: -H_big D'<S.k7P D' δ:=hmem.resolve_left hδ0
  omega
 obtain⟨t,ht⟩:=ljF.ljR Z0 W hW_proper
 have ht_ord:∀D'∈Z0,t.1≠0∧S.k7P D' t.1= -H' D':=fun D' hD'=>by
  have hnot:t∉W D':=ht D' hD'
  have ht0:t.1≠0:=fun h0=>hnot (Or.inl h0)
  have hnot_gt:¬ (-H_big D'<S.k7P D' t.1):=fun hgt=>hnot (Or.inr hgt)
  have hge: -H_big D'≤S.k7P D' t.1:=by
   have h1:=(lpt.mp t.2).resolve_left ht0 D'
   rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne (hZ0_neE D' hD'),smul_zero,sub_zero] at h1
   exact h1
  rw[hH'_off D' (hZ0_neE D' hD')]
  exact⟨ht0,by omega⟩
 let bad:Set C:= ⋃ D'∈Z0,{ c:C | s1_0+algebraMap C K c*t.1=0∨ -H' D'<S.k7P D' (s1_0+algebraMap C K c*t.1) }
 have hbad_fin:bad.Finite:=Z0.finite_toSet.biUnion fun D' hD'=>by
  refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂=> ?_
  by_contra hne
  obtain⟨ht0,ht_ordD⟩:=ht_ord D' hD'
  have hdiff_ne0:algebraMap C K (c₁-c₂)*t.1≠0:=
   mul_ne_zero ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne)) ht0
  have hdiff_ord:S.k7P D' (algebraMap C K (c₁-c₂)*t.1)= -H' D':=by
   have hcu:IsUnit (algebraMap C D'.1 (c₁-c₂)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap C D'.1)
   have hc_ord:S.k7P D' (algebraMap C K (c₁-c₂))=0:=
    (k61 D'.1 ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne))).mpr
     ⟨D'.1.algebraMap_mem _,hcu⟩
   rw[lco S D' ((map_ne_zero_iff _ (algebraMap C K).injective).mpr (sub_ne_zero.mpr hne)) ht0,
    hc_ord,zero_add,ht_ordD]
  have hsub_eq:algebraMap C K (c₁-c₂)*t.1 =
    (s1_0+algebraMap C K c₁*t.1) + -(s1_0+algebraMap C K c₂*t.1):=by
   rw[map_sub];ring
  by_cases h10:s1_0+algebraMap C K c₁*t.1=0
  · by_cases h20:s1_0+algebraMap C K c₂*t.1=0
    · rw[h10,h20,neg_zero,add_zero] at hsub_eq;exact hdiff_ne0 hsub_eq
    · rw[hsub_eq,h10,zero_add,lcp] at hdiff_ord
      have:=hc₂.resolve_left h20;omega
  · by_cases h20:s1_0+algebraMap C K c₂*t.1=0
    · rw[hsub_eq,h20,neg_zero,add_zero] at hdiff_ord
      have:=hc₁.resolve_left h10;omega
    · have hmin:=lpv S D' h10 (neg_ne_zero.mpr h20) (hsub_eq ▸ hdiff_ne0)
      rw[←hsub_eq,hdiff_ord,lcp] at hmin
      have:=hc₁.resolve_left h10;have:=hc₂.resolve_left h20;omega
 obtain⟨c,hc_not⟩:=(Set.infinite_univ.sdiff hbad_fin).nonempty
 have hδ_H':algebraMap C K c*t.1∈lov S (H'-(2:ℤ)•Finsupp.single E 1):=
  hV2_le _ (by rw[←Algebra.smul_def];exact V₂.smul_mem c t.2)
 have hδ_in_H':algebraMap C K c*t.1∈lov S H':=by
  by_cases h0:algebraMap C K c*t.1=0
  · exact Or.inl h0
  · right;intro D'
    have h1:=(lpt.mp hδ_H').resolve_left h0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;exact h1
 have hsum_H':s1_0+algebraMap C K c*t.1∈lov S H':=(lov S H').add_mem luD hδ_in_H'
 refine⟨algebraMap C K c*t.1,hδ_H',fun D' hD'=> ?_⟩
 have hnot_bad:¬ (s1_0+algebraMap C K c*t.1=0∨ -H' D'<S.k7P D' (s1_0+algebraMap C K c*t.1)):=
  fun hb=>hc_not.2 (Set.mem_biUnion hD' hb)
 push Not at hnot_bad
 exact⟨hnot_bad.1,le_antisymm hnot_bad.2 ((lpt.mp hsum_H').resolve_left hnot_bad.1 D')⟩
private lemma luc{S:k6J C K}(E:S.toProjModel.gfg)
  (H_big H':S.Div)(hH'_off:∀D':S.toProjModel.gfg,D'≠E→H' D'=H_big D')
  (hH'E_ge:(2:ℤ)≤H' E)(hHbigE:H_big E=0)
  (F:Finset S.toProjModel.k6E)(hF_off:∀P∈F, ¬ P.k7O E)
  (s2_0:K)(luJ:s2_0∈lov S H')
  (hgen2_pt:∀P:S.toProjModel.k6E, ¬ P.k7O E →
   ∃(δ:K) (hδ:δ∈lov S (H_big-(2:ℤ)•Finsupp.single E 1)),
    IsUnit (⟨δ/lqr S P (H_big-(2:ℤ)•Finsupp.single E 1),
     lrT S P _ hδ⟩:P.1)):
  ∃(δ:K),δ∈lov S (H'-(2:ℤ)•Finsupp.single E 1) ∧
   ∃hsum:s2_0+δ∈lov S H',
    ∀P∈F,
     IsUnit (⟨(s2_0+δ)/lqr S P H',
      lrT S P H' hsum⟩:P.1):=by
 let V₂:=lov S (H_big-(2:ℤ)•Finsupp.single E 1)
 have hV2_le:∀x∈V₂,x∈lov S (H'-(2:ℤ)•Finsupp.single E 1):=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(lpt.mp hx).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,hHbigE] at h1 ⊢;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero,hH'_off D' hEq] at h1 ⊢;exact h1
 have hV2_H':∀x∈V₂,x∈lov S H':=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(lpt.mp (hV2_le x hx)).resolve_left hx0 D'
    by_cases hEq:D'=E
    · subst hEq;simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h1;omega
    · simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,smul_zero,sub_zero] at h1;exact h1
 let W:S.toProjModel.k6E→ Submodule C V₂:=fun P=>
  { carrier:={ v:V₂ | (⟨v.1/lqr S P H',lrT S P H' (hV2_H' v.1 v.2)⟩:P.1)∈maximalIdeal P.1 }
    zero_mem':=by
     change (⟨(0:K)/lqr S P H',_⟩:P.1)∈maximalIdeal P.1
     rw[show(⟨(0:K)/lqr S P H',_⟩:P.1)=0 from Subtype.ext (zero_div _)]
     exact(maximalIdeal P.1).zero_mem
    add_mem':=fun {a b} ha hb=>by
     change (⟨(a+b).1/lqr S P H',lrT S P H' (hV2_H' (a+b).1 (a+b).2)⟩:P.1)∈maximalIdeal P.1
     have heq:(⟨(a+b).1/lqr S P H',lrT S P H' (hV2_H' (a+b).1 (a+b).2)⟩:P.1) =
       ⟨a.1/lqr S P H',lrT S P H' (hV2_H' a.1 a.2)⟩ +
       ⟨b.1/lqr S P H',lrT S P H' (hV2_H' b.1 b.2)⟩:=
      Subtype.ext (add_div a.1 b.1 _)
     rw[heq];exact(maximalIdeal P.1).add_mem ha hb
    smul_mem':=fun c {v} hv=>by
     change (⟨(c•v).1/lqr S P H',lrT S P H' (hV2_H' (c•v).1 (c•v).2)⟩:P.1)∈maximalIdeal P.1
     have heq:(⟨(c•v).1/lqr S P H',lrT S P H' (hV2_H' (c•v).1 (c•v).2)⟩:P.1) =
       algebraMap C P.1 c*⟨v.1/lqr S P H',lrT S P H' (hV2_H' v.1 v.2)⟩:=
      Subtype.ext (by change (c•v.1)/lqr S P H'=algebraMap C K c*(v.1/lqr S P H');rw[Algebra.smul_def,mul_div_assoc])
     rw[heq];exact(maximalIdeal P.1).mul_mem_left _ hv }
 have hW_proper:∀P∈F,W P≠ ⊤ := fun P hP htop=>by
  obtain⟨δ,hδ_mem,hδ_u⟩:=hgen2_pt P (hF_off P hP)
  have hmem:(⟨δ,hδ_mem⟩:V₂)∈W P:=htop.symm ▸ Submodule.mem_top
  obtain⟨hfac_mem,hfac_u⟩:=luk S P
   (lqs S P (H_big-(2:ℤ)•Finsupp.single E 1)) (lqs S P H') fun D' hPD'=>by
    have hD'E:D'≠E:=fun hEq=>hF_off P hP (hEq ▸ hPD')
    rw[lqz S P _ D' hPD',lqz S P H' D' hPD',
     Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero,
     hH'_off D' hD'E]
  have hprod_u:IsUnit (⟨δ/lqr S P H',lrT S P H' (hV2_H' δ hδ_mem)⟩:P.1):=by
   have heq:(⟨δ/lqr S P H',lrT S P H' (hV2_H' δ hδ_mem)⟩:P.1) =
     ⟨δ/lqr S P (H_big-(2:ℤ)•Finsupp.single E 1),
      lrT S P _ hδ_mem⟩ *
     ⟨lqr S P (H_big-(2:ℤ)•Finsupp.single E 1)/lqr S P H',hfac_mem⟩:=
    Subtype.ext (by
     change δ/lqr S P H' =
      (δ/lqr S P (H_big-(2:ℤ)•Finsupp.single E 1)) *
      (lqr S P (H_big-(2:ℤ)•Finsupp.single E 1)/lqr S P H')
     rw[div_mul_div_cancel₀ (lqs S P (H_big-(2:ℤ)•Finsupp.single E 1))])
   rw[heq];exact hδ_u.mul hfac_u
  exact(IsLocalRing.mem_maximalIdeal _).mp hmem hprod_u
 obtain⟨t,ht⟩:=ljF.ljR F W hW_proper
 have hsmul_V2:∀c:C,algebraMap C K c*t.1∈V₂:=fun c=>by
  rw[←Algebra.smul_def];exact V₂.smul_mem c t.2
 let bad:Set C:= ⋃ P∈F,{ c:C |
  (⟨(s2_0+algebraMap C K c*t.1)/lqr S P H',
   lrT S P H' ((lov S H').add_mem luJ (hV2_H' _ (hsmul_V2 c)))⟩:P.1) ∈
  maximalIdeal P.1 }
 have hbad_fin:bad.Finite:=F.finite_toSet.biUnion fun P hP=>by
  refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂=> ?_
  by_contra hne
  have hsub:=(maximalIdeal P.1).sub_mem hc₁ hc₂
  have heq:(⟨(s2_0+algebraMap C K c₁*t.1)/lqr S P H',
     lrT S P H' ((lov S H').add_mem luJ (hV2_H' _ (hsmul_V2 c₁)))⟩:P.1) -
    ⟨(s2_0+algebraMap C K c₂*t.1)/lqr S P H',
     lrT S P H' ((lov S H').add_mem luJ (hV2_H' _ (hsmul_V2 c₂)))⟩ =
    algebraMap C P.1 (c₁-c₂) *
     ⟨t.1/lqr S P H',lrT S P H' (hV2_H' t.1 t.2)⟩:=
   Subtype.ext (by
    change (s2_0+algebraMap C K c₁*t.1)/lqr S P H' -
     (s2_0+algebraMap C K c₂*t.1)/lqr S P H' =
     algebraMap C K (c₁-c₂)*(t.1/lqr S P H')
    rw[map_sub];ring)
  rw[heq] at hsub
  have hcu:IsUnit (algebraMap C P.1 (c₁-c₂)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap C P.1)
  obtain⟨u,hu⟩:=hcu
  have ht_m:(⟨t.1/lqr S P H',lrT S P H' (hV2_H' t.1 t.2)⟩:P.1)∈maximalIdeal P.1:=by
   have h1:=(maximalIdeal P.1).mul_mem_left (u⁻¹:P.1ˣ).1 hsub
   rw[←mul_assoc, ←hu,Units.inv_mul,one_mul] at h1
   exact h1
  exact ht P hP ht_m
 obtain⟨c,hc_not⟩:=(Set.infinite_univ.sdiff hbad_fin).nonempty
 refine⟨algebraMap C K c*t.1,hV2_le _ (hsmul_V2 c),
  (lov S H').add_mem luJ (hV2_H' _ (hsmul_V2 c)),fun P hP=> ?_⟩
 have hnot_m:(⟨(s2_0+algebraMap C K c*t.1)/lqr S P H',
   lrT S P H' ((lov S H').add_mem luJ (hV2_H' _ (hsmul_V2 c)))⟩:P.1) ∉
   maximalIdeal P.1:=fun hm=>hc_not.2 (Set.mem_biUnion hP hm)
 exact IsLocalRing.notMem_maximalIdeal.mp hnot_m
structure lt8(S:k6J C K) (E:S.toProjModel.gfg) where
 H':S.Div
 S':ProjModel C K
 data:lsh S E S' H'
 luX:Finset (Fin (S'.k7N+1))
 lcM:∀α∈luX,α≠0
 luv:∀α∈luX, ∃r:Fin (S.k7N+1),S.k6K r≤S'.k6K α
 lux:∀P:S.toProjModel.k6E, ¬ P.k7O E →
  ∃α∈luX,IsUnit (⟨S'.coords α/lqr S P H',
   lrT S P H' (data.lr4 α)⟩:P.1)
 luw:∀D':S.toProjModel.gfg,D'≠E →
  ∃α∈luX,S'.k6K α≤D'.1
private structure lt9(S:k6J C K)(E:S.toProjModel.gfg) where
 π:ljD S
 hBE:∀a:Fin 3,π.B a≤E.1
 lus:π.lka 0 E=0
 lut:0< inter S (π.lka 0) (π.lka 0)
 m₀:ℕ
 k:ℕ
 luu:2≤k
 H':S.Div
 hH'E:H' E=(k:ℤ)
 hH'_off:∀D':S.toProjModel.gfg,D'≠E→H' D'=(((m₀+1:ℕ):ℤ)•π.lka 0) D'
 P_u:S.toProjModel.k6E
 P_v:S.toProjModel.k6E
 lsU:P_u.k7O E
 lsW:P_v.k7O E
 lsV:P_u≠P_v
 s0:K
 s1:K
 s2:K
 luz:s0≠0
 luF:s1≠0
 luL:s2≠0
 lhI:s0∈lov S H'
 luD:s1∈lov S H'
 luJ:s2∈lov S H'
 luA:S.k7P E s0= -H' E
 luG:S.k7P E s1= -H' E+1
 luM:S.k7P E s2= -H' E+1
 luy:∀P:S.toProjModel.k6E,P.k7O E →
  IsUnit (⟨s0/lqr S P H',lrT S P H' lhI⟩:P.1)
 luE:∀P:S.toProjModel.k6E,P.k7O E →
  s1/(lqr S P H'*(kZy S P E).1)∈P.1
 luK:∀P:S.toProjModel.k6E,P.k7O E →
  s2/(lqr S P H'*(kZy S P E).1)∈P.1
 luB:∀P:S.toProjModel.k6E,(hPE:P.k7O E)→ P≠P_u →
  IsUnit (⟨s1/(lqr S P H'*(kZy S P E).1),luE P hPE⟩:P.1)
 luC:k4t.k4H P_u.1
  ⟨s1/(lqr S P_u H'*(kZy S P_u E).1),luE P_u lsU⟩ (kZy S P_u E)=1
 luI:k4t.k4H P_v.1
  ⟨s2/(lqr S P_v H'*(kZy S P_v E).1),luK P_v lsW⟩ (kZy S P_v E)=1
 luH:IsUnit (⟨s2/(lqr S P_u H'*(kZy S P_u E).1),luK P_u lsU⟩:P_u.1)
 lr3:∀P:S.toProjModel.k6E,
  IsUnit (⟨s0/lqr S P H',lrT S P H' lhI⟩:P.1) ∨
  IsUnit (⟨s1/lqr S P H',lrT S P H' luD⟩:P.1) ∨
  IsUnit (⟨s2/lqr S P H',lrT S P H' luJ⟩:P.1)
 N1:ℕ
 t1:Fin N1→lov S ((m₀:ℤ)•π.lka 0-((1:ℕ):ℤ)•Finsupp.single E 1)
 luN:∀P:S.toProjModel.k6E, ¬ P.k7O E →
  ∃j:Fin N1,(t1 j).1≠0 ∧
   IsUnit (⟨(t1 j).1/lqr S P ((m₀:ℤ)•π.lka 0-((1:ℕ):ℤ)•Finsupp.single E 1),
    lrT S P _ (t1 j).2⟩:P.1)
 luO:∀D':S.toProjModel.gfg,D'≠E →
  ∃j:Fin N1,(t1 j).1≠0 ∧
   S.k7P D' (t1 j).1= -((((m₀:ℤ)•π.lka 0-((1:ℕ):ℤ)•Finsupp.single E 1:S.Div)) D')
private lemma lud
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K]
  (S:k6J C K)(E:S.toProjModel.gfg)
  (lsL:lcC S E)
  (hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (hg0:ge2.k2z C (IsLocalRing.ResidueField E.1)=0):
  Nonempty (lt9 S E):=by
 obtain⟨π,hπ_av⟩:=ljS S {E}
 have hBE:∀a:Fin 3,π.B a≤E.1:=(hπ_av E (Finset.mem_singleton_self E)).1
 let H₀:S.Div:=π.lka 0
 have lus:H₀ E=0:=(π.lkd 0 E).mpr (hBE 0)
 have hH0E_pos:0< inter S H₀ (Finsupp.single E 1):=π.lkg E
 have lut:0< inter S H₀ H₀:=π.lkh
 obtain⟨M,hM⟩:=lo2 π
 obtain⟨m_sv,hm_sv⟩:=lq6 π 0
 obtain⟨k₁,hk₁⟩:=lq3 π (-Finsupp.single E 1)
 obtain⟨k₂,hk₂⟩:=lq3 π (-(2:ℤ)•Finsupp.single E 1)
 let m₀:ℕ:=max 1 (max m_sv (max k₁ (max k₂ (inter S M H₀).toNat)))
 have hm0_ge1:1≤ m₀:=le_max_left _ _
 have hm0_k1:k₁≤ m₀:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
 have hm0_k2:k₂≤ m₀+1:=by
  have:k₂≤ m₀:=le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  omega
 have hm0_sv:m_sv≤ m₀+1:=by
  have:m_sv≤ m₀:=le_trans (le_max_left _ _) (le_max_right _ _)
  omega
 let H_big:S.Div:=((m₀+1:ℕ):ℤ)•H₀
 have hHbigE0:H_big E=0:=by dsimp only[H_big];rw[Finsupp.smul_apply,lus,smul_zero]
 have hHbig_inter_E:inter S H_big (Finsupp.single E 1)=((m₀+1:ℕ):ℤ)*inter S H₀ (Finsupp.single E 1):=by
  dsimp only[H_big];rw[map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 let k:ℕ:=(inter S H_big (Finsupp.single E 1)).toNat
 have hk_eq:(k:ℤ)=inter S H_big (Finsupp.single E 1):=by
  dsimp only[k];rw[Int.toNat_of_nonneg];rw[hHbig_inter_E];nlinarith
 have luu:2≤k:=by
  have hm0_2:(2:ℤ)≤((m₀+1:ℕ):ℤ):=by omega
  have h1:(2:ℤ)≤(k:ℤ):=by rw[hk_eq,hHbig_inter_E];nlinarith
  exact_mod_cast h1
 let H':S.Div:=H_big+(k:ℤ)•Finsupp.single E 1
 have hH'E:H' E=(k:ℤ):=by
  dsimp only[H'];rw[Finsupp.add_apply,hHbigE0,zero_add,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
 have hH'_off:∀D':S.toProjModel.gfg,D'≠E→H' D'=H_big D':=fun D' hD'E=>by
  simp only[H',Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,add_zero]
 have hH1_base:Subsingleton (llo.H1 (loq π H_big)):=by
  have:=(hm_sv (m₀+1) hm0_sv).1;rwa[zero_add] at this
 have hH2_all:∀r:ℕ,r≤k→ Subsingleton (llo.H2 (loq π (H_big+(r:ℤ)•Finsupp.single E 1))):=fun r _=>by
  refine lrv π hM ?_
  rw[map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,
   map_zsmul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,inter_comm S (Finsupp.single E 1) (π.lka 0)]
  change inter S M H₀-(((m₀+1:ℕ):ℤ)*inter S H₀ H₀+(r:ℤ)*inter S H₀ (Finsupp.single E 1))<0
  have hm0_M:inter S M H₀≤(m₀:ℤ):=by
   have h1:(inter S M H₀).toNat≤ m₀:=le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
   exact le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr h1)
  have hr_nn:(0:ℤ)≤(r:ℤ)*inter S H₀ (Finsupp.single E 1):=mul_nonneg (Int.natCast_nonneg r) hH0E_pos.le
  have hm0_int:(m₀:ℤ)+1=((m₀+1:ℕ):ℤ):=by push_cast;rfl
  nlinarith
 have hsurj_all:=(lqW π E lsL hE2 hg0 H_big k hk_eq.symm hH1_base hH2_all).2
 obtain⟨e,_,he_len⟩:=lcD.lc4 S E lsL
 obtain⟨P_u,P_v,lsU,lsW,lsV⟩:=luq S E
 obtain⟨ϖ,hϖ0,hϖ1⟩:=gfq.lah S E
 have hϖ_zpow:∀n:ℤ,S.k7P E (ϖ^n)=n:=fun n=>by
  cases n with
  | ofNat m=>change S.k7P E (ϖ^(m:ℤ))=_;rw[zpow_natCast,lcr S E hϖ0 m,hϖ1,mul_one];rfl
  | negSucc m=>
   rw[zpow_negSucc,lcj S E (ϖ^(m+1)),lcr S E hϖ0 (m+1),hϖ1,mul_one]
   change -((m+1:ℕ):ℤ)= -(↑(m+1):ℤ);ring
 let g0:K:=ϖ^(-(k:ℤ))
 have hg0_ne:g0≠0:=zpow_ne_zero _ hϖ0
 have hnotE0:E∉(H'+S.k3D g0).support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.add_apply,hH'E,S.k3E hg0_ne,hϖ_zpow];omega
 let Δ0:=lrk S E e (H'+S.k3D g0)
 have hdegΔ0:ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ0=0:=by
  rw[lq1 S E e hnotE0,map_add,LinearMap.add_apply,laz S g0,add_zero]
  dsimp only[H'];rw[map_add,LinearMap.add_apply, ←hk_eq,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2];ring
 obtain⟨f0,hf0_ne,hf0_ord⟩:=lun hg0 Δ0 hdegΔ0
 obtain⟨x0,hx0E,hx0_res⟩:=luS π E lsL e he_len H'
  (hsurj_all k (by omega) le_rfl) hg0_ne hnotE0 f0
 let s0:K:=g0*x0.1
 have hx0_ne:x0.1≠0:=fun h0=>hf0_ne (by rw[←hx0_res,show(⟨x0.1,hx0E⟩:E.1)=0 from Subtype.ext h0,map_zero])
 have hx0_ordE:S.k7P E x0.1=0:=by
  have hnn:=(lpy S E hx0_ne).mpr hx0E
  by_contra hne0
  have hpos:0<S.k7P E x0.1:=by omega
  exact hf0_ne (hx0_res.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((k67 E.1 hx0_ne).mp hpos).2))
 have luz:s0≠0:=mul_ne_zero hg0_ne hx0_ne
 have lhI:s0∈lov S H':=by
  right;intro D'
  have h1:=(lpt.mp x0.2).resolve_left hx0_ne D'
  rw[Finsupp.add_apply,S.k3E hg0_ne] at h1
  rw[lco S D' hg0_ne hx0_ne];omega
 have luA:S.k7P E s0= -H' E:=by
  rw[lco S E hg0_ne hx0_ne,hϖ_zpow,hx0_ordE,hH'E,add_zero]
 have luy:∀P:S.toProjModel.k6E,P.k7O E →
   IsUnit (⟨s0/lqr S P H',lrT S P H' lhI⟩:P.1):=fun P hPE=>by
  obtain⟨hm,hlen⟩:=luT E e he_len hg0_ne hnotE0
   (hx0_res.symm ▸ hf0_ne) ⟨P,hPE⟩ (lqs S P H') (fun D' hPD'=>lqz S P H' D' hPD')
  rw[hx0_res,hf0_ord (e ⟨P,hPE⟩)] at hlen
  dsimp only[Δ0] at hlen
  rw[neg_add_cancel] at hlen
  have hlen0:k4t.k4H P.1 ⟨s0/lqr S P H',hm⟩ (kZy S P E)=0:=by
   exact_mod_cast hlen
  have ha0:(⟨s0/lqr S P H',hm⟩:P.1)≠0:=fun h0=>
   div_ne_zero luz (lqs S P H') (congr_arg Subtype.val h0)
  have ha_ordE:S.k7P E (s0/lqr S P H')=0:=by
   rw[lci S E luz (lqs S P H'),luA,lqz S P H' E hPE];omega
  exact luR S E hPE ha0 ha_ordE hlen0
 let H1:S.Div:=H'-Finsupp.single E 1
 have hH1_eq:H1=H_big+((k-1:ℕ):ℤ)•Finsupp.single E 1:=by
  dsimp only[H1,H']
  have h1:(k:ℤ)=((k-1:ℕ):ℤ)+1:=by omega
  rw[h1,add_smul,one_smul];abel
 let g1:K:=ϖ^(-((k-1:ℕ):ℤ))
 have hg1_ne:g1≠0:=zpow_ne_zero _ hϖ0
 have hnotE1:E∉(H1+S.k3D g1).support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.add_apply,hH1_eq,Finsupp.add_apply,hHbigE0,zero_add,
   Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one,S.k3E hg1_ne,hϖ_zpow];omega
 let Δ1:=lrk S E e (H1+S.k3D g1)
 have hdegΔ1:ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ1=1:=by
  rw[lq1 S E e hnotE1,map_add,LinearMap.add_apply,laz S g1,add_zero,hH1_eq,
   map_add,LinearMap.add_apply, ←hk_eq,map_zsmul,LinearMap.smul_apply,smul_eq_mul,hE2]
  have:(k:ℤ)=((k-1:ℕ):ℤ)+1:=by omega
  omega
 have hsurj1:Function.Surjective (llo.lk7 (lqc (lqm π H1 E))):=by
  rw[hH1_eq];exact hsurj_all (k-1) (by omega) (by omega)
 have hbuild_si:∀(Q:S.toProjModel.k6E) (hQE:Q.k7O E),
   ∃s:K,s≠0∧s∈lov S H1∧S.k7P E s= -H' E+1 ∧
    (∀P:S.toProjModel.k6E,(hPE:P.k7O E) →
     ∃hmem:s/(lqr S P H'*(kZy S P E).1)∈P.1,
      (P≠Q→IsUnit (⟨s/(lqr S P H'*(kZy S P E).1),hmem⟩:P.1)) ∧
      (P=Q→k4t.k4H P.1
       ⟨s/(lqr S P H'*(kZy S P E).1),hmem⟩ (kZy S P E)=1)):=by
  intro Q hQE
  let vQ:=e ⟨Q,hQE⟩
  let ΔQ:=Δ1-Finsupp.single vQ 1
  have hdegQ:ge2.Divisor.deg C (IsLocalRing.ResidueField E.1) ΔQ=0:=by
   dsimp only[ΔQ]
   rw[ge2.Divisor.k1Z,hdegΔ1,ge2.Divisor.k1Y,
    ge2.Place.k1T C _,Nat.cast_one,mul_one,sub_self]
  obtain⟨fQ,hfQ_ne,hfQ_ord⟩:=lun hg0 ΔQ hdegQ
  have hfQ_in_Δ1:fQ.1∈ge2.k3Y C (IsLocalRing.ResidueField E.1) Δ1:=fun v=>by
   by_cases hf0':fQ.1=0
   · rw[hf0',map_zero];exact zero_le
   · rw[ge2.Place.k4j C _ v hf0',hfQ_ord v]
     dsimp only[ΔQ];rw[Finsupp.sub_apply]
     by_cases hv:v=vQ
     · rw[hv,Finsupp.single_eq_same];omega
     · rw[Finsupp.single_eq_of_ne hv,sub_zero]
  obtain⟨xQ,hxQE,hxQ_res⟩:=luS π E lsL e he_len H1 hsurj1 hg1_ne hnotE1 ⟨fQ.1,hfQ_in_Δ1⟩
  have hxQ_ne:xQ.1≠0:=fun h0=>hfQ_ne (by rw[←hxQ_res,show(⟨xQ.1,hxQE⟩:E.1)=0 from Subtype.ext h0,map_zero])
  have hxQ_ordE:S.k7P E xQ.1=0:=by
   have hnn:=(lpy S E hxQ_ne).mpr hxQE
   by_contra hne0
   have hpos:0<S.k7P E xQ.1:=by omega
   exact hfQ_ne (hxQ_res.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ((k67 E.1 hxQ_ne).mp hpos).2))
  let sQ:K:=g1*xQ.1
  have hsQ_ne:sQ≠0:=mul_ne_zero hg1_ne hxQ_ne
  have hsQ_mem:sQ∈lov S H1:=by
   right;intro D'
   have h1:=(lpt.mp xQ.2).resolve_left hxQ_ne D'
   rw[Finsupp.add_apply,S.k3E hg1_ne] at h1
   rw[lco S D' hg1_ne hxQ_ne];omega
  have hsQ_ordE:S.k7P E sQ= -H' E+1:=by
   rw[lco S E hg1_ne hxQ_ne,hϖ_zpow,hxQ_ordE,hH'E];omega
  refine⟨sQ,hsQ_ne,hsQ_mem,hsQ_ordE,fun P hPE=> ?_⟩
  obtain⟨hm,hlen⟩:=luT E e he_len hg1_ne hnotE1
   (hxQ_res.symm ▸ hfQ_ne) ⟨P,hPE⟩ (mul_ne_zero (lqs S P H') (k8A S P E))
   (fun D' hPD'=>by
    rw[lco S D' (lqs S P H') (k8A S P E),
     lqz S P H' D' hPD']
    dsimp only[H1];rw[Finsupp.sub_apply]
    by_cases hEq:D'=E
    · subst hEq;rw[k8G S P D' hPE,Finsupp.single_eq_same];omega
    · rw[k8F S P hPD' (Ne.symm hEq),Finsupp.single_eq_of_ne hEq,sub_zero,add_zero])
  rw[hxQ_res,hfQ_ord (e ⟨P,hPE⟩)] at hlen
  refine⟨hm,fun hnePQ=> ?_,fun hEqPQ=> ?_⟩
  · have hv_ne:e ⟨P,hPE⟩≠vQ:=fun hEq=>hnePQ (congr_arg Subtype.val (e.injective hEq))
    dsimp only[ΔQ,Δ1] at hlen;rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hv_ne,sub_zero,neg_add_cancel] at hlen
    have hlen0:k4t.k4H P.1 ⟨sQ/(lqr S P H'*(kZy S P E).1),hm⟩ (kZy S P E)=0:=by
     exact_mod_cast hlen
    have ha0:(⟨sQ/(lqr S P H'*(kZy S P E).1),hm⟩:P.1)≠0:=fun h0=>
     div_ne_zero hsQ_ne (mul_ne_zero (lqs S P H') (k8A S P E)) (congr_arg Subtype.val h0)
    have ha_ordE:S.k7P E (sQ/(lqr S P H'*(kZy S P E).1))=0:=by
     rw[lci S E hsQ_ne (mul_ne_zero (lqs S P H') (k8A S P E)),
      lco S E (lqs S P H') (k8A S P E),
      lqz S P H' E hPE,k8G S P E hPE,hsQ_ordE];omega
    exact luR S E hPE ha0 ha_ordE hlen0
  · subst hEqPQ
    dsimp only[ΔQ,Δ1,vQ] at hlen;rw[Finsupp.sub_apply,Finsupp.single_eq_same] at hlen
    have hlen1:(k4t.k4H P.1 ⟨sQ/(lqr S P H'*(kZy S P E).1),hm⟩ (kZy S P E):ℤ)=1:=by
     linarith
    exact_mod_cast hlen1
 obtain⟨s1_0,hs1_0_ne,hs1_0_mem,hs1_0_ordE,hs1_0_E⟩:=hbuild_si P_u lsU
 obtain⟨s2_0,hs2_0_ne,hs2_0_mem,hs2_0_ordE,hs2_0_E⟩:=hbuild_si P_v lsW
 obtain⟨N1_raw,t1_raw,ht1_gen⟩:=hk₁ m₀ hm0_k1
 obtain⟨N2_raw,t2_raw,ht2_gen⟩:=hk₂ (m₀+1) hm0_k2
 have hD1_eq: -Finsupp.single E (1:ℤ)+(m₀:ℤ)•π.lka 0 =
   (m₀:ℤ)•π.lka 0-((1:ℕ):ℤ)•Finsupp.single E 1:=by
  simp[sub_eq_add_neg,add_comm]
 have hD2_eq: -(2:ℤ)•Finsupp.single E (1:ℤ)+((m₀+1:ℕ):ℤ)•π.lka 0 =
   ((m₀+1:ℕ):ℤ)•π.lka 0-((2:ℕ):ℤ)•Finsupp.single E 1:=by
  change -(2:ℤ)•Finsupp.single E 1+((m₀+1:ℕ):ℤ)•π.lka 0 =
   ((m₀+1:ℕ):ℤ)•π.lka 0-(2:ℤ)•Finsupp.single E 1
  abel
 let t1:Fin N1_raw→lov S ((m₀:ℤ)•π.lka 0-((1:ℕ):ℤ)•Finsupp.single E 1):=
  fun j=>⟨(t1_raw j).1,hD1_eq ▸ (t1_raw j).2⟩
 let t2:Fin N2_raw→lov S (((m₀+1:ℕ):ℤ)•π.lka 0-((2:ℕ):ℤ)•Finsupp.single E 1):=
  fun j=>⟨(t2_raw j).1,hD2_eq ▸ (t2_raw j).2⟩
 have ht1_bpf_ord:=lur π E hBE m₀ 1 t1
  (fun a x hx=>ht1_gen a x (hD1_eq.symm ▸ hx))
 have ht2_bpf_ord:=lur π E hBE (m₀+1) 2 t2
  (fun a x hx=>ht2_gen a x (hD2_eq.symm ▸ hx))
 have hH1_le_H':∀x∈lov S H1,x∈lov S H':=fun x hx=>by
  by_cases hx0:x=0
  · exact Or.inl hx0
  · right;intro D'
    have h1:=(lpt.mp hx).resolve_left hx0 D'
    dsimp only[H1] at h1
    by_cases hEq:D'=E
    · subst hEq;rw[Finsupp.sub_apply,Finsupp.single_eq_same] at h1;omega
    · rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hEq,sub_zero] at h1;exact h1
 obtain⟨δ1,hδ1_mem,hδ1_avoid⟩:=lua E H_big H' hH'_off (by rw[hH'E];exact_mod_cast luu)
  hHbigE0 s0 s1_0 luz luA (hH1_le_H' s1_0 hs1_0_mem)
  (fun D' hD'E=>by
   obtain⟨j,hj0,hj_ord⟩:=ht2_bpf_ord.2 D' hD'E
   refine⟨(t2 j).1,(t2 j).2,hj0, ?_⟩
   simp only[hj_ord,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,smul_zero,sub_zero]
   dsimp only[H_big,H₀];rw[Finsupp.smul_apply])
 obtain⟨hs1_memH1,luF,luG,hs1_pres⟩:=add_divSpace_sub_twoE_preserves_E' S E H' hs1_0_ne hs1_0_mem hs1_0_ordE hδ1_mem
 let s1:K:=s1_0+δ1
 have luD:s1∈lov S H':=hH1_le_H' s1 hs1_memH1
 let Z0:Finset S.toProjModel.gfg:=(H'+S.k3D s0).support
 let Z1:Finset S.toProjModel.gfg:=(H'+S.k3D s1).support
 have hZ01_disj:∀D0∈Z0, ∀D1∈Z1,D0≠D1:=fun D0 hD0 D1 hD1 hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hD1
  rw[Finsupp.add_apply,S.k3E luF,(hδ1_avoid D0 hD0).2] at hne;omega
 let F_01:Finset S.toProjModel.k6E:=
  (Z0.biUnion fun D0=>Z1.biUnion fun D1=>
   if h:D0=D1 then ∅ else (lap S h).toFinset).filter fun P=> ¬ P.k7O E
 have hF01_off:∀P∈F_01, ¬ P.k7O E:=fun _ hP=>(Finset.mem_filter.mp hP).2
 have hcommon_mem_F01:∀P:S.toProjModel.k6E,
   ¬ IsUnit (⟨s0/lqr S P H',lrT S P H' lhI⟩:P.1) →
   ¬ IsUnit (⟨s1/lqr S P H',lrT S P H' luD⟩:P.1) →
   P∈F_01:=fun P hnu0 hnu1=>by
  have hnotE:¬ P.k7O E:=fun hPE=>hnu0 (luy P hPE)
  have hex_div:∀(s:K) (hs0':s≠0) (hs_m:s∈lov S H'),
    ¬ IsUnit (⟨s/lqr S P H',lrT S P H' hs_m⟩:P.1) →
    ∃D∈(H'+S.k3D s).support,P.k7O D:=fun s hs0' hs_m hnu=>by
   by_contra hall;push Not at hall
   have hord_eq:∀D:S.toProjModel.gfg,P.k7O D→ S.k7P D s=S.k7P D (lqr S P H'):=fun D hPD=>by
    rw[lqz S P H' D hPD]
    by_contra hne
    exact hall D (Finsupp.mem_support_iff.mpr (by rw[Finsupp.add_apply,S.k3E hs0'];omega)) hPD
   obtain⟨_,hu⟩:=luk S P hs0' (lqs S P H') hord_eq
   exact hnu hu
  obtain⟨D0,hD0,hPD0⟩:=hex_div s0 luz lhI hnu0
  obtain⟨D1,hD1,hPD1⟩:=hex_div s1 luF luD hnu1
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨D0,hD0,Finset.mem_biUnion.mpr ⟨D1,hD1, ?_⟩⟩,hnotE⟩
  rw[dite_eq_right (hZ01_disj D0 hD0 D1 hD1)]
  exact(lap S (hZ01_disj D0 hD0 D1 hD1)).mem_toFinset.mpr ⟨hPD0,hPD1⟩
 obtain⟨δ2,hδ2_mem,luJ,hδ2_avoid⟩:=luc E H_big H' hH'_off (by rw[hH'E];exact_mod_cast luu)
  hHbigE0 F_01 hF01_off s2_0 (hH1_le_H' s2_0 hs2_0_mem)
  (fun P hnotE=>by
   obtain⟨j,_,hju⟩:=ht2_bpf_ord.1 P hnotE
   exact⟨(t2 j).1,(t2 j).2,hju⟩)
 obtain⟨_,luL,luM,hs2_pres⟩:=add_divSpace_sub_twoE_preserves_E' S E H' hs2_0_ne hs2_0_mem hs2_0_ordE hδ2_mem
 let s2:K:=s2_0+δ2
 have luE:∀P:S.toProjModel.k6E,P.k7O E →
   s1/(lqr S P H'*(kZy S P E).1)∈P.1:=fun P hPE=>(hs1_pres P hPE (hs1_0_E P hPE).1).1
 have luK:∀P:S.toProjModel.k6E,P.k7O E →
   s2/(lqr S P H'*(kZy S P E).1)∈P.1:=fun P hPE=>(hs2_pres P hPE (hs2_0_E P hPE).1).1
 exact⟨⟨π,hBE,lus,lut,m₀,k,luu,H',hH'E,hH'_off,P_u,P_v,lsU,lsW,lsV,
  s0,s1,s2,luz,luF,luL,lhI,luD,luJ,luA,luG,luM,
  luy,luE,luK,
  fun P hPE hne=>(hs1_pres P hPE (hs1_0_E P hPE).1).2.1 ((hs1_0_E P hPE).2.1 hne),
  (hs1_pres P_u lsU (hs1_0_E P_u lsU).1).2.2.trans ((hs1_0_E P_u lsU).2.2 rfl),
  (hs2_pres P_v lsW (hs2_0_E P_v lsW).1).2.2.trans ((hs2_0_E P_v lsW).2.2 rfl),
  (hs2_pres P_u lsU (hs2_0_E P_u lsU).1).2.1 ((hs2_0_E P_u lsU).2.1 lsV),
  fun P=>by
   by_cases h0:IsUnit (⟨s0/lqr S P H',lrT S P H' lhI⟩:P.1)
   · exact Or.inl h0
   · by_cases h1:IsUnit (⟨s1/lqr S P H',lrT S P H' luD⟩:P.1)
     · exact Or.inr (Or.inl h1)
     · exact Or.inr (Or.inr (hδ2_avoid P (hcommon_mem_F01 P h0 h1))),
  N1_raw,t1,ht1_bpf_ord.1,ht1_bpf_ord.2⟩⟩
theorem lum
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K]
  (S:k6J C K)(E:S.toProjModel.gfg)
  (lsL:lcC S E)
  (hE2:inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra C[X] (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField E.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField E.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField E.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField E.1)]
  (hg0:ge2.k2z C (IsLocalRing.ResidueField E.1)=0):
  Nonempty (lt8 S E):=by
 obtain⟨cs⟩:=lud S E lsL hE2 hg0
 let π:=cs.π
 let H₀:=π.lka 0
 let H':=cs.H'
 let nzFin:Finset (Fin cs.N1):=Finset.univ.filter fun j=>(cs.t1 j).1≠0
 have hnz_nonempty:nzFin.Nonempty:=by
  have hH0_nonempty:H₀.support.Nonempty:=by
   by_contra hempty;rw[Finset.not_nonempty_iff_eq_empty] at hempty
   have h0:H₀=0:=Finsupp.support_eq_empty.mp hempty
   have hpos:=cs.lut
   change 0< inter S H₀ H₀ at hpos
   rw[h0,map_zero] at hpos;exact lt_irrefl 0 hpos
  obtain⟨D₀,hD₀⟩:=hH0_nonempty
  have hD₀_neE:D₀≠E:=fun hEq=>(Finsupp.mem_support_iff.mp hD₀) (hEq ▸ cs.lus)
  obtain⟨j,hj0,_⟩:=cs.luO D₀ hD₀_neE
  exact⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj0⟩⟩
 let nzList:List (Fin cs.N1):=nzFin.toList
 let N_nz:ℕ:=nzList.length
 have hN_pos:0<N_nz:=by
  dsimp only[N_nz,nzList];rw[Finset.length_toList];exact hnz_nonempty.card_pos
 let tIdx:Fin N_nz→Fin cs.N1:=fun j=>nzList.get j
 have htIdx_ne0:∀j:Fin N_nz,(cs.t1 (tIdx j)).1≠0:=fun j=>
  (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem nzList j))).2
 have htIdx_surj:∀j0:Fin cs.N1,(cs.t1 j0).1≠0→ ∃j:Fin N_nz,tIdx j=j0:=fun j0 hj0=>by
  have hmem:j0∈nzList:=Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j0,hj0⟩)
  obtain⟨j,rfl⟩:=List.mem_iff_get.mp hmem
  exact⟨j,rfl⟩
 let numC:ℕ:=2+(S.k7N+1)*N_nz
 let idxProd:Fin (S.k7N+1)→Fin N_nz→Fin (numC+1):=fun i j=>
  ⟨3+i.1*N_nz+j.1,by
   dsimp only[numC]
   have hi:=i.2;have hj:=j.2
   have h1:(i.1+1)*N_nz≤(S.k7N+1)*N_nz:=Nat.mul_le_mul_right N_nz hi
   nlinarith⟩
 have h1_val:(1:Fin (numC+1)).1=1:=Nat.mod_eq_of_lt (by dsimp only[numC];omega)
 have h2_val:(2:Fin (numC+1)).1=2:=Nat.mod_eq_of_lt (by dsimp only[numC];omega)
 let coords':Fin (numC+1)→K:=fun α=>
  if h0:α.1=0 then cs.s0
  else if h1:α.1=1 then cs.s1
  else if h2:α.1=2 then cs.s2
  else
   have hq:(α.1-3)/N_nz<S.k7N+1:=by
    refine Nat.div_lt_of_lt_mul ?_
    have hα:α.1<2+N_nz*(S.k7N+1)+1:=by
     have:=α.2;dsimp only[numC] at this;nlinarith
    omega
   have hr:(α.1-3)%N_nz<N_nz:=Nat.mod_lt _ hN_pos
   (S.coords ⟨(α.1-3)/N_nz,hq⟩/π.y 0)*(cs.t1 (tIdx ⟨(α.1-3)%N_nz,hr⟩)).1
 have hcoords'_0:coords' 0=cs.s0:=rfl
 have hcoords'_1:coords' 1=cs.s1:=by
  dsimp only[coords']
  rw[dite_eq_right (by rw[h1_val];omega),dite_eq_left h1_val]
 have hcoords'_2:coords' 2=cs.s2:=by
  dsimp only[coords']
  rw[dite_eq_right (by rw[h2_val];omega),dite_eq_right (by rw[h2_val];omega),dite_eq_left h2_val]
 have hcoords'_prod:∀(i:Fin (S.k7N+1)) (j:Fin N_nz),
   coords' (idxProd i j)=(S.coords i/π.y 0)*(cs.t1 (tIdx j)).1:=fun i j=>by
  dsimp only[coords',idxProd]
  have hge3:3+i.1*N_nz+j.1≠0∧3+i.1*N_nz+j.1≠1∧3+i.1*N_nz+j.1≠2:=by omega
  rw[dite_eq_right hge3.1,dite_eq_right hge3.2.1,dite_eq_right hge3.2.2]
  have hsub:3+i.1*N_nz+j.1-3=j.1+N_nz*i.1:=by ring_nf;omega
  have hdiv:(3+i.1*N_nz+j.1-3)/N_nz=i.1:=by
   rw[hsub,Nat.add_mul_div_left _ _ hN_pos,Nat.div_eq_of_lt j.2,zero_add]
  have hmod:(3+i.1*N_nz+j.1-3)%N_nz=j.1:=by
   rw[hsub,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.2]
  congr 2<;>[exact congr_arg (fun a=>S.coords a) (Fin.ext hdiv);exact congr_arg (fun a=>cs.t1 (tIdx a)) (Fin.ext hmod)]
 have hcoords'_ne0:∀α:Fin (numC+1),coords' α≠0:=fun α=>by
  dsimp only[coords']
  split_ifs with h0 h1 h2
  · exact cs.luz
  · exact cs.luF
  · exact cs.luL
  · exact mul_ne_zero (div_ne_zero (S.k6P _) (π.lkI 0)) (htIdx_ne0 _)
 have hfrac0:IsFractionRing (Algebra.adjoin C (Set.range fun α:Fin (numC+1)=>coords' α/coords' 0)) K:=by
  let A':=Algebra.adjoin C (Set.range fun α:Fin (numC+1)=>coords' α/coords' 0)
  have hA0_in:∀x∈S.k6K 0, ∃(a s:A'),s≠0∧x*s.1=a.1:=fun x hx=>by
   refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
   · rintro _ ⟨i,rfl⟩
     let j0:Fin N_nz:=⟨0,hN_pos⟩
     refine⟨⟨coords' (idxProd i j0)/coords' 0,Algebra.subset_adjoin ⟨idxProd i j0,rfl⟩⟩,
      ⟨coords' (idxProd 0 j0)/coords' 0,Algebra.subset_adjoin ⟨idxProd 0 j0,rfl⟩⟩,
      fun h0=>div_ne_zero (hcoords'_ne0 _) (hcoords'_ne0 _) (congr_arg Subtype.val h0), ?_⟩
     change (S.coords i/S.coords 0)*(coords' (idxProd 0 j0)/coords' 0)=coords' (idxProd i j0)/coords' 0
     rw[hcoords'_prod i j0,hcoords'_prod 0 j0]
     field_simp [S.k6P 0,π.lkI 0,cs.luz]
   · intro c;exact⟨algebraMap C A' c,1,one_ne_zero,by simp⟩
   · rintro x y _ _ ⟨ax,sx,hsx,hxeq⟩ ⟨ay,sy,hsy,hyeq⟩
     refine⟨ax*sy+ay*sx,sx*sy,mul_ne_zero hsx hsy, ?_⟩
     change (x+y)*(sx.1*sy.1)=ax.1*sy.1+ay.1*sx.1
     calc (x+y)*(sx.1*sy.1)=(x*sx.1)*sy.1+(y*sy.1)*sx.1:=by ring
      _=ax.1*sy.1+ay.1*sx.1:=by rw[hxeq,hyeq]
   · rintro x y _ _ ⟨ax,sx,hsx,hxeq⟩ ⟨ay,sy,hsy,hyeq⟩
     refine⟨ax*ay,sx*sy,mul_ne_zero hsx hsy, ?_⟩
     change (x*y)*(sx.1*sy.1)=ax.1*ay.1
     calc (x*y)*(sx.1*sy.1)=(x*sx.1)*(y*sy.1):=by ring
      _=ax.1*ay.1:=by rw[hxeq,hyeq]
  refine⟨⟨fun s=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),fun z=> ?_,fun h=>⟨1,by simp[Subtype.ext h]⟩⟩⟩
  have:IsFractionRing (S.k6K 0) K:=S.k7u
  obtain⟨⟨x,y⟩,hxy⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K 0)) z
  obtain⟨ax,sx,hsx,hxeq⟩:=hA0_in x.1 x.2
  obtain⟨ay,sy,hsy,hyeq⟩:=hA0_in y.1.1 y.1.2
  have hay0:ay≠0:=fun h0=>by
   have h1:y.1.1*sy.1=0:=hyeq.trans (congr_arg Subtype.val h0)
   have hy0:y.1.1≠0:=fun h=>nonZeroDivisors.ne_zero y.2 (Subtype.ext h)
   have hsy0:sy.1≠0:=fun h=>hsy (Subtype.ext h)
   exact mul_ne_zero hy0 hsy0 h1
  refine⟨(ax*sy,⟨sx*ay,mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hsx hay0)⟩), ?_⟩
  change z*(sx.1*ay.1)=ax.1*sy.1
  have hxy':z*y.1.1=x.1:=hxy
  have hsy0:sy.1≠0:=fun h=>hsy (Subtype.ext h)
  apply mul_right_cancel₀ hsy0
  calc z*(sx.1*ay.1)*sy.1=z*(y.1.1*sy.1)*sx.1*sy.1:=by rw[hyeq];ring
   _=(z*y.1.1)*sx.1*sy.1*sy.1:=by ring
   _=x.1*sx.1*sy.1*sy.1:=by rw[hxy']
   _=ax.1*sy.1*sy.1:=by rw[hxeq]
 let S':ProjModel C K:=⟨numC,coords',hcoords'_ne0,hfrac0⟩
 have hprod_ordE:∀(i:Fin (S.k7N+1)) (j:Fin N_nz),
   1≤S.k7P E (coords' (idxProd i j)):=fun i j=>by
  rw[hcoords'_prod i j,lco S E (div_ne_zero (S.k6P i) (π.lkI 0)) (htIdx_ne0 j)]
  have h1:=(lpt.mp (lug π i)).resolve_left
   (div_ne_zero (S.k6P i) (π.lkI 0)) E
  rw[cs.lus,neg_zero] at h1
  have h2:=(lpt.mp (cs.t1 (tIdx j)).2).resolve_left (htIdx_ne0 j) E
  rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,cs.lus,smul_zero,
   Finsupp.single_eq_same,smul_eq_mul,mul_one] at h2
  omega
 have hprod_memH':∀(i:Fin (S.k7N+1)) (j:Fin N_nz),coords' (idxProd i j)∈lov S H':=fun i j=>by
  right;intro D'
  rw[hcoords'_prod i j,lco S D' (div_ne_zero (S.k6P i) (π.lkI 0)) (htIdx_ne0 j)]
  have h1:=(lpt.mp (lug π i)).resolve_left
   (div_ne_zero (S.k6P i) (π.lkI 0)) D'
  have h2:=(lpt.mp (cs.t1 (tIdx j)).2).resolve_left (htIdx_ne0 j) D'
  by_cases hEq:D'=E
  · subst hEq
    rw[cs.lus,neg_zero] at h1
    rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,cs.lus,smul_zero,
     Finsupp.single_eq_same,smul_eq_mul,mul_one] at h2
    rw[cs.hH'E];omega
  · rw[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hEq,
     smul_zero,sub_zero,smul_eq_mul] at h2
    rw[cs.hH'_off D' hEq,Finsupp.smul_apply,smul_eq_mul];push_cast;linarith
 have hcoords'_memH':∀α:Fin (S'.k7N+1),S'.coords α∈lov S H':=fun α=>by
  by_cases h0:α.1=0
  · rw[show α=0 from Fin.ext h0];exact cs.lhI
  · by_cases h1:α.1=1
    · rw[show α=1 from Fin.ext (h1.trans h1_val.symm)];change coords' 1∈_;rw[hcoords'_1];exact cs.luD
    · by_cases h2:α.1=2
      · rw[show α=2 from Fin.ext (h2.trans h2_val.symm)];change coords' 2∈_;rw[hcoords'_2];exact cs.luJ
      · let q:Fin (S.k7N+1):=⟨(α.1-3)/N_nz,Nat.div_lt_of_lt_mul (by
         have hα:α.1<2+N_nz*(S.k7N+1)+1:=by
          have:=α.2;dsimp only[S',numC] at this;nlinarith
         omega)⟩
        let r:Fin N_nz:=⟨(α.1-3)%N_nz,Nat.mod_lt _ hN_pos⟩
        have hα:α=idxProd q r:=Fin.ext (by
         dsimp only[idxProd,q,r]
         have:=Nat.div_add_mod (α.1-3) N_nz
         rw[mul_comm] at this;omega)
        rw[hα];exact hprod_memH' q r
 let luX:Finset (Fin (S'.k7N+1)):=
  Finset.univ.biUnion fun i:Fin (S.k7N+1)=>Finset.univ.image fun j:Fin N_nz=>idxProd i j
 have lcM:∀α∈luX,α≠0:=fun α hα=>by
  obtain⟨i,_,hα'⟩:=Finset.mem_biUnion.mp hα
  obtain⟨j,_,rfl⟩:=Finset.mem_image.mp hα'
  intro h0
  have h0v:(idxProd i j).1=(0:Fin (S'.k7N+1)).1:=congr_arg Fin.val h0
  change 3+i.1*N_nz+j.1=0 at h0v;omega
 have luv:∀α∈luX, ∃r:Fin (S.k7N+1),S.k6K r≤S'.k6K α:=fun α hα=>by
  obtain⟨r,_,hα'⟩:=Finset.mem_biUnion.mp hα
  obtain⟨j,_,rfl⟩:=Finset.mem_image.mp hα'
  refine⟨r,Algebra.adjoin_le ?_⟩
  rintro _ ⟨i,rfl⟩
  change S.coords i/S.coords r∈S'.k6K (idxProd r j)
  have heq:S.coords i/S.coords r=S'.coords (idxProd i j)/S'.coords (idxProd r j):=by
   change _=coords' (idxProd i j)/coords' (idxProd r j)
   rw[hcoords'_prod i j,hcoords'_prod r j]
   field_simp [S.k6P r,π.lkI 0,htIdx_ne0 j]
  rw[heq];exact S'.k7X (idxProd i j) (idxProd r j)
 have lux:∀P:S.toProjModel.k6E, ¬ P.k7O E →
   ∃α∈luX,IsUnit (⟨S'.coords α/lqr S P H',
    lrT S P H' (hcoords'_memH' α)⟩:P.1):=fun P hnotE=>by
  obtain⟨r,m,hm,hP_O⟩:=P.2
  have hArP:S.k6K r≤P.1:=hP_O.symm ▸ k7z (S.k6K r) m
  obtain⟨j0,hj0_ne,hj0_u⟩:=cs.luN P hnotE
  obtain⟨j,rfl⟩:=htIdx_surj j0 hj0_ne
  refine⟨idxProd r j,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ r,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩, ?_⟩
  obtain⟨hu1_m,hu1⟩:=luk S P (div_ne_zero (S.k6P r) (π.lkI 0))
   (lqs S P H₀) fun D' hPD'=>by
    rw[lqz S P H₀ D' hPD',luh π r D' (le_trans hArP hPD')]
  obtain⟨hfac_m,hfac_u⟩:=luk S P
   (mul_ne_zero (lqs S P H₀) (lqs S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1)))
   (lqs S P H') fun D' hPD'=>by
    have hD'E:D'≠E:=fun hEq=>hnotE (hEq ▸ hPD')
    rw[lco S D' (lqs S P H₀) (lqs S P _),
     lqz S P H₀ D' hPD',lqz S P _ D' hPD',lqz S P H' D' hPD']
    simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,
     H',cs.hH'_off D' hD'E,smul_eq_mul,mul_zero,sub_zero]
    change -(cs.π.lka 0 D') + -((cs.m₀:ℤ)*cs.π.lka 0 D') =
     -(((cs.m₀+1:ℕ):ℤ)*cs.π.lka 0 D')
    push_cast;ring
  have heq:(⟨S'.coords (idxProd r j)/lqr S P H',
     lrT S P H' (hcoords'_memH' (idxProd r j))⟩:P.1) =
    ⟨(S.coords r/π.y 0)/lqr S P H₀,hu1_m⟩ *
    ⟨(cs.t1 (tIdx j)).1/lqr S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1),
     lrT S P _ (cs.t1 (tIdx j)).2⟩ *
    ⟨(lqr S P H₀*lqr S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))/lqr S P H',hfac_m⟩:=by
   apply Subtype.ext
   change coords' (idxProd r j)/lqr S P H' =
    ((S.coords r/π.y 0)/lqr S P H₀) *
    ((cs.t1 (tIdx j)).1/lqr S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1)) *
    ((lqr S P H₀*lqr S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))/lqr S P H')
   rw[hcoords'_prod r j]
   field_simp [lqs S P H₀,
    lqs S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1),
    lqs S P H']
   rw[mul_div_mul_right _ _ (lqs S P ((cs.m₀:ℤ)•H₀-((1:ℕ):ℤ)•Finsupp.single E 1))]
  rw[heq];exact(hu1.mul hj0_u).mul hfac_u
 have luw:∀D':S.toProjModel.gfg,D'≠E →
   ∃α∈luX,S'.k6K α≤D'.1:=fun D' hD'E=>by
  obtain⟨r,p,hp,_,_,hD_O⟩:=D'.2
  have hArD:S.k6K r≤D'.1:=hD_O.symm ▸ k7z (S.k6K r) p
  obtain⟨j0,hj0_ne,hj0_ord⟩:=cs.luO D' hD'E
  obtain⟨j,rfl⟩:=htIdx_surj j0 hj0_ne
  refine⟨idxProd r j,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ r,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩⟩, ?_⟩
  refine Algebra.adjoin_le ?_
  rintro _ ⟨γ,rfl⟩
  refine(lpy S D' (div_ne_zero (S'.k6P γ) (S'.k6P (idxProd r j)))).mp ?_
  rw[lci S D' (S'.k6P γ) (S'.k6P (idxProd r j))]
  have hγ:=(lpt.mp (hcoords'_memH' γ)).resolve_left (S'.k6P γ) D'
  have hden:S.k7P D' (S'.coords (idxProd r j))= -H' D':=by
   change S.k7P D' (coords' (idxProd r j))= -H' D'
   rw[hcoords'_prod r j,lco S D' (div_ne_zero (S.k6P r) (π.lkI 0)) (htIdx_ne0 j),
    luh π r D' hArD,hj0_ord]
   simp only[Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_of_ne hD'E,
    H',cs.hH'_off D' hD'E,smul_eq_mul,mul_zero,sub_zero]
   change -(cs.π.lka 0 D') + -((cs.m₀:ℤ)*cs.π.lka 0 D') =
    -(((cs.m₀+1:ℕ):ℤ)*cs.π.lka 0 D')
   push_cast;ring
  omega
 let data:lsh S E S' H':=
  { lsL:=lsL
    ad4:=by dsimp only[S',numC];omega
    lr4:=hcoords'_memH'
    lst:=cs.luA
    lsu:=by change S.k7P E (coords' 1)=_;rw[hcoords'_1];exact cs.luG
    lsv:=by change S.k7P E (coords' 2)=_;rw[hcoords'_2];exact cs.luM
    ltc:=fun α hα0=>by
     by_cases h1:α.1=1
     · rw[show α=1 from Fin.ext (h1.trans h1_val.symm)];change -H' E+1≤S.k7P E (coords' 1)
       rw[hcoords'_1,cs.luG]
     · by_cases h2:α.1=2
       · rw[show α=2 from Fin.ext (h2.trans h2_val.symm)];change -H' E+1≤S.k7P E (coords' 2)
         rw[hcoords'_2,cs.luM]
       · have hα_ne0:α.1≠0:=fun h0=>hα0 (Fin.ext h0)
         let q:Fin (S.k7N+1):=⟨(α.1-3)/N_nz,Nat.div_lt_of_lt_mul (by
          have hα:α.1<2+N_nz*(S.k7N+1)+1:=by
           have:=α.2;dsimp only[S',numC] at this;nlinarith
          omega)⟩
         let r:Fin N_nz:=⟨(α.1-3)%N_nz,Nat.mod_lt _ hN_pos⟩
         have hα:α=idxProd q r:=Fin.ext (by
          dsimp only[idxProd,q,r]
          have:=Nat.div_add_mod (α.1-3) N_nz
          rw[mul_comm] at this;omega)
         rw[hα]
         change -H' E+1≤S.k7P E (coords' (idxProd q r))
         have h1':=hprod_ordE q r
         have hk2:=cs.luu
         change -(cs.H' E)+1≤_;rw[cs.hH'E];omega
    lr3:=fun P=>by
     have h:=cs.lr3 P
     change IsUnit (⟨coords' 0/lqr S P H',_⟩:P.1) ∨
      IsUnit (⟨coords' 1/lqr S P H',_⟩:P.1) ∨
      IsUnit (⟨coords' 2/lqr S P H',_⟩:P.1)
     simp only[hcoords'_0,hcoords'_1,hcoords'_2]
     exact h
    ltd:=cs.luy
    P_u:=cs.P_u
    P_v:=cs.P_v
    lsU:=cs.lsU
    lsW:=cs.lsW
    lsV:=cs.lsV
    ltg:=fun P hPE=>by change coords' 1/_∈P.1;rw[hcoords'_1];exact cs.luE P hPE
    ltj:=fun P hPE=>by change coords' 2/_∈P.1;rw[hcoords'_2];exact cs.luK P hPE
    lte:=fun P hPE hne=>by
     convert cs.luB P hPE hne using 2
     change coords' 1/_=_;rw[hcoords'_1]
    ltf:=by
     convert cs.luC using 2
     apply Subtype.ext;change coords' 1/_=_;rw[hcoords'_1]
    lti:=by
     convert cs.luI using 2
     apply Subtype.ext;change coords' 2/_=_;rw[hcoords'_2]
    lth:=by
     convert cs.luH using 2
     change coords' 2/_=_;rw[hcoords'_2]
    lta:=fun P hnotE=>by
     obtain⟨α,hα,hu⟩:=lux P hnotE
     exact⟨α,lcM α hα,hu⟩ }
 exact⟨⟨H',S',data,luX,lcM,luv,lux,luw⟩⟩
end ContractionSystem
section GlobalContraction
private lemma luZ{S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E){Q:S.toProjModel.k6E}(hQE:Q.k7O E)
  {α:Fin (cm.S'.k7N+1)}(hα:α≠0):
  ∃hmem:cm.S'.coords α/cm.S'.coords 0∈Q.1,
   (⟨cm.S'.coords α/cm.S'.coords 0,hmem⟩:Q.1)∈maximalIdeal Q.1:=by
 have h0u:=cm.data.ltd Q hQE
 obtain⟨u0,hu0⟩:=h0u
 have hs00:cm.S'.coords 0/lqr S Q cm.H'≠0:=
  div_ne_zero (cm.S'.k6P 0) (lqs S Q cm.H')
 have hu0_inv:(u0⁻¹:Q.1ˣ).1.1=(cm.S'.coords 0/lqr S Q cm.H')⁻¹:=
  lu0 _ hu0 hs00
 have hα_memQ:cm.S'.coords α/lqr S Q cm.H'∈Q.1:=
  lrT S Q cm.H' (cm.data.lr4 α)
 have hα_ordE:0<S.k7P E (cm.S'.coords α/lqr S Q cm.H'):=by
  rw[lci S E (cm.S'.k6P α) (lqs S Q cm.H'),
   lqz S Q cm.H' E hQE]
  have:=cm.data.ltc α hα;omega
 have hα_mQ:(⟨cm.S'.coords α/lqr S Q cm.H',hα_memQ⟩:Q.1)∈maximalIdeal Q.1:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu
  have hpos:=(k67 E.1 (div_ne_zero (cm.S'.k6P α) (lqs S Q cm.H'))).mp hα_ordE
  exact(IsLocalRing.mem_maximalIdeal _).mp hpos.2 (hu.map (Subalgebra.inclusion hQE).toRingHom)
 have heq:cm.S'.coords α/cm.S'.coords 0 =
   (cm.S'.coords α/lqr S Q cm.H')*(u0⁻¹:Q.1ˣ).1.1:=by
  rw[hu0_inv];field_simp [lqs S Q cm.H',cm.S'.k6P 0]
 have hmem:cm.S'.coords α/cm.S'.coords 0∈Q.1:=heq ▸ Q.1.mul_mem hα_memQ (u0⁻¹:Q.1ˣ).1.2
 refine⟨hmem, ?_⟩
 have hprod:(⟨cm.S'.coords α/cm.S'.coords 0,hmem⟩:Q.1) =
   ⟨cm.S'.coords α/lqr S Q cm.H',hα_memQ⟩*(u0⁻¹:Q.1ˣ).1:=Subtype.ext heq
 rw[hprod];exact(maximalIdeal Q.1).mul_mem_right _ hα_mQ
private lemma luY{S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E){α:Fin (cm.S'.k7N+1)}(hα0:α≠0):
  Ideal.span ((fun β:Fin (cm.S'.k7N+1)=>
   (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.k7X β α⟩:cm.S'.k6K α)) ''
    (cm.luX:Set (Fin (cm.S'.k7N+1))))= ⊤ := by
 by_contra hne_top
 obtain⟨m,hm_max,hle_m⟩:=Ideal.exists_le_maximal _ hne_top
 let P':cm.S'.k6E:=⟨k7A (cm.S'.k6K α) m,α,m,hm_max,rfl⟩
 have:IsLocalRing P'.1:=ProjModel.k6E.instIsLocalRing P'
 have hAα_le_P':cm.S'.k6K α≤P'.1:=k7z (cm.S'.k6K α) m
 obtain⟨V,hV_le,hV_loc⟩:=IsLocalRing.exists_factor_valuationRing (Subalgebra.val P'.1).toRingHom
 have hP'_le_V:∀x∈P'.1,x∈V:=fun x hx=>hV_le ⟨x,hx⟩
 have hC_V:∀c:C,algebraMap C K c∈V:=fun c=>hP'_le_V _ (P'.1.algebraMap_mem c)
 have hV_ne_top:V≠ ⊤ := by
  intro htop
  have hm_ne_bot:m≠ ⊥ := by
   intro hbot
   have hK_eq_C:∀z:K,z∈Set.range (algebraMap C K):=fun z=>by
    have:IsFractionRing (cm.S'.k6K α) K:=cm.S'.k6M α
    have:Algebra.FiniteType C (cm.S'.k6K α):=cm.S'.k6L α
    have hbij:=k7Y (C:=C) (A:=cm.S'.k6K α) m
    have hfield:IsField (cm.S'.k6K α):=by
     let:Field (cm.S'.k6K α ⧸ m):=Ideal.Quotient.field m
     have:(cm.S'.k6K α ⧸ m) ≃+* cm.S'.k6K α:=
      (Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot _)
     exact this.symm.toMulEquiv.isField (Field.toIsField (cm.S'.k6K α ⧸ m))
    have hsurj:Function.Surjective (algebraMap C (cm.S'.k6K α)):=fun a=>by
     obtain⟨c,hc⟩:=hbij.2 (Ideal.Quotient.mk m a)
     refine⟨c, ?_⟩
     have hsub:algebraMap C (cm.S'.k6K α) c-a∈m:=Ideal.Quotient.eq.mp hc
     rw[hbot,Ideal.mem_bot,sub_eq_zero] at hsub;exact hsub
    obtain⟨⟨a,s⟩,hzs⟩:=IsLocalization.surj (nonZeroDivisors (cm.S'.k6K α)) z
    obtain⟨ca,rfl⟩:=hsurj a
    obtain⟨cs,hcs⟩:=hsurj s.1
    have hcs0:cs≠0:=fun h0=>nonZeroDivisors.ne_zero s.2 (by rw[←hcs,h0,map_zero])
    refine⟨ca/cs, ?_⟩
    have hcsK:algebraMap C K cs≠0:=(map_ne_zero_iff _ (algebraMap C K).injective).mpr hcs0
    apply mul_right_cancel₀ hcsK
    rw[map_div₀,div_mul_cancel₀ _ hcsK]
    change algebraMap C K ca=z*algebraMap C K cs
    have hzs':z*(s.1:K)=algebraMap C K ca:=hzs
    rw[←hzs', ←hcs];rfl
   obtain⟨ϖ,hϖ0,hϖ1⟩:=gfq.lah S E
   obtain⟨c,hc⟩:=hK_eq_C ϖ
   have hc0:c≠0:=fun h0=>hϖ0 (by rw[←hc,h0,map_zero])
   have hord0:S.k7P E ϖ=0:=by
    rw[←hc]
    exact(k61 E.1 (hc ▸ hϖ0)).mpr ⟨E.1.algebraMap_mem c,
     (isUnit_iff_ne_zero.mpr hc0).map (algebraMap C E.1)⟩
   omega
  obtain⟨x,hxm,hx0⟩:∃x∈m,x≠0:=by
   by_contra h;push Not at h
   exact hm_ne_bot (eq_bot_iff.mpr fun z hz=>Ideal.mem_bot.mpr (h z hz))
  have hx_mP':(⟨x.1,k7z _ m x.2⟩:P'.1)∈maximalIdeal P'.1:=
   (IsLocalRing.mem_maximalIdeal _).mpr ((k7L _ m x).mp hxm)
  have hx_inv_V:x.1⁻¹∈V:=htop ▸ ValuationSubring.mem_top _
  have hx_uV:IsUnit (⟨x.1,hV_le ⟨x.1,k7z _ m x.2⟩⟩:V):=
   isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹,hx_inv_V⟩,Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hx0))⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hx_mP' (hV_loc.map_nonunit _ hx_uV)
 obtain⟨j,q,hq_prime,hdomV,hq_ne_bot_fn,_⟩:=
  S.toProjModel.k7k V hC_V
 have hq_ne_bot:q≠ ⊥ := hq_ne_bot_fn hV_ne_top
 have hβ_mV:∀β∈cm.luX,
   (⟨cm.S'.coords β/cm.S'.coords α,hP'_le_V _ (hAα_le_P' (cm.S'.k7X β α))⟩:V) ∈
   maximalIdeal V:=fun β hβ=>by
  have hmem_m:(⟨cm.S'.coords β/cm.S'.coords α,cm.S'.k7X β α⟩:cm.S'.k6K α)∈m:=
   hle_m (Ideal.subset_span ⟨β,hβ,rfl⟩)
  have hmem_mP':(⟨cm.S'.coords β/cm.S'.coords α,hAα_le_P' (cm.S'.k7X β α)⟩:P'.1) ∈
    maximalIdeal P'.1:=
   (IsLocalRing.mem_maximalIdeal _).mpr ((k7L _ m _).mp hmem_m)
  exact(IsLocalRing.mem_maximalIdeal _).mpr fun hu=>
   (IsLocalRing.mem_maximalIdeal _).mp hmem_mP' (hV_loc.map_nonunit _ hu)
 have hcontra_of_inv_in_V:∀β∈cm.luX,cm.S'.coords α/cm.S'.coords β∈V→False:=fun β hβ hinvV=>by
  have hu:IsUnit (⟨cm.S'.coords β/cm.S'.coords α,
    hP'_le_V _ (hAα_le_P' (cm.S'.k7X β α))⟩:V):=
   isUnit_iff_exists_inv.mpr ⟨⟨cm.S'.coords α/cm.S'.coords β,hinvV⟩,Subtype.ext (by
    change (cm.S'.coords β/cm.S'.coords α)*(cm.S'.coords α/cm.S'.coords β)=1
    field_simp [cm.S'.k6P α,cm.S'.k6P β])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp (hβ_mV β hβ) hu
 by_cases hq_max:q.IsMaximal
 · let Q:S.toProjModel.k6E:=⟨k7A (S.k6K j) q,j,q,hq_max,rfl⟩
   have:IsLocalRing Q.1:=ProjModel.k6E.instIsLocalRing Q
   have hnotE:¬ Q.k7O E:=fun hQE=>by
    obtain⟨hm,hα_mQ⟩:=luZ cm hQE hα0
    have hα_mV:(⟨cm.S'.coords α/cm.S'.coords 0,hdomV.1 hm⟩:V)∈maximalIdeal V:=hdomV.2 _ hα_mQ
    have hinvV:cm.S'.coords 0/cm.S'.coords α∈V:=hP'_le_V _ (hAα_le_P' (cm.S'.k7X 0 α))
    exact(IsLocalRing.mem_maximalIdeal _).mp hα_mV
     (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvV⟩,Subtype.ext (by
      change (cm.S'.coords α/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords α)=1
      field_simp [cm.S'.k6P α,cm.S'.k6P 0])⟩)
   obtain⟨β,hβ,huβ⟩:=cm.lux Q hnotE
   obtain⟨uβ,huβ_eq⟩:=huβ
   have hsβ0:cm.S'.coords β/lqr S Q cm.H'≠0:=
    div_ne_zero (cm.S'.k6P β) (lqs S Q cm.H')
   have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/lqr S Q cm.H')⁻¹:=
    lu0 _ huβ_eq hsβ0
   have hinvQ:cm.S'.coords α/cm.S'.coords β∈Q.1:=by
    have heq:cm.S'.coords α/cm.S'.coords β =
      (cm.S'.coords α/lqr S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
     rw[huβ_inv];field_simp [lqs S Q cm.H',cm.S'.k6P β]
    rw[heq];exact Q.1.mul_mem (lrT S Q cm.H' (cm.data.lr4 α)) (uβ⁻¹:Q.1ˣ).1.2
   exact hcontra_of_inv_in_V β hβ (hdomV.1 hinvQ)
 · let D':S.toProjModel.gfg:=⟨k7A (S.k6K j) q,j,q,hq_prime,hq_ne_bot,hq_max,rfl⟩
   have:IsLocalRing D'.1:=ProjModel.gfg.instIsLocalRing D'
   have hD'E:D'≠E:=fun hEq=>by
    have hpos:0<S.k7P E (cm.S'.coords α/cm.S'.coords 0):=by
     rw[lci S E (cm.S'.k6P α) (cm.S'.k6P 0),cm.data.lst]
     have:=cm.data.ltc α hα0;omega
    obtain⟨hmE,hα_mE⟩:=(k67 E.1 (div_ne_zero (cm.S'.k6P α) (cm.S'.k6P 0))).mp hpos
    have hα_mD:(⟨cm.S'.coords α/cm.S'.coords 0,hEq.symm ▸ hmE⟩:D'.1)∈maximalIdeal D'.1:=by
     subst hEq;exact hα_mE
    have hα_mV:(⟨cm.S'.coords α/cm.S'.coords 0,hdomV.1 (hEq.symm ▸ hmE)⟩:V)∈maximalIdeal V:=
     hdomV.2 _ hα_mD
    have hinvV:cm.S'.coords 0/cm.S'.coords α∈V:=hP'_le_V _ (hAα_le_P' (cm.S'.k7X 0 α))
    exact(IsLocalRing.mem_maximalIdeal _).mp hα_mV
     (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvV⟩,Subtype.ext (by
      change (cm.S'.coords α/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords α)=1
      field_simp [cm.S'.k6P α,cm.S'.k6P 0])⟩)
   obtain⟨β,hβ,hAβ_le⟩:=cm.luw D' hD'E
   exact hcontra_of_inv_in_V β hβ (hdomV.1 (hAβ_le (cm.S'.k7X α β)))
private lemma lue
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E):
  let ctx:=ltt cm.data
  (∀P':cm.S'.k6E,P'.1=ctx.lsj∨ ∃Q:S.toProjModel.k6E, ¬ Q.k7O E∧P'.1=Q.1) ∧
  (∀Q:S.toProjModel.k6E, ¬ Q.k7O E→cm.S'.k6F Q.1):=by
 intro ctx
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 constructor
 · intro P'
   by_cases hex_ne0:∃α:Fin (cm.S'.k7N+1),α≠0∧cm.S'.k6K α≤P'.1
   · right
     obtain⟨α,hα0,hAα_le⟩:=hex_ne0
     let mα:Ideal (cm.S'.k6K α):=(maximalIdeal P'.1).comap (Subalgebra.inclusion hAα_le).toRingHom
     have hmα_max:mα.IsMaximal:=(P'.k7a α hAα_le).1
     have hex_β:∃β∈cm.luX,
       (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.k7X β α⟩:cm.S'.k6K α)∉mα:=by
      by_contra hall;push Not at hall
      have htop_le:(⊤ : Ideal (cm.S'.k6K α))≤ mα:=by
       rw[←luY cm hα0,Ideal.span_le]
       rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
      exact hmα_max.ne_top (top_unique htop_le)
     obtain⟨β,hβ,hβ_notm⟩:=hex_β
     have hAβ_le:cm.S'.k6K β≤P'.1:=by
      have hP'_loc:=(P'.k7a α hAα_le).2
      have hglue:=cm.S'.k7C α β mα hβ_notm
      exact hP'_loc.symm ▸ hglue.1
     obtain⟨r,hAr_le⟩:=cm.luv β hβ
     have hAr_P':S.k6K r≤P'.1:=le_trans hAr_le hAβ_le
     let mS:Ideal (S.k6K r):=(maximalIdeal P'.1).comap (Subalgebra.inclusion hAr_P').toRingHom
     have hmS_max:mS.IsMaximal:=by
      let evS:S.k6K r →ₐ[C] C:=P'.ev.comp (Subalgebra.inclusion hAr_P')
      have hker:RingHom.ker evS.toRingHom=mS:=by ext x;exact P'.k7c ⟨x.1,hAr_P' x.2⟩
      rw[←hker];exact RingHom.ker_isMaximal_of_surjective evS.toRingHom fun c=>⟨algebraMap C _ c,evS.commutes c⟩
     let Q:S.toProjModel.k6E:=⟨k7A (S.k6K r) mS,r,mS,hmS_max,rfl⟩
     have:IsLocalRing Q.1:=ProjModel.k6E.instIsLocalRing Q
     have hQ_le_P':Q.1≤P'.1:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hsu:IsUnit (⟨s.1,hAr_P' s.2⟩:P'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      rw[div_eq_mul_inv];exact P'.1.mul_mem (hAr_P' a.2) (luP (hAr_P' s.2) hsu)
     have hdomQP':ProjModel.k6G Q.1 P'.1:=ProjModel.k6E.k7t Q P' hQ_le_P'
     have hQ_notE:¬ Q.k7O E:=fun hQE=>by
      obtain⟨hm,hβ_mQ⟩:=luZ cm hQE (cm.lcM β hβ)
      have hβ_mP':(⟨cm.S'.coords β/cm.S'.coords 0,hQ_le_P' hm⟩:P'.1)∈maximalIdeal P'.1:=hdomQP'.2 _ hβ_mQ
      have hinvP':cm.S'.coords 0/cm.S'.coords β∈P'.1:=hAβ_le (cm.S'.k7X 0 β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hβ_mP'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvP'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords β)=1
        field_simp [cm.S'.k6P β,cm.S'.k6P 0])⟩)
     have hβ_unitQ:IsUnit (⟨cm.S'.coords β/lqr S Q cm.H',
       lrT S Q cm.H' (cm.data.lr4 β)⟩:Q.1):=by
      by_contra hnu
      have hβ_mQ:(⟨cm.S'.coords β/lqr S Q cm.H',
        lrT S Q cm.H' (cm.data.lr4 β)⟩:Q.1)∈maximalIdeal Q.1:=
       (IsLocalRing.mem_maximalIdeal _).mpr hnu
      obtain⟨γ,_,huγ⟩:=cm.lux Q hQ_notE
      obtain⟨uγ,huγ_eq⟩:=huγ
      have hsγ0:cm.S'.coords γ/lqr S Q cm.H'≠0:=
       div_ne_zero (cm.S'.k6P γ) (lqs S Q cm.H')
      have huγ_inv:(uγ⁻¹:Q.1ˣ).1.1=(cm.S'.coords γ/lqr S Q cm.H')⁻¹:=
       lu0 _ huγ_eq hsγ0
      have hratio_eq:cm.S'.coords β/cm.S'.coords γ =
        (cm.S'.coords β/lqr S Q cm.H')*(uγ⁻¹:Q.1ˣ).1.1:=by
       rw[huγ_inv];field_simp [lqs S Q cm.H',cm.S'.k6P γ]
      have hratio_Q:cm.S'.coords β/cm.S'.coords γ∈Q.1:=
       hratio_eq ▸ Q.1.mul_mem (lrT S Q cm.H' (cm.data.lr4 β)) (uγ⁻¹:Q.1ˣ).1.2
      have hratio_mQ:(⟨cm.S'.coords β/cm.S'.coords γ,hratio_Q⟩:Q.1)∈maximalIdeal Q.1:=by
       rw[show(⟨cm.S'.coords β/cm.S'.coords γ,hratio_Q⟩:Q.1) =
        ⟨cm.S'.coords β/lqr S Q cm.H',
         lrT S Q cm.H' (cm.data.lr4 β)⟩*(uγ⁻¹:Q.1ˣ).1 from
        Subtype.ext hratio_eq]
       exact(maximalIdeal Q.1).mul_mem_right _ hβ_mQ
      have hratio_mP':=hdomQP'.2 _ hratio_mQ
      have hinv_P':cm.S'.coords γ/cm.S'.coords β∈P'.1:=hAβ_le (cm.S'.k7X γ β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hratio_mP'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinv_P'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords γ)*(cm.S'.coords γ/cm.S'.coords β)=1
        field_simp [cm.S'.k6P β,cm.S'.k6P γ])⟩)
     have hAβ_le_Q:cm.S'.k6K β≤Q.1:=by
      obtain⟨uβ,huβ_eq⟩:=hβ_unitQ
      have hsβ0:cm.S'.coords β/lqr S Q cm.H'≠0:=
       div_ne_zero (cm.S'.k6P β) (lqs S Q cm.H')
      have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/lqr S Q cm.H')⁻¹:=
       lu0 _ huβ_eq hsβ0
      refine Algebra.adjoin_le ?_
      rintro _ ⟨γ,rfl⟩
      change cm.S'.coords γ/cm.S'.coords β∈Q.1
      have heq:cm.S'.coords γ/cm.S'.coords β =
        (cm.S'.coords γ/lqr S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
       rw[huβ_inv];field_simp [lqs S Q cm.H',cm.S'.k6P β]
      rw[heq];exact Q.1.mul_mem (lrT S Q cm.H' (cm.data.lr4 γ)) (uβ⁻¹:Q.1ˣ).1.2
     have hP'_le_Q:P'.1≤Q.1:=by
      have hP'_loc:=(P'.k7a β hAβ_le).2
      rw[hP'_loc]
      rintro x ⟨a,s,hs,rfl⟩
      have hsuQ:IsUnit (⟨s.1,hAβ_le_Q s.2⟩:Q.1):=by
       by_contra hnu;exact hs (hdomQP'.2 ⟨s.1,hAβ_le_Q s.2⟩ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
      rw[div_eq_mul_inv];exact Q.1.mul_mem (hAβ_le_Q a.2) (luP (hAβ_le_Q s.2) hsuQ)
     exact⟨Q,hQ_notE,le_antisymm hP'_le_Q hQ_le_P'⟩
   ·
    left
    obtain⟨j,m,hm,hP'_O⟩:=P'.2
    have hj0:j=0:=by
     by_contra hj
     exact hex_ne0 ⟨j,hj,hP'_O.symm ▸ k7z (cm.S'.k6K j) m⟩
    subst hj0
    have hA0_le:cm.S'.k6K 0≤P'.1:=hP'_O.symm ▸ k7z (cm.S'.k6K 0) m
    have hall_m:∀α:Fin (cm.S'.k7N+1),α≠0 →
      (⟨cm.S'.coords α/cm.S'.coords 0,cm.S'.k7X α 0⟩:cm.S'.k6K 0)∈m:=fun α hα0=>by
     by_contra hnot
     have hglue:=cm.S'.k7C 0 α m hnot
     exact hex_ne0 ⟨α,hα0,hP'_O.symm ▸ hglue.1⟩
    have hqE_le:∀x:cm.S'.k6K 0,
      (⟨x.1,ctx.hR0.symm ▸ x.2⟩:ctx.R0)∈ctx.qE→x∈m:=fun x hx=>by
     let m0:Ideal (cm.S'.k6K 0):=
      Ideal.span { z:cm.S'.k6K 0 | ∃(α:Fin (cm.S'.k7N+1)),α≠0∧z.1=cm.S'.coords α/cm.S'.coords 0 }
     have hm0_le_m:m0≤ m:=by
      rw[Ideal.span_le];rintro z ⟨α,hα0,hz⟩
      exact(show z=⟨cm.S'.coords α/cm.S'.coords 0,cm.S'.k7X α 0⟩ from Subtype.ext hz) ▸ hall_m α hα0
     have hquot_C:∀z:cm.S'.k6K 0, ∃c:C,z-algebraMap C _ c∈m0:=fun z=>by
      refine Algebra.adjoin_induction (p:=fun w hw=> ∃c:C,(⟨w,hw⟩:cm.S'.k6K 0)-algebraMap C _ c∈m0) ?_ ?_ ?_ ?_ z.2
      · rintro _ ⟨α,rfl⟩
        by_cases hα0:α=0
        · subst hα0;refine⟨1, ?_⟩
          have h0eq:(⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.k6K 0) -
            algebraMap C (cm.S'.k6K 0) 1=0:=
           Subtype.ext (by simp[div_self (cm.S'.k6P 0)])
          change (⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.k6K 0) -
           algebraMap C (cm.S'.k6K 0) 1∈m0
          rw[h0eq];exact m0.zero_mem
        · exact⟨0,by rw[map_zero,sub_zero];exact Ideal.subset_span ⟨α,hα0,rfl⟩⟩
      · intro c;exact⟨c,by rw[show(⟨algebraMap C K c,_⟩:cm.S'.k6K 0)=algebraMap C _ c from rfl,sub_self];exact m0.zero_mem⟩
      · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
        refine⟨ca+cb, ?_⟩
        have heq:(⟨a+b,(cm.S'.k6K 0).add_mem ha hb⟩:cm.S'.k6K 0)-algebraMap C _ (ca+cb) =
          (⟨a,ha⟩-algebraMap C _ ca)+(⟨b,hb⟩-algebraMap C _ cb):=Subtype.ext (by simp[map_add];ring)
        rw[heq];exact m0.add_mem hca hcb
      · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
        refine⟨ca*cb, ?_⟩
        have heq:(⟨a*b,(cm.S'.k6K 0).mul_mem ha hb⟩:cm.S'.k6K 0)-algebraMap C _ (ca*cb) =
          ⟨a,ha⟩*(⟨b,hb⟩-algebraMap C _ cb)+algebraMap C _ cb*(⟨a,ha⟩-algebraMap C _ ca):=
         Subtype.ext (by simp[map_mul];ring)
        rw[heq];exact m0.add_mem (m0.mul_mem_left _ hcb) (m0.mul_mem_left _ hca)
     obtain⟨c,hc⟩:=hquot_C x
     have hm0_le_qE:∀z∈m0,(⟨z.1,ctx.hR0.symm ▸ z.2⟩:ctx.R0)∈ctx.qE:=fun z hz=>by
      refine Submodule.span_induction (p:=fun w _=>(⟨w.1,ctx.hR0.symm ▸ w.2⟩:ctx.R0)∈ctx.qE) ?_ ?_ ?_ ?_ hz
      · rintro w ⟨α,hα0,hw⟩
        have hpos:0<S.k7P E (cm.S'.coords α/cm.S'.coords 0):=by
         rw[lci S E (cm.S'.k6P α) (cm.S'.k6P 0),cm.data.lst]
         have:=cm.data.ltc α hα0;omega
        obtain⟨hmemE,hmE⟩:=(k67 E.1 (div_ne_zero (cm.S'.k6P α) (cm.S'.k6P 0))).mp hpos
        rw[ctx.lto]
        change (⟨w.1,ctx.lsY (ctx.hR0.symm ▸ w.2)⟩:E.1)∈maximalIdeal E.1
        have:(⟨w.1,ctx.lsY (ctx.hR0.symm ▸ w.2)⟩:E.1)=⟨cm.S'.coords α/cm.S'.coords 0,hmemE⟩:=Subtype.ext hw
        rw[this];exact hmE
      · exact ctx.qE.zero_mem
      · intro a b _ _ ha hb;exact ctx.qE.add_mem ha hb
      · intro r a _ ha;exact ctx.qE.mul_mem_left ⟨r.1,ctx.hR0.symm ▸ r.2⟩ ha
     have hc_qE:algebraMap C ctx.R0 c∈ctx.qE:=by
      have hsub:=ctx.qE.sub_mem hx (hm0_le_qE _ hc)
      have heq:(⟨x.1,ctx.hR0.symm ▸ x.2⟩:ctx.R0)-⟨(x-algebraMap C _ c).1,ctx.hR0.symm ▸ (x-algebraMap C _ c).2⟩ =
        algebraMap C ctx.R0 c:=Subtype.ext (by simp)
      rwa[heq] at hsub
     have hc0:c=0:=by
      by_contra hc_ne0
      exact ctx.ltp.ne_top (Ideal.eq_top_of_isUnit_mem ctx.qE hc_qE ((isUnit_iff_ne_zero.mpr hc_ne0).map (algebraMap C ctx.R0)))
     rw[hc0,map_zero,sub_zero] at hc
     exact hm0_le_m hc
    have hEq_m:m=ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom:=by
     have hle:ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom≤ m:=by
      rw[Ideal.map_le_iff_le_comap]
      intro r hr;exact hqE_le _ hr
     have:ctx.qE.IsMaximal:=ctx.ltp
     have hmax':(ctx.qE.map (Subalgebra.equivOfEq _ _ ctx.hR0).toRingHom).IsMaximal:=
      Ideal.map_isMaximal_of_equiv (Subalgebra.equivOfEq _ _ ctx.hR0).toRingEquiv
     exact(hmax'.eq_of_le hm.ne_top hle).symm
    rw[hP'_O,ctx.lsR]
    ext z
    constructor
    · rintro ⟨a,s,hs,rfl⟩
      refine⟨⟨a.1,ctx.hR0.symm ▸ a.2⟩,⟨s.1,ctx.hR0.symm ▸ s.2⟩, ?_,rfl⟩
      intro hsq;exact hs (hqE_le s hsq)
    · rintro ⟨a,s,hs,rfl⟩
      refine⟨⟨a.1,ctx.hR0 ▸ a.2⟩,⟨s.1,ctx.hR0 ▸ s.2⟩, ?_,rfl⟩
      intro hsm
      rw[hEq_m] at hsm
      obtain⟨s',hs'_q,hs'_eq⟩:=(Ideal.mem_map_iff_of_surjective _ (Subalgebra.equivOfEq _ _ ctx.hR0).surjective).mp hsm
      have:s=s':=Subtype.ext (congr_arg Subtype.val hs'_eq).symm
      exact hs (this ▸ hs'_q)
 ·
  intro Q hnotE
  obtain⟨β,hβ,huβ⟩:=cm.lux Q hnotE
  obtain⟨r,hAr_le⟩:=cm.luv β hβ
  obtain⟨uβ,huβ_eq⟩:=huβ
  have hsβ0:cm.S'.coords β/lqr S Q cm.H'≠0:=
   div_ne_zero (cm.S'.k6P β) (lqs S Q cm.H')
  have huβ_inv:(uβ⁻¹:Q.1ˣ).1.1=(cm.S'.coords β/lqr S Q cm.H')⁻¹:=
   lu0 _ huβ_eq hsβ0
  have hAβ_le_Q:cm.S'.k6K β≤Q.1:=by
   refine Algebra.adjoin_le ?_
   rintro _ ⟨γ,rfl⟩
   change cm.S'.coords γ/cm.S'.coords β∈Q.1
   have heq:cm.S'.coords γ/cm.S'.coords β =
     (cm.S'.coords γ/lqr S Q cm.H')*(uβ⁻¹:Q.1ˣ).1.1:=by
    rw[huβ_inv];field_simp [lqs S Q cm.H',cm.S'.k6P β]
   rw[heq];exact Q.1.mul_mem (lrT S Q cm.H' (cm.data.lr4 γ)) (uβ⁻¹:Q.1ˣ).1.2
  let m':Ideal (cm.S'.k6K β):=(maximalIdeal Q.1).comap (Subalgebra.inclusion hAβ_le_Q).toRingHom
  have hm'_max:m'.IsMaximal:=by
   let ev':cm.S'.k6K β →ₐ[C] C:=Q.ev.comp (Subalgebra.inclusion hAβ_le_Q)
   have hker:RingHom.ker ev'.toRingHom=m':=by ext x;exact Q.k7c ⟨x.1,hAβ_le_Q x.2⟩
   rw[←hker];exact RingHom.ker_isMaximal_of_surjective ev'.toRingHom fun c=>⟨algebraMap C _ c,ev'.commutes c⟩
  refine⟨β,m',hm'_max, ?_⟩
  have hAr_le_Q:S.k6K r≤Q.1:=le_trans hAr_le hAβ_le_Q
  have hQ_loc:=(Q.k7a r hAr_le_Q).2
  apply le_antisymm
  · rw[hQ_loc]
    rintro x ⟨a,s,hs,rfl⟩
    exact⟨⟨a.1,hAr_le a.2⟩,⟨s.1,hAr_le s.2⟩,hs,rfl⟩
  · rintro x ⟨a,s,hs,rfl⟩
    have hsu:IsUnit (⟨s.1,hAβ_le_Q s.2⟩:Q.1):=IsLocalRing.notMem_maximalIdeal.mp hs
    rw[div_eq_mul_inv];exact Q.1.mul_mem (hAβ_le_Q a.2) (luP (hAβ_le_Q s.2) hsu)
def luf
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E):k6J C K where
 toProjModel:=cm.S'
 k71:=fun P'=>by
  let ctx:=ltt cm.data
  rcases (lue cm).1 P' with hEq | ⟨Q,_,hEq⟩
  · exact hEq.symm ▸ lt4 ctx
  · exact hEq.symm ▸ S.k71 Q
private lemma luW
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E)(O:Subalgebra C K):
  (luf cm).toProjModel.k6H O↔
   S.toProjModel.k6H O∧O≠E.1:=by
 let S':=luf cm
 let ctx:=ltt cm.data
 have:ctx.qE.IsPrime:=ctx.ltp.isPrime
 constructor
 · intro hO'
   let D':cm.S'.gfg:=⟨O,hO'⟩
   have:IsLocalRing D'.1:=ProjModel.gfg.instIsLocalRing D'
   have hD'_dvr:IsDiscreteValuationRing D'.1:=k6J.gfg.instIsDiscreteValuationRing S' D'
   have hD'_frac:IsFractionRing D'.1 K:=ProjModel.gfg.instIsFractionRing D'
   have hfrom_prod:∀β∈cm.luX,cm.S'.k6K β≤D'.1 →
     S.toProjModel.k6H O∧O≠E.1:=fun β hβ hAβ_le=>by
    obtain⟨r,hAr_le⟩:=cm.luv β hβ
    have hAr_D':S.k6K r≤D'.1:=le_trans hAr_le hAβ_le
    let pS:Ideal (S.k6K r):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hAr_D').toRingHom
    have hpS_prime:pS.IsPrime:=Ideal.IsPrime.comap _
    have hpS_ne_bot:pS≠ ⊥ := fun hbot=>by
     obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D'.1
     have:IsFractionRing (S.k6K r) K:=S.k6M r
     obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors (S.k6K r)) ϖ.1
     have hs0:s.1≠0:=nonZeroDivisors.ne_zero s.2
     have ha_pS:a∈pS:=by
      change (⟨a.1,hAr_D' a.2⟩:D'.1)∈maximalIdeal D'.1
      have hprod:(⟨a.1,hAr_D' a.2⟩:D'.1)=ϖ*⟨s.1.1,hAr_D' s.1.2⟩:=Subtype.ext has.symm
      rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
     rw[hbot,Ideal.mem_bot] at ha_pS
     have hϖ0:ϖ.1*s.1.1=0:=has.trans (congr_arg Subtype.val ha_pS)
     exact hϖ.ne_zero (Subtype.ext ((mul_eq_zero.mp hϖ0).resolve_right (Subtype.coe_ne_coe.mpr hs0)))
    have hpS_nmax:¬ pS.IsMaximal:=fun hmax=>by
     let Q:S.toProjModel.k6E:=⟨k7A (S.k6K r) pS,r,pS,hmax,rfl⟩
     have:IsLocalRing Q.1:=ProjModel.k6E.instIsLocalRing Q
     have hQ_le_D':Q.1≤D'.1:=by
      rintro x ⟨a,s,hs,rfl⟩
      have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      rw[div_eq_mul_inv];exact D'.1.mul_mem (hAr_D' a.2) (luP (hAr_D' s.2) hsu)
     have hdomQD':ProjModel.k6G Q.1 D'.1:=by
      refine⟨hQ_le_D',fun x hx=> ?_⟩
      obtain⟨a,s,ha,hs,hxeq⟩:=(k7K (S.k6K r) pS x).mp hx
      have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
      have hsinv:s.1⁻¹∈D'.1:=luP (hAr_D' s.2) hsu
      have hprod:(⟨x.1,hQ_le_D' x.2⟩:D'.1)=⟨a.1,hAr_D' a.2⟩*⟨s.1⁻¹,hsinv⟩:=
       Subtype.ext (by change x.1=a.1*s.1⁻¹;rw[hxeq,div_eq_mul_inv])
      rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ha
     have hQ_notE:¬ Q.k7O E:=fun hQE=>by
      obtain⟨hm,hβ_mQ⟩:=luZ cm hQE (cm.lcM β hβ)
      have hβ_mD':=hdomQD'.2 _ hβ_mQ
      have hinvD':cm.S'.coords 0/cm.S'.coords β∈D'.1:=hAβ_le (cm.S'.k7X 0 β)
      exact(IsLocalRing.mem_maximalIdeal _).mp hβ_mD'
       (isUnit_iff_exists_inv.mpr ⟨⟨_,hinvD'⟩,Subtype.ext (by
        change (cm.S'.coords β/cm.S'.coords 0)*(cm.S'.coords 0/cm.S'.coords β)=1
        field_simp [cm.S'.k6P β,cm.S'.k6P 0])⟩)
     have hQ_S':cm.S'.k6F Q.1:=(lue cm).2 Q hQ_notE
     let Q':cm.S'.k6E:=⟨Q.1,hQ_S'⟩
     have:IsLocalRing Q'.1:=ProjModel.k6E.instIsLocalRing Q'
     have hC_D':∀c:C,algebraMap C K c∈k69 D'.1:=fun c=>D'.1.algebraMap_mem c
     let V_D':Subalgebra C K:={ (k69 D'.1).toSubring with algebraMap_mem':=hC_D' }
     have:IsLocalRing V_D':=by change IsLocalRing (k69 D'.1);infer_instance
     have hV_eq:V_D'=D'.1:=Subalgebra.ext fun _=>Iff.rfl
     obtain⟨jQ,mQ,hmQ,hQ'_O⟩:=Q'.2
     obtain⟨jD,pD,hpD,_,hpD_nmax,hD'_O⟩:=D'.2
     have:mQ.IsPrime:=hmQ.isPrime
     have:pD.IsPrime:=hpD
     have:IsLocalRing (k7A (cm.S'.k6K jQ) mQ):=k7G _ mQ
     have:IsLocalRing (k7A (cm.S'.k6K jD) pD):=k7G _ pD
     have hdom1:ProjModel.k6G (k7A (cm.S'.k6K jQ) mQ) V_D':=
      ⟨by rw[←hQ'_O,hV_eq];exact hdomQD'.1,
      fun x hx=>by
       have hx':(⟨x.1,hQ'_O.symm ▸ x.2⟩:Q'.1)∈maximalIdeal Q'.1:=by
        rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
        intro hu;exact hx (hu.map (Subalgebra.equivOfEq _ _ hQ'_O).toRingHom)
       have hmem:=hdomQD'.2 _ hx'
       rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hmem ⊢
       intro hu;exact hmem (hu.map (Subalgebra.equivOfEq _ _ hV_eq).toRingHom)⟩
     have hdom2:ProjModel.k6G (k7A (cm.S'.k6K jD) pD) V_D':=
      ⟨by rw[←hD'_O,hV_eq],
      fun x hx=>by
       rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
       intro hu;exact hx (hu.map (Subalgebra.equivOfEq _ _ (hV_eq.trans hD'_O)).toRingHom)⟩
     have hEq_QD:Q'.1=D'.1:=by
      rw[hQ'_O,hD'_O];exact cm.S'.k6O V_D' jQ jD mQ pD hdom1 hdom2
     have:Algebra.FiniteType C (cm.S'.k6K jD):=cm.S'.k6L jD
     apply hpD_nmax
     rw[ProjModel.k7v (cm.S'.k6K jD) pD]
     let e1:Q'.1 ≃ₐ[C] k7A (cm.S'.k6K jD) pD:=Subalgebra.equivOfEq _ _ (hEq_QD.trans hD'_O)
     let eRes:ResidueField Q'.1 ≃+* ResidueField (k7A (cm.S'.k6K jD) pD):=
      IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv
     intro y
     have hex_c:∃c:C,algebraMap C (ResidueField Q'.1) c=eRes.symm y:=by
      obtain⟨x,hx⟩:=Ideal.Quotient.mk_surjective (eRes.symm y)
      refine⟨Q'.ev x, ?_⟩
      rw[←hx]
      exact(Ideal.Quotient.eq.mpr (Q'.k72 x)).symm
     obtain⟨c,hc⟩:=hex_c
     refine⟨c, ?_⟩
     have h1:eRes (algebraMap C (ResidueField Q'.1) c)=y:=by
      rw[hc,eRes.apply_symm_apply]
     have h2:eRes (algebraMap C (ResidueField Q'.1) c) =
       algebraMap C (ResidueField (k7A (cm.S'.k6K jD) pD)) c:=by
      change IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv (IsLocalRing.residue Q'.1 (algebraMap C Q'.1 c))=_
      rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
      change IsLocalRing.residue _ (e1 (algebraMap C Q'.1 c))=_
      rw[e1.commutes];rfl
     exact h2.symm.trans h1
    let D:S.toProjModel.gfg:=⟨k7A (S.k6K r) pS,r,pS,hpS_prime,hpS_ne_bot,hpS_nmax,rfl⟩
    have:IsLocalRing D.1:=ProjModel.gfg.instIsLocalRing D
    have hD_le_D':D.1≤D'.1:=by
     rintro x ⟨a,s,hs,rfl⟩
     have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     rw[div_eq_mul_inv];exact D'.1.mul_mem (hAr_D' a.2) (luP (hAr_D' s.2) hsu)
    have hdomDD':ProjModel.k6G D.1 D'.1:=by
     refine⟨hD_le_D',fun x hx=> ?_⟩
     obtain⟨a,s,ha,hs,hxeq⟩:=(k7K (S.k6K r) pS x).mp hx
     have hsu:IsUnit (⟨s.1,hAr_D' s.2⟩:D'.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     have hsinv:s.1⁻¹∈D'.1:=luP (hAr_D' s.2) hsu
     have hprod:(⟨x.1,hD_le_D' x.2⟩:D'.1)=⟨a.1,hAr_D' a.2⟩*⟨s.1⁻¹,hsinv⟩:=
      Subtype.ext (by change x.1=a.1*s.1⁻¹;rw[hxeq,div_eq_mul_inv])
     rw[hprod];exact(maximalIdeal D'.1).mul_mem_right _ ha
    have:IsDiscreteValuationRing D.1:=k6J.gfg.instIsDiscreteValuationRing S D
    have:IsFractionRing D.1 K:=ProjModel.gfg.instIsFractionRing D
    have hEq_DD':D.1=D'.1:=lsq hdomDD'
    have hneE:O≠E.1:=fun hEq=>by
     have hinv:cm.S'.coords 0/cm.S'.coords β∈E.1:=hEq ▸ hAβ_le (cm.S'.k7X 0 β)
     have hnn:=(lpy S E (div_ne_zero (cm.S'.k6P 0) (cm.S'.k6P β))).mpr hinv
     rw[lci S E (cm.S'.k6P 0) (cm.S'.k6P β),cm.data.lst] at hnn
     have:=cm.data.ltc β (cm.lcM β hβ);omega
    exact⟨by change S.toProjModel.k6H D'.1;rw[←hEq_DD'];exact D.2,hneE⟩
   obtain⟨α,p,hp,hp_bot,hp_nmax,hD'_O⟩:=D'.2
   have:p.IsPrime:=hp
   by_cases hα0:α=0
   · subst hα0
     by_cases hex_γ:∃γ:Fin (cm.S'.k7N+1),γ≠0 ∧
       (⟨cm.S'.coords γ/cm.S'.coords 0,cm.S'.k7X γ 0⟩:cm.S'.k6K 0)∉p
     · obtain⟨γ,hγ0,hγ_notp⟩:=hex_γ
       have hglue:=cm.S'.k7C 0 γ p hγ_notp
       have hAγ_le:cm.S'.k6K γ≤D'.1:=hD'_O.symm ▸ hglue.1
       let pγ:Ideal (cm.S'.k6K γ):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hAγ_le).toRingHom
       have hpγ_prime:pγ.IsPrime:=Ideal.IsPrime.comap _
       have hD'_locγ:D'.1=k7A (cm.S'.k6K γ) pγ:=(D'.k7a γ hAγ_le).2.2.2
       have hex_β:∃β∈cm.luX,
         (⟨cm.S'.coords β/cm.S'.coords γ,cm.S'.k7X β γ⟩:cm.S'.k6K γ)∉pγ:=by
        by_contra hall;push Not at hall
        have htop_le:(⊤ : Ideal (cm.S'.k6K γ))≤pγ:=by
         rw[←luY cm hγ0,Ideal.span_le]
         rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
        exact hpγ_prime.ne_top (top_unique htop_le)
       obtain⟨β,hβ,hβ_notp⟩:=hex_β
       have hglue2:=cm.S'.k7C γ β pγ hβ_notp
       exact hfrom_prod β hβ (hD'_locγ.symm ▸ hglue2.1)
     · push Not at hex_γ
       exfalso
       let m0:Ideal (cm.S'.k6K 0):=
        Ideal.span { z:cm.S'.k6K 0 | ∃(γ:Fin (cm.S'.k7N+1)),γ≠0∧z.1=cm.S'.coords γ/cm.S'.coords 0 }
       have hm0_le_p:m0≤p:=by
        rw[Ideal.span_le];rintro z ⟨γ,hγ0,hz⟩
        exact(show z=⟨cm.S'.coords γ/cm.S'.coords 0,cm.S'.k7X γ 0⟩ from Subtype.ext hz) ▸ hex_γ γ hγ0
       have ltn:m0.IsMaximal:=by
        have hquot_C:∀z:cm.S'.k6K 0, ∃c:C,z-algebraMap C _ c∈m0:=fun z=>by
         refine Algebra.adjoin_induction (p:=fun w hw=> ∃c:C,(⟨w,hw⟩:cm.S'.k6K 0)-algebraMap C _ c∈m0) ?_ ?_ ?_ ?_ z.2
         · rintro _ ⟨γ,rfl⟩
           by_cases hγ0:γ=0
           · subst hγ0;refine⟨1, ?_⟩
             have h0eq:(⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.k6K 0) -
               algebraMap C (cm.S'.k6K 0) 1=0:=
              Subtype.ext (by simp[div_self (cm.S'.k6P 0)])
             change (⟨cm.S'.coords 0/cm.S'.coords 0,Algebra.subset_adjoin ⟨0,rfl⟩⟩:cm.S'.k6K 0) -
              algebraMap C (cm.S'.k6K 0) 1∈m0
             rw[h0eq];exact m0.zero_mem
           · exact⟨0,by rw[map_zero,sub_zero];exact Ideal.subset_span ⟨γ,hγ0,rfl⟩⟩
         · intro c;exact⟨c,by rw[show(⟨algebraMap C K c,_⟩:cm.S'.k6K 0)=algebraMap C _ c from rfl,sub_self];exact m0.zero_mem⟩
         · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
           refine⟨ca+cb, ?_⟩
           have heq:(⟨a+b,(cm.S'.k6K 0).add_mem ha hb⟩:cm.S'.k6K 0)-algebraMap C _ (ca+cb) =
             (⟨a,ha⟩-algebraMap C _ ca)+(⟨b,hb⟩-algebraMap C _ cb):=Subtype.ext (by simp[map_add];ring)
           rw[heq];exact m0.add_mem hca hcb
         · rintro a b ha hb ⟨ca,hca⟩ ⟨cb,hcb⟩
           refine⟨ca*cb, ?_⟩
           have heq:(⟨a*b,(cm.S'.k6K 0).mul_mem ha hb⟩:cm.S'.k6K 0)-algebraMap C _ (ca*cb) =
             ⟨a,ha⟩*(⟨b,hb⟩-algebraMap C _ cb)+algebraMap C _ cb*(⟨a,ha⟩-algebraMap C _ ca):=
            Subtype.ext (by simp[map_mul];ring)
           rw[heq];exact m0.add_mem (m0.mul_mem_left _ hcb) (m0.mul_mem_left _ hca)
        have hm0_ne_top:m0≠ ⊤ := fun htop=>hp.ne_top (top_unique (htop ▸ hm0_le_p))
        rw[Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        refine⟨⟨0,1,fun h01=>hm0_ne_top (Ideal.eq_top_of_isUnit_mem m0
          (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h01.symm)) isUnit_one)⟩,
         fun a b=>mul_comm a b,fun {x} hx0=> ?_⟩
        obtain⟨z,rfl⟩:=Ideal.Quotient.mk_surjective x
        obtain⟨c,hc⟩:=hquot_C z
        have hzx:Ideal.Quotient.mk m0 z=Ideal.Quotient.mk m0 (algebraMap C _ c):=Ideal.Quotient.eq.mpr hc
        have hc0:c≠0:=fun h0=>hx0 (by rw[hzx,h0,map_zero,map_zero])
        refine⟨Ideal.Quotient.mk m0 (algebraMap C _ c⁻¹), ?_⟩
        rw[hzx, ←map_mul, ←map_mul,mul_inv_cancel₀ hc0,map_one,map_one]
       exact hp_nmax (ltn.eq_of_le hp.ne_top hm0_le_p ▸ ltn)
   ·
    have hex_β:∃β∈cm.luX,
      (⟨cm.S'.coords β/cm.S'.coords α,cm.S'.k7X β α⟩:cm.S'.k6K α)∉p:=by
     by_contra hall;push Not at hall
     have htop_le:(⊤ : Ideal (cm.S'.k6K α))≤p:=by
      rw[←luY cm hα0,Ideal.span_le]
      rintro _ ⟨β,hβ,rfl⟩;exact hall β hβ
     exact hp.ne_top (top_unique htop_le)
    obtain⟨β,hβ,hβ_notp⟩:=hex_β
    have hglue:=cm.S'.k7C α β p hβ_notp
    exact hfrom_prod β hβ (hD'_O.symm ▸ hglue.1)
 ·
  rintro ⟨hO,hneE⟩
  let D:S.toProjModel.gfg:=⟨O,hO⟩
  have:IsLocalRing D.1:=ProjModel.gfg.instIsLocalRing D
  have hD_neE:D≠E:=fun hEq=>hneE (congr_arg Subtype.val hEq)
  obtain⟨β,hβ,hAβ_le⟩:=cm.luw D hD_neE
  obtain⟨r,hAr_le⟩:=cm.luv β hβ
  have hAr_D:S.k6K r≤D.1:=le_trans hAr_le hAβ_le
  let p':Ideal (cm.S'.k6K β):=(maximalIdeal D.1).comap (Subalgebra.inclusion hAβ_le).toRingHom
  have hp'_prime:p'.IsPrime:=Ideal.IsPrime.comap _
  have hD_loc_r:=(D.k7a r hAr_D).2.2.2
  have hD_loc_β:D.1=k7A (cm.S'.k6K β) p':=by
   apply le_antisymm
   · rw[hD_loc_r]
     rintro x ⟨a,s,hs,rfl⟩
     exact⟨⟨a.1,hAr_le a.2⟩,⟨s.1,hAr_le s.2⟩,hs,rfl⟩
   · rintro x ⟨a,s,hs,rfl⟩
     have hsu:IsUnit (⟨s.1,hAβ_le s.2⟩:D.1):=IsLocalRing.notMem_maximalIdeal.mp hs
     rw[div_eq_mul_inv];exact D.1.mul_mem (hAβ_le a.2) (luP (hAβ_le s.2) hsu)
  have hp'_ne_bot:p'≠ ⊥ := fun hbot=>by
   have:IsDiscreteValuationRing D.1:=k6J.gfg.instIsDiscreteValuationRing S D
   obtain⟨ϖ,hϖ⟩:=IsDiscreteValuationRing.exists_irreducible D.1
   have:IsFractionRing (cm.S'.k6K β) K:=cm.S'.k6M β
   obtain⟨⟨a,s⟩,has⟩:=IsLocalization.surj (nonZeroDivisors (cm.S'.k6K β)) ϖ.1
   have ha_p':a∈p':=by
    change (⟨a.1,hAβ_le a.2⟩:D.1)∈maximalIdeal D.1
    have hprod:(⟨a.1,hAβ_le a.2⟩:D.1)=ϖ*⟨s.1.1,hAβ_le s.1.2⟩:=Subtype.ext has.symm
    rw[hprod];exact(maximalIdeal D.1).mul_mem_right _ ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
   rw[hbot,Ideal.mem_bot] at ha_p'
   exact hϖ.ne_zero (Subtype.ext ((mul_eq_zero.mp (has.trans (congr_arg Subtype.val ha_p'))).resolve_right
    (Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero s.2))))
  have hp'_nmax:¬ p'.IsMaximal:=fun hmax=>by
   have:Algebra.FiniteType C (cm.S'.k6K β):=cm.S'.k6L β
   have:IsLocalRing (k7A (cm.S'.k6K β) p'):=k7G _ p'
   have hsurj:=(ProjModel.k7v (cm.S'.k6K β) p').mp hmax
   have:Algebra.FiniteType C (S.k6K r):=S.k6L r
   have hp_r:=D.k7a r hAr_D
   have hp_r_prime:((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom).IsPrime:=hp_r.1
   have:IsLocalRing (k7A (S.k6K r) ((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom)):=
    k7G _ _
   apply hp_r.2.2.1
   rw[ProjModel.k7v (S.k6K r) _]
   let e1:k7A (cm.S'.k6K β) p' ≃ₐ[C]
     k7A (S.k6K r) ((maximalIdeal D.1).comap (Subalgebra.inclusion hAr_D).toRingHom):=
    Subalgebra.equivOfEq _ _ (hD_loc_β.symm.trans hD_loc_r)
   let eRes:=IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv
   intro y
   obtain⟨c,hc⟩:=hsurj (eRes.symm y)
   refine⟨c, ?_⟩
   have h1:eRes (algebraMap C (ResidueField (k7A (cm.S'.k6K β) p')) c)=y:=by
    rw[hc,eRes.apply_symm_apply]
   have h2:eRes (algebraMap C (ResidueField (k7A (cm.S'.k6K β) p')) c) =
     algebraMap C _ c:=by
    change IsLocalRing.ResidueField.mapEquiv e1.toRingEquiv (IsLocalRing.residue _ (algebraMap C _ c))=_
    rw[IsLocalRing.ResidueField.mapEquiv_apply,IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue _ (e1 (algebraMap C _ c))=_
    rw[e1.commutes];rfl
   exact h2.symm.trans h1
  exact⟨β,p',hp'_prime,hp'_ne_bot,hp'_nmax,hD_loc_β⟩
private lemma lui
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E)
  (D':(luf cm).toProjModel.gfg):
  gfB (luf cm) D' =
   gfB S ⟨D'.1,((luW cm D'.1).mp D'.2).1⟩:=by
 let S':=luf cm
 let D:S.toProjModel.gfg:=⟨D'.1,((luW cm D'.1).mp D'.2).1⟩
 have hD_neE:D≠E:=fun hEq=>((luW cm D'.1).mp D'.2).2 (congr_arg Subtype.val hEq)
 obtain⟨Q,hQD,hQ_notE⟩:=lrV S hD_neE
 have hQ_S':S'.toProjModel.k6F Q.1:=(lue cm).2 Q hQ_notE
 let Q':S'.toProjModel.k6E:=⟨Q.1,hQ_S'⟩
 have hQ'D':Q'.k7O D':=hQD
 obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=Q.1)
 have hcan':k1G S' D'= -S'.k7P D' (jac (C:=C) u.1 v.1):=
  lbo S' hQ'D' hmax
 have hcan:k1G S D= -S.k7P D (jac (C:=C) u.1 v.1):=
  lbo S hQD hmax
 have hord_eq:∀f:K,S'.k7P D' f=S.k7P D f:=fun f=>rfl
 change gfB S' D'=gfB S D
 rw[liJ,liJ,hcan',hcan,lct,lct,
  lcv,lcv,hord_eq,hord_eq,hord_eq]
private lemma luV
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S:k6J C K}{E:S.toProjModel.gfg}
  (cm:lt8 S E){f:K}(hf0:f≠0)
  (hno:lgd S f)
  (hinter0:inter S (lgV S f) (Finsupp.single E 1)=0):
  lgd (luf cm) f:=by
 let ctx:=ltt cm.data
 intro P'
 rcases (lue cm).1 P' with hEq | ⟨Q,_,hEq⟩
 · rw[hEq]
   have hmem_of_E:∀{g:K},g≠0→0≤S.k7P E g →
     inter S (lgV S g) (Finsupp.single E 1)=0→ g∈ctx.lsj:=fun {g} hg0 hgE hg0_int=>by
    refine lt6 ctx fun D' hD'E ⟨P,hPD',hPE⟩=> ?_
    have hpgE:lgV S g E=0:=by rw[lgZ S g E];omega
    have hexp:inter S (lgV S g) (Finsupp.single E 1) =
      ∑D''∈(lgV S g).support,lgV S g D''*inter S (Finsupp.single D'' 1) (Finsupp.single E 1):=by
     conv_lhs=>arg 1;rw[←Finsupp.sum_single (lgV S g)]
     rw[Finsupp.sum,map_sum,LinearMap.sum_apply]
     refine Finset.sum_congr rfl fun D'' _=> ?_
     rw[show Finsupp.single D'' (lgV S g D'')=lgV S g D''•Finsupp.single D'' (1:ℤ) from by
      rw[Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,LinearMap.smul_apply,smul_eq_mul]
    have hterm_nn:∀D''∈(lgV S g).support,
      0≤lgV S g D''*inter S (Finsupp.single D'' 1) (Finsupp.single E 1):=fun D'' hD''=>by
     have hne:D''≠E:=fun hEq=>(Finsupp.mem_support_iff.mp hD'') (hEq ▸ hpgE)
     rw[laE S D'' E,one_mul,one_mul,la8 S hne,lgZ S g D'']
     exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    by_contra hlt;push Not at hlt
    have hD'_mem:D'∈(lgV S g).support:=
     Finsupp.mem_support_iff.mpr (by rw[lgZ S g D'];omega)
    have hD'_inter_pos:1≤ inter S (Finsupp.single D' 1) (Finsupp.single E 1):=by
     rw[laE S D' E,one_mul,one_mul,la8 S hD'E]
     have hloc:=(laR S P hD'E).mpr ⟨hPD',hPE⟩
     have hle_sum:laJ S P D' E≤la1 S D' E:=by
      unfold la1;rw[dite_eq_right hD'E]
      exact Finset.single_le_sum (f:=fun Q=>laJ S Q D' E) (fun _ _=>Nat.zero_le _)
       ((lap S hD'E).mem_toFinset.mpr ⟨hPD',hPE⟩)
     exact_mod_cast le_trans hloc hle_sum
    have hterm_pos:1≤lgV S g D'*inter S (Finsupp.single D' 1) (Finsupp.single E 1):=
     one_le_mul_of_one_le_of_one_le (by rw[lgZ S g D'];omega) hD'_inter_pos
    have hsum_ge:=Finset.single_le_sum hterm_nn hD'_mem
    linarith
   by_cases hEf:0≤S.k7P E f
   · exact Or.inl (hmem_of_E hf0 hEf hinter0)
   · right
     have hEf_inv:0≤S.k7P E f⁻¹:=by rw[lcj];omega
     have hlin_inv:lgV S f⁻¹=lgV S f+S.k3D f:=by
      ext D'
      rw[Finsupp.add_apply,lgZ S f⁻¹ D',lgZ S f D',
       S.k3E hf0,lcj]
      omega
     have hinter_inv:inter S (lgV S f⁻¹) (Finsupp.single E 1)=0:=by
      rw[hlin_inv,map_add,LinearMap.add_apply,hinter0,laz S f,add_zero]
     exact hmem_of_E (inv_ne_zero hf0) hEf_inv hinter_inv
 · rw[hEq];exact hno Q
def luj
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (S:k6J C K):ℕ:=
 ∑D∈(gfB S).support,(gfB S D).toNat
theorem lul
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (S:k6J C K)
  (hnoX:lgd S (algebraMap (k74 C) K (k74.X0 C)))
  (hnoZ:lgd S (algebraMap (k74 C) K (k74.z0 C)))
  (E:S.toProjModel.gfg)
  (hneg:inter S (gfB S) (Finsupp.single E 1)<0):
  ∃S':k6J C K,
   lgd S' (algebraMap (k74 C) K (k74.X0 C)) ∧
   lgd S' (algebraMap (k74 C) K (k74.z0 C)) ∧
   luj S'<luj S:=by
 obtain⟨hRE_pos,hE2,hKE,hAE,hBE,lsL⟩:=luU S E hneg
 let L:=IsLocalRing.ResidueField E.1
 obtain⟨ψ,hfin_L,hsep_L⟩:=lcD.lcK S E
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c =
   algebraMap (RatFunc C) L (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C (ge2.k1y C) c))
  rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_L
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_L
 have hg0:ge2.k2z C L=0:=by
  have hadj:=lcD.lcZ S E lsL
  rw[map_add,LinearMap.add_apply,hKE,hE2] at hadj
  change (-1:ℤ) + -1=2*(ge2.k2z C L:ℤ)-2 at hadj
  omega
 obtain⟨cm⟩:=lum S E lsL hE2 hg0
 let S':=luf cm
 have hXk0:algebraMap (k74 C) K (k74.X0 C)≠0:=
  (map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k78 C)
 have hzk0:algebraMap (k74 C) K (k74.z0 C)≠0:=
  (map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k8S C)
 have hnoX':lgd S' (algebraMap (k74 C) K (k74.X0 C)):=
  luV cm hXk0 hnoX (by rw[lgY S];exact hAE)
 have hnoZ':lgd S' (algebraMap (k74 C) K (k74.z0 C)):=
  luV cm hzk0 hnoZ (by rw[lg1 S];exact hBE)
 have hmeas_lt:luj S'<luj S:=by
  let emb:S'.toProjModel.gfg→ S.toProjModel.gfg:=
   fun D'=>⟨D'.1,((luW cm D'.1).mp D'.2).1⟩
  have hemb_inj:Function.Injective emb:=fun _ _ h=>
   Subtype.ext (congr_arg (fun D:S.toProjModel.gfg=>D.1) h)
  have hsum_eq:luj S' =
    ∑D∈((gfB S).support).erase E,(gfB S D).toNat:=by
   unfold luj
   refine Finset.sum_bij (fun D' _=>emb D') ?_ (fun _ _ _ _ h=>hemb_inj h) ?_ ?_
   · intro D' hD'
     have hneE:emb D'≠E:=fun hEq=>((luW cm D'.1).mp D'.2).2 (congr_arg Subtype.val hEq)
     refine Finset.mem_erase.mpr ⟨hneE,Finsupp.mem_support_iff.mpr ?_⟩
     rw[←lui cm D']
     exact Finsupp.mem_support_iff.mp hD'
   · intro D hD
     obtain⟨hneE,hD_supp⟩:=Finset.mem_erase.mp hD
     have hD_S':S'.toProjModel.k6H D.1:=
      (luW cm D.1).mpr ⟨D.2,fun hEq=>hneE (Subtype.ext hEq)⟩
     let D':S'.toProjModel.gfg:=⟨D.1,hD_S'⟩
     refine⟨D',Finsupp.mem_support_iff.mpr ?_,Subtype.ext rfl⟩
     rw[lui cm D']
     exact Finsupp.mem_support_iff.mp hD_supp
   · intro D' _;rw[lui cm D']
  have hE_supp:E∈(gfB S).support:=Finsupp.mem_support_iff.mpr (by omega)
  have hsplit:luj S =
    (gfB S E).toNat + ∑D∈((gfB S).support).erase E,(gfB S D).toNat:=by
   unfold luj
   exact(Finset.add_sum_erase _ _ hE_supp).symm
  have hE_nat:1≤(gfB S E).toNat:=by omega
  omega
 exact⟨S',hnoX',hnoZ',hmeas_lt⟩
end GlobalContraction
section MinimalResolution
theorem gfE
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C):
  ∃S:k6J C K,
   let A:=gf0 S
   let B:=gf1 S
   let R:=gfB S
   (0≤R) ∧
   (∀D:S.toProjModel.gfg,0≤ inter S R (Finsupp.single D 1)) ∧
   (inter S A A=0) ∧
   (inter S B B=0) ∧
   (inter S A B=(Module.finrank (k74 C) K:ℤ)) ∧
   (∀D:S.toProjModel.gfg,0≤ inter S A (Finsupp.single D 1)) ∧
   (∀D:S.toProjModel.gfg,0≤ inter S B (Finsupp.single D 1)) ∧
   (inter S R A =
    ge2.Divisor.deg (RatFunc C) (ge4 C K)
     (ge2.gfz (RatFunc C) (ge4 C K))) ∧
   (inter S R B =
    ge2.Divisor.deg (RatFunc C) (ge5 C K)
     (ge2.gfz (RatFunc C) (ge5 C K))) ∧
   lgd S (algebraMap (k74 C) K (k74.X0 C)) ∧
   lgd S (algebraMap (k74 C) K (k74.z0 C)):=by
 have k5r:∀(n:ℕ) (S:k6J C K),
   luj S≤n →
   lgd S (algebraMap (k74 C) K (k74.X0 C)) →
   lgd S (algebraMap (k74 C) K (k74.z0 C)) →
   ∃S_min:k6J C K,
    lgd S_min (algebraMap (k74 C) K (k74.X0 C)) ∧
    lgd S_min (algebraMap (k74 C) K (k74.z0 C)) ∧
    (∀D:S_min.toProjModel.gfg,0≤ inter S_min (gfB S_min) (Finsupp.single D 1)):=by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   intro S hle hnoX hnoZ
   by_cases hnef:∀D:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single D 1)
   · exact⟨S,hnoX,hnoZ,hnef⟩
   · push Not at hnef
     obtain⟨E,hneg⟩:=hnef
     obtain⟨S',hnoX',hnoZ',hlt⟩:=lul S hnoX hnoZ E hneg
     exact ih (luj S') (lt_of_lt_of_le hlt hle) S' le_rfl hnoX' hnoZ'
 obtain⟨S₀,_,_,_,_,_,_,_,_,hnoX₀,hnoZ₀⟩:=gfs.liU (C:=C) (K:=K) htame
 obtain⟨S,hnoX,hnoZ,hnef⟩:=k5r (luj S₀) S₀ le_rfl hnoX₀ hnoZ₀
 have hXk_nc:algebraMap (k74 C) K (k74.X0 C)∉Set.range (algebraMap C K):=liu
 have hzk_nc:algebraMap (k74 C) K (k74.z0 C)∉Set.range (algebraMap C K):=ljw
 have hXk0:algebraMap (k74 C) K (k74.X0 C)≠0:=fun h0=>hXk_nc ⟨0,by rw[map_zero,h0]⟩
 have hzk0:algebraMap (k74 C) K (k74.z0 C)≠0:=fun h0=>hzk_nc ⟨0,by rw[map_zero,h0]⟩
 refine⟨S,liP S,hnef, ?_, ?_,lja S hnoX, ?_, ?_,
  li7 S htame hnoX,li8 S htame hnoZ,hnoX,hnoZ⟩
 · rw[←lgY S];exact lgN S hXk0 hnoX
 · rw[←lg1 S];exact lgN S hzk0 hnoZ
 · intro D;rw[←lgY S];exact lgP S hXk_nc D
 · intro D;rw[←lg1 S];exact lgP S hzk_nc D
end MinimalResolution
end
end geW

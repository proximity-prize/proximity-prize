import ProximityPrize.SubmissionLower.LegacyPart059
import ProximityPrize.SubmissionLower.LegacyPart057
import ProximityPrize.SubmissionLower.LegacyPart062
import ProximityPrize.SubmissionLower.LegacyPart172
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace MobileSystem7000
set_option autoImplicit false
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 BranchContactCore7000
open LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
section SubspaceAvoidance
lemma exists_notMem_finset_subspaces_of_infinite
  {C V:Type*} [Field C][Infinite C][AddCommGroup V][Module C V]
  {ι:Type*}(s:Finset ι)(U:ι→ Submodule C V)
  (hproper:∀i∈s,U i≠ ⊤):
  ∃v:V, ∀i∈s,v∉U i:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨0,by simp⟩
 | @insert a s ha ih=>
  obtain⟨x,hx⟩:=ih (fun i hi=>hproper i (Finset.mem_insert_of_mem hi))
  have hUa:U a≠ ⊤ := hproper a (Finset.mem_insert_self a s)
  obtain⟨y,hy⟩:∃y:V,y∉U a:=by
   by_contra hall;push Not at hall
   exact hUa (eq_top_iff.mpr fun v _=>hall v)
  let bad:ι→ Set C:=fun i=>{t:C | x+t•y∈U i}
  have hsub:∀i∈insert a s,(bad i).Subsingleton:=by
   intro i hi t₁ ht₁ t₂ ht₂
   by_contra hne
   have hdiff:(t₁-t₂)•y∈U i:=by
    have heq:(t₁-t₂)•y=(x+t₁•y)-(x+t₂•y):=by
     rw[sub_smul];abel
    rw[heq];exact(U i).sub_mem ht₁ ht₂
   have hy_in:y∈U i:=by
    have h1:(t₁-t₂)⁻¹•((t₁-t₂)•y)∈U i:=(U i).smul_mem _ hdiff
    rwa[smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] at h1
   rcases Finset.mem_insert.mp hi with rfl | his
   · exact hy hy_in
   · have hx_in:x∈U i:=by
      have heq:x=(x+t₁•y)-t₁•y:=by abel
      rw[heq];exact(U i).sub_mem ht₁ ((U i).smul_mem t₁ hy_in)
     exact hx i his hx_in
  have hfin:(⋃ i∈(↑(insert a s):Set ι),bad i).Finite:=
   (insert a s).finite_toSet.biUnion fun i hi=>(hsub i hi).finite
  have hinf:(Set.univ \ ⋃ i∈(↑(insert a s):Set ι),bad i).Infinite:=
   Set.infinite_univ.sdiff hfin
  obtain⟨t, -,ht⟩:=hinf.nonempty
  refine⟨x+t•y,fun i hi hmem=>ht ?_⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr hi) hmem
end SubspaceAvoidance
section MobileLinearSystem
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def poleDivMobile(S:SmoothProjSurface C K)(S_fin:Finset K)(hne:S_fin.Nonempty):S.Div:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(S.principalDiv m).support)
  (fun W=>S_fin.sup' hne fun m=>max 0 (-S.ordVal W m))
  (fun W hW=>by
   by_contra hnot
   apply hW
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:W∉(S.principalDiv m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:S.principalDiv m W=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0
       have:S.ordVal W 0=0:=by
        unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd;simp
       rw[this,neg_zero,max_self]
     · rw[S.principalDiv_apply hm0] at h0
       rw[h0,neg_zero,max_self]
   · obtain⟨m,hm⟩:=hne
     exact le_trans (le_max_left 0 _) (Finset.le_sup' (fun m=>max 0 (-S.ordVal W m)) hm))
lemma poleDivMobile_apply(S:SmoothProjSurface C K)(S_fin:Finset K)(hne:S_fin.Nonempty)
  (W:S.toProjModel.PrimeDiv):
  poleDivMobile S S_fin hne W=S_fin.sup' hne fun m=>max 0 (-S.ordVal W m):=rfl
def IsMobileSystem(S:SmoothProjSurface C K)(S_fin:Finset K)(Dm:S.Div):Prop:=
 (1:K)∈S_fin ∧
 (∀m∈S_fin,m≠0∧0≤Dm+S.principalDiv m) ∧
 (∀W:S.toProjModel.PrimeDiv, ∃m∈S_fin,(Dm+S.principalDiv m) W=0)
lemma IsMobileSystem.nonneg{S:SmoothProjSurface C K}{S_fin:Finset K}{Dm:S.Div}
  (h:IsMobileSystem S S_fin Dm):0≤Dm:=by
 have h1:=(h.2.1 1 h.1).2
 have hp1:S.principalDiv 1=0:=by
  ext W;rw[S.principalDiv_apply one_ne_zero,Finsupp.zero_apply]
  exact SurfaceAtlas7000.dvrOrd_one W.1
 rwa[hp1,add_zero] at h1
lemma poleDivMobile_isMobile(S:SmoothProjSurface C K)(S_fin:Finset K)
  (h1:(1:K)∈S_fin)(h0:∀m∈S_fin,m≠0):
  IsMobileSystem S S_fin (poleDivMobile S S_fin ⟨1,h1⟩):=by
 have hne:S_fin.Nonempty:=⟨1,h1⟩
 refine⟨h1,fun m hm=>⟨h0 m hm,fun W=> ?_⟩,fun W=> ?_⟩
 · change (0:ℤ)≤poleDivMobile S S_fin hne W+S.principalDiv m W
   rw[poleDivMobile_apply,S.principalDiv_apply (h0 m hm)]
   have hle:max 0 (-S.ordVal W m)≤S_fin.sup' hne fun x=>max 0 (-S.ordVal W x):=
    Finset.le_sup' (fun x=>max 0 (-S.ordVal W x)) hm
   have:=le_max_right (0:ℤ) (-S.ordVal W m)
   omega
 · obtain⟨m,hm,hsup⟩:=Finset.exists_mem_eq_sup' hne (fun x=>max 0 (-S.ordVal W x))
   by_cases hpos:0≤ -S.ordVal W m
   · refine⟨m,hm, ?_⟩
     rw[Finsupp.add_apply,poleDivMobile_apply S S_fin ⟨1,h1⟩ W,S.principalDiv_apply (h0 m hm),hsup,
      max_eq_right hpos];ring
   · refine⟨1,h1, ?_⟩
     rw[Finsupp.add_apply,poleDivMobile_apply S S_fin ⟨1,h1⟩ W,S.principalDiv_apply one_ne_zero,
      show S.ordVal W 1=0 from SurfaceAtlas7000.dvrOrd_one W.1,add_zero,hsup,
      max_eq_left (by omega)]
theorem isMobileSystem_self_inter_nonneg(S:SmoothProjSurface C K)
  {S_fin:Finset K}{Dm:S.Div}(hmob:IsMobileSystem S S_fin Dm):
  0≤ inter S Dm Dm:=by
 have hD_nn:0≤Dm:=hmob.nonneg
 let ψ:(S_fin→ C) →ₗ[C] K:=
  { toFun:=fun c=> ∑m:S_fin,algebraMap C K (c m)*m.1
    map_add':=fun c₁ c₂=>by
     simp only[Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    map_smul':=fun a c=>by
     simp only[Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def,
      Finset.mul_sum,mul_assoc] }
 have hker_ψ:LinearMap.ker ψ≠ ⊤ := by
  intro htop
  let c₀:S_fin→ C:=Pi.single ⟨1,hmob.1⟩ 1
  have hmem:c₀∈LinearMap.ker ψ:=htop.symm ▸ Submodule.mem_top
  have hval:ψ c₀=1:=by
   dsimp only[ψ,LinearMap.coe_mk,AddHom.coe_mk,c₀]
   rw[Finset.sum_eq_single ⟨1,hmob.1⟩]
   · simp[Pi.single_eq_same]
   · intro b _ hne;simp[Pi.single_eq_of_ne hne]
   · intro h;exact absurd (Finset.mem_univ _) h
  rw[LinearMap.mem_ker,hval] at hmem
  exact one_ne_zero hmem
 let mW:S.toProjModel.PrimeDiv→K:=fun W=>(hmob.2.2 W).choose
 have hmW_mem:∀W,mW W∈S_fin:=fun W=>(hmob.2.2 W).choose_spec.1
 have hmW_ne0:∀W,mW W≠0:=fun W=>(hmob.2.1 (mW W) (hmW_mem W)).1
 have hmW_ord:∀W,Dm W+S.ordVal W (mW W)=0:=fun W=>by
  have h:=(hmob.2.2 W).choose_spec.2
  rwa[Finsupp.add_apply,S.principalDiv_apply (hmW_ne0 W)] at h
 have hratio_mem:∀(W:S.toProjModel.PrimeDiv) (m:S_fin),m.1/mW W∈W.1:=fun W m=>by
  have hm_ne0:m.1≠0:=(hmob.2.1 m.1 m.2).1
  have hnn:0≤Dm W+S.ordVal W m.1:=by
   have h:=div_nonneg_apply (hmob.2.1 m.1 m.2).2 W
   rwa[Finsupp.add_apply,S.principalDiv_apply hm_ne0] at h
  have hord_div:0≤S.ordVal W (m.1/mW W):=by
   have hsub:S.ordVal W (m.1/mW W)=S.ordVal W m.1-S.ordVal W (mW W):=by
    unfold SmoothProjSurface.ordVal
    rw[div_eq_mul_inv,SurfaceAtlas7000.dvrOrd_mul W.1 hm_ne0 (inv_ne_zero (hmW_ne0 W)),
     SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)];ring
   have:=hmW_ord W;omega
  exact(SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hm_ne0 (hmW_ne0 W))).mp hord_div
 let φ:∀W:S.toProjModel.PrimeDiv,(S_fin→ C) →ₗ[C] IsLocalRing.ResidueField W.1:=fun W=>
  { toFun:=fun c=> ∑m:S_fin,
     algebraMap C (IsLocalRing.ResidueField W.1) (c m) *
      IsLocalRing.residue W.1 ⟨m.1/mW W,hratio_mem W m⟩
    map_add':=fun c₁ c₂=>by
     simp only[Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    map_smul':=fun a c=>by
     simp only[Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def,
      Finset.mul_sum,mul_assoc] }
 have hker_φ:∀W,LinearMap.ker (φ W)≠ ⊤ := fun W htop=>by
  let cW:S_fin→ C:=Pi.single ⟨mW W,hmW_mem W⟩ 1
  have hmem:cW∈LinearMap.ker (φ W):=by rw[htop];trivial
  have hval:φ W cW=1:=by
   dsimp only[φ,LinearMap.coe_mk,AddHom.coe_mk,cW]
   rw[Finset.sum_eq_single ⟨mW W,hmW_mem W⟩]
   · simp only[Pi.single_eq_same,map_one,one_mul]
     have heq:(⟨mW W/mW W,hratio_mem W ⟨mW W,hmW_mem W⟩⟩:W.1)=1:=
      Subtype.ext (div_self (hmW_ne0 W))
     rw[heq,map_one]
   · intro b _ hne;simp[Pi.single_eq_of_ne hne]
   · intro h;exact absurd (Finset.mem_univ _) h
  rw[LinearMap.mem_ker,hval] at hmem
  exact one_ne_zero hmem
 let idxSet:Finset (Option S.toProjModel.PrimeDiv):=insert none (Dm.support.image some)
 let U:Option S.toProjModel.PrimeDiv→ Submodule C (S_fin→ C):=fun o=>
  match o with
  | none=>LinearMap.ker ψ
  | some W=>LinearMap.ker (φ W)
 have hprop:∀o∈idxSet,U o≠ ⊤ := fun o _=>by
  cases o with
  | none=>exact hker_ψ
  | some W=>exact hker_φ W
 obtain⟨c,hc⟩:=exists_notMem_finset_subspaces_of_infinite idxSet U hprop
 let f:K:=ψ c
 have hf0:f≠0:=fun h0=>hc none (Finset.mem_insert_self _ _) (by
  change ψ c=0;exact h0)
 have hfmW_mem:∀W:S.toProjModel.PrimeDiv,f/mW W∈W.1:=fun W=>by
  have heq:f/mW W= ∑m:S_fin,algebraMap C K (c m)*(m.1/mW W):=by
   dsimp only[f,ψ,LinearMap.coe_mk,AddHom.coe_mk]
   rw[div_eq_mul_inv,Finset.sum_mul]
   refine Finset.sum_congr rfl fun m _=>by rw[mul_assoc, ←div_eq_mul_inv]
  rw[heq]
  exact W.1.sum_mem fun m _=>W.1.mul_mem (W.1.algebraMap_mem (c m)) (hratio_mem W m)
 have hD'_nn:0≤Dm+S.principalDiv f:=fun W=>by
  change (0:ℤ)≤Dm W+S.principalDiv f W
  rw[S.principalDiv_apply hf0]
  have hord_nn:0≤S.ordVal W (f/mW W):=
   (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mpr (hfmW_mem W)
  have hsub:S.ordVal W (f/mW W)=S.ordVal W f-S.ordVal W (mW W):=by
   unfold SmoothProjSurface.ordVal
   rw[div_eq_mul_inv,SurfaceAtlas7000.dvrOrd_mul W.1 hf0 (inv_ne_zero (hmW_ne0 W)),
    SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)];ring
  have:=hmW_ord W;omega
 have hdisj:∀W∈Dm.support,(Dm+S.principalDiv f) W=0:=fun W hW=>by
  have hφ_ne0:φ W c≠0:=fun h0=>
   hc (some W) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hW)) (by
    change φ W c=0;exact h0)
  have hres_eq:IsLocalRing.residue W.1 ⟨f/mW W,hfmW_mem W⟩=φ W c:=by
   have heq:(⟨f/mW W,hfmW_mem W⟩:W.1) =
     ∑m:S_fin,algebraMap C W.1 (c m)*⟨m.1/mW W,hratio_mem W m⟩:=by
    apply Subtype.ext
    change f/mW W=W.1.val (∑m:S_fin,algebraMap C W.1 (c m)*⟨m.1/mW W,hratio_mem W m⟩)
    rw[map_sum]
    dsimp only[f,ψ,LinearMap.coe_mk,AddHom.coe_mk]
    rw[div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _=>by
     change algebraMap C K (c m)*m.1*(mW W)⁻¹=algebraMap C K (c m)*(m.1/mW W)
     rw[mul_assoc, ←div_eq_mul_inv]
   rw[heq,map_sum]
   refine Finset.sum_congr rfl fun m _=>by
    rw[map_mul];rfl
  have hnot_m:(⟨f/mW W,hfmW_mem W⟩:W.1)∉maximalIdeal W.1:=fun hm=>
   hφ_ne0 (by rw[←hres_eq];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hord0:S.ordVal W (f/mW W)=0:=by
   have hnn:0≤S.ordVal W (f/mW W):=
    (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mpr (hfmW_mem W)
   by_contra hne0
   have hpos:0<S.ordVal W (f/mW W):=by omega
   exact hnot_m ((SurfaceAtlas7000.dvrOrd_pos_iff W.1 (div_ne_zero hf0 (hmW_ne0 W))).mp hpos).2
  have hsub:S.ordVal W (f/mW W)=S.ordVal W f-S.ordVal W (mW W):=by
   unfold SmoothProjSurface.ordVal
   rw[div_eq_mul_inv,SurfaceAtlas7000.dvrOrd_mul W.1 hf0 (inv_ne_zero (hmW_ne0 W)),
    SurfaceAtlas7000.dvrOrd_inv W.1 (mW W)];ring
  rw[Finsupp.add_apply,S.principalDiv_apply hf0]
  have:=hmW_ord W;omega
 have heq:inter S Dm Dm=inter S Dm (Dm+S.principalDiv f):=by
  rw[map_add,inter_principalDiv_right S Dm f,add_zero]
 rw[heq]
 exact inter_nonneg_of_effective_disjoint hD_nn hD'_nn (Finset.disjoint_left.mpr fun W hW1 hW2=>
  (Finsupp.mem_support_iff.mp hW2) (hdisj W hW1))
end MobileLinearSystem
section BasepointResolution
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def divMultAt(S:SmoothProjSurface C K)(Q:S.toProjModel.ClosedPt)(E:S.Div):ℕ:=
 ∑W∈E.support,(E W).toNat*multAt Q.1 (localEq S Q W)
lemma pullbackDiv_excDiv_apply(S:SmoothProjSurface C K)(Q:S.toProjModel.ClosedPt)
  {E:S.Div}(hE:0≤E):
  pullbackDiv (blowupPoint S Q) S E (excDiv S Q)=(divMultAt S Q E:ℤ):=by
 let S':=blowupPoint S Q
 conv_lhs=>rw[←Finsupp.sum_single E]
 rw[Finsupp.sum,map_sum,div_finset_sum_apply]
 unfold divMultAt;rw[Nat.cast_sum]
 refine Finset.sum_congr rfl fun W hW=> ?_
 have hEW_nn:0≤E W:=div_nonneg_apply hE W
 rw[show Finsupp.single W (E W)=(E W)•Finsupp.single W 1 by
    rw[Finsupp.smul_single,smul_eq_mul,mul_one],
  map_smul,blowupPoint_pullback_prime S Q W,Finsupp.smul_apply,Finsupp.add_apply,
  Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W).symm,zero_add,
  Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,mul_one,
  Nat.cast_mul,Int.toNat_of_nonneg hEW_nn]
lemma divMultAt_eq_zero_iff(S:SmoothProjSurface C K)(Q:S.toProjModel.ClosedPt)
  {E:S.Div}(hE:0≤E):
  divMultAt S Q E=0↔ ∀W:S.toProjModel.PrimeDiv,Q.onDiv W→E W=0:=by
 unfold divMultAt
 rw[Finset.sum_eq_zero_iff]
 constructor
 · intro h W hQW
   by_contra hne0
   have hW_supp:W∈E.support:=Finsupp.mem_support_iff.mpr hne0
   have hEW_pos:0<(E W).toNat:=by
    have hnn:=div_nonneg_apply hE W;omega
   have hloc_m:localEq S Q W∈maximalIdeal Q.1:=
    IsLocalRing.le_maximalIdeal
     (localEq_span_of_onDiv S Q W hQW ▸ (primeDiv_comap_height_one S Q W hQW).1).ne_top
     (Ideal.subset_span rfl)
   have hm_pos:0< multAt Q.1 (localEq S Q W):=
    (multAt_pos_iff_mem_maximalIdeal (localEq_ne_zero S Q W)).mpr hloc_m
   have h0:=h W hW_supp
   have:=Nat.mul_pos hEW_pos hm_pos
   omega
 · intro h W hW
   by_cases hQW:Q.onDiv W
   · exact absurd (h W hQW) (Finsupp.mem_support_iff.mp hW)
   · rw[localEq_of_not_onDiv S Q W hQW,
      (multAt_eq_zero_iff_isUnit (one_ne_zero)).mpr isUnit_one,mul_zero]
def IsBasePtFree(S:SmoothProjSurface C K)(S_fin:Finset K)(Dm:S.Div):Prop:=
 ∀Q:S.toProjModel.ClosedPt, ∃m∈S_fin,divMultAt S Q (Dm+S.principalDiv m)=0
lemma pullbackDiv_strictTransform_apply(S:SmoothProjSurface C K)(Q:S.toProjModel.ClosedPt)
  (E:S.Div)(W:S.toProjModel.PrimeDiv):
  pullbackDiv (blowupPoint S Q) S E
   (strictTransform (blowupPoint S Q) S (blowupPoint_dominates S Q) W)=E W:=by
 let S':=blowupPoint S Q
 let hdom:=blowupPoint_dominates S Q
 let stW:=strictTransform S' S hdom W
 conv_lhs=>rw[←Finsupp.sum_single E]
 rw[Finsupp.sum,map_sum,div_finset_sum_apply]
 have hterm:∀U∈E.support,
   pullbackDiv S' S (Finsupp.single U (E U)) stW=if U=W then E W else 0:=fun U _=>by
  rw[show Finsupp.single U (E U)=(E U)•Finsupp.single U 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,blowupPoint_pullback_prime S Q U,Finsupp.smul_apply,Finsupp.add_apply,
   Finsupp.smul_apply,Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W),
   smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  by_cases hUW:U=W
  · subst hUW;rw[ite_eq_left rfl,Finsupp.single_eq_same,mul_one]
  · rw[ite_eq_right hUW,
     Finsupp.single_eq_of_ne (fun h=>hUW (strictTransform_injective S' S hdom h.symm)),
     mul_zero]
 rw[Finset.sum_congr rfl hterm,Finset.sum_ite_eq']
 split_ifs with hW
 · rfl
 · exact(Finsupp.notMem_support_iff.mp hW).symm
lemma mobile_blowup_step(S:SmoothProjSurface C K)(S_fin:Finset K)(Dm:S.Div)
  (hmob:IsMobileSystem S S_fin Dm)
  (Q:S.toProjModel.ClosedPt)
  (hbase:∀m∈S_fin,1≤divMultAt S Q (Dm+S.principalDiv m)):
  let S':=blowupPoint S Q
  let hdom:=blowupPoint_dominates S Q
  let bQ:ℕ:=S_fin.inf' ⟨1,hmob.1⟩ fun m=>divMultAt S Q (Dm+S.principalDiv m)
  let Dm':S'.Div:=pullbackDiv S' S Dm-(bQ:ℤ)•Finsupp.single (excDiv S Q) 1
  1≤bQ ∧
  IsMobileSystem S' S_fin Dm' ∧
  inter S' Dm' Dm'=inter S Dm Dm-(bQ:ℤ)^2 ∧
  (∀C₀:S.toProjModel.PrimeDiv,
   inter S Dm (Finsupp.single C₀ 1) =
    inter S' Dm' (Finsupp.single (strictTransform S' S hdom C₀) 1) +
    (bQ:ℤ)*(multAt Q.1 (localEq S Q C₀):ℤ)):=by
 dsimp only
 let S':=blowupPoint S Q
 let hdom:=blowupPoint_dominates S Q
 let E:=excDiv S Q
 let hne:S_fin.Nonempty:=⟨1,hmob.1⟩
 let bQ:ℕ:=S_fin.inf' hne fun m=>divMultAt S Q (Dm+S.principalDiv m)
 let Dm':S'.Div:=pullbackDiv S' S Dm-(bQ:ℤ)•Finsupp.single E 1
 have hbQ_ge1:1≤bQ:=(Finset.le_inf'_iff hne _).mpr hbase
 obtain⟨m₀,hm₀_mem,hm₀_eq⟩:=
  Finset.exists_mem_eq_inf' hne fun m=>divMultAt S Q (Dm+S.principalDiv m)
 have hmob':IsMobileSystem S' S_fin Dm':=by
  refine⟨hmob.1,fun m hm=>⟨(hmob.2.1 m hm).1,fun W'=> ?_⟩,fun W'=> ?_⟩
  · change (0:ℤ)≤(Dm'+S'.principalDiv m) W'
    have hdiv_eq:Dm'+S'.principalDiv m =
      pullbackDiv S' S (Dm+S.principalDiv m)-(bQ:ℤ)•Finsupp.single E 1:=by
     dsimp only[Dm']
     rw[map_add,pullbackDiv_principalDiv S' S m];abel
    rw[hdiv_eq,Finsupp.sub_apply,Finsupp.smul_apply]
    by_cases hWE:W'=E
    · subst hWE
      rw[Finsupp.single_eq_same,smul_eq_mul,mul_one,
       pullbackDiv_excDiv_apply S Q (hmob.2.1 m hm).2]
      have hle:bQ≤divMultAt S Q (Dm+S.principalDiv m):=
       Finset.inf'_le (fun x=>divMultAt S Q (Dm+S.principalDiv x)) hm
      omega
    · rw[Finsupp.single_eq_of_ne hWE,smul_eq_mul,mul_zero,sub_zero]
      obtain⟨W,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S Q hWE
      rw[pullbackDiv_strictTransform_apply S Q (Dm+S.principalDiv m) W]
      exact div_nonneg_apply (hmob.2.1 m hm).2 W
  · by_cases hWE:W'=E
    · subst hWE
      refine⟨m₀,hm₀_mem, ?_⟩
      have hdiv_eq:Dm'+S'.principalDiv m₀ =
        pullbackDiv S' S (Dm+S.principalDiv m₀)-(bQ:ℤ)•Finsupp.single E 1:=by
       dsimp only[Dm']
       rw[map_add,pullbackDiv_principalDiv S' S m₀];abel
      rw[hdiv_eq,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
       smul_eq_mul,mul_one,pullbackDiv_excDiv_apply S Q (hmob.2.1 m₀ hm₀_mem).2, ←hm₀_eq,
       sub_self]
    · obtain⟨W,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S Q hWE
      obtain⟨m,hm,hm0⟩:=hmob.2.2 W
      refine⟨m,hm, ?_⟩
      have hdiv_eq:Dm'+S'.principalDiv m =
        pullbackDiv S' S (Dm+S.principalDiv m)-(bQ:ℤ)•Finsupp.single E 1:=by
       dsimp only[Dm']
       rw[map_add,pullbackDiv_principalDiv S' S m];abel
      rw[hdiv_eq,Finsupp.sub_apply,Finsupp.smul_apply,
       Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S Q W),smul_eq_mul,mul_zero,
       sub_zero,pullbackDiv_strictTransform_apply S Q (Dm+S.principalDiv m) W,hm0]
 have hself:inter S' Dm' Dm'=inter S Dm Dm-(bQ:ℤ)^2:=by
  dsimp only[Dm',S',E]
  simp only[map_sub,LinearMap.sub_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_pullback S Q Dm Dm,inter_pullback_excDiv S Q Dm,inter_excDiv_self S Q]
  rw[inter_comm (blowupPoint S Q) (Finsupp.single (excDiv S Q) 1) (pullbackDiv (blowupPoint S Q) S Dm),
   inter_pullback_excDiv S Q Dm]
  ring
 have hcurve:∀C₀:S.toProjModel.PrimeDiv,
   inter S Dm (Finsupp.single C₀ 1) =
    inter S' Dm' (Finsupp.single (strictTransform S' S hdom C₀) 1) +
    (bQ:ℤ)*(multAt Q.1 (localEq S Q C₀):ℤ):=fun C₀=>by
  have h1:inter S Dm (Finsupp.single C₀ 1) =
    inter S' (pullbackDiv S' S Dm) (pullbackDiv S' S (Finsupp.single C₀ 1)):=
   (inter_pullback S Q Dm (Finsupp.single C₀ 1)).symm
  rw[h1,blowupPoint_pullback_prime S Q C₀,map_add,map_zsmul,smul_eq_mul,
   inter_pullback_excDiv S Q Dm,mul_zero,add_zero]
  have h2:pullbackDiv S' S Dm=Dm'+(bQ:ℤ)•Finsupp.single E 1:=by
   dsimp only[Dm'];abel
  rw[h2,map_add,LinearMap.add_apply,map_zsmul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S' (Finsupp.single E 1),inter_strictTransform_excDiv S Q C₀]
 exact⟨hbQ_ge1,hmob',hself,hcurve⟩
end BasepointResolution
section BasepointFreeCurveBound
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma noBasePt_blowupPoint{S:SmoothProjSurface C K}{f:K}
  (hno:NoBasePt S f)(Q:S.toProjModel.ClosedPt):
  NoBasePt (blowupPoint S Q) f:=fun P'=>by
 have hle:=mapClosedPt_le (blowupPoint_dominates S Q) P'
 rcases hno (mapClosedPt (blowupPoint_dominates S Q) P') with hf | hfinv
 · exact Or.inl (hle hf)
 · exact Or.inr (hle hfinv)
omit [IsScalarTower C (K0Field C) K] in
lemma pullbackDiv_poleDivX_blowupPoint{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(Q:S.toProjModel.ClosedPt):
  pullbackDiv (blowupPoint S Q) S (poleDivX S)=poleDivX (blowupPoint S Q):=by
 let S':=blowupPoint S Q
 let hdom:=blowupPoint_dominates S Q
 let E:=excDiv S Q
 ext W'
 by_cases hWE:W'=E
 · subst hWE
   rw[pullbackDiv_excDiv_apply S Q (by
    rw[←poleDiv_X0_eq S];exact fun W=>by rw[poleDiv_apply];exact le_max_left 0 _)]
   rw[poleDivX_apply]
   rcases hnoX Q with hX | hXinv
   ·
    have hordE_nn:0≤S'.ordVal E (Xk C K):=
     (SurfaceAtlas7000.dvrOrd_nonneg_iff E.1 Xk_ne_zero).mpr ((excDiv_dominates_P S Q).1 hX)
    dsimp only[S',E,Xk] at hordE_nn ⊢
    rw[max_eq_left (by omega)]
    have h0:divMultAt S Q (poleDivX S)=0:=by
     rw[divMultAt_eq_zero_iff S Q (by
      rw[←poleDiv_X0_eq S];exact fun W=>by rw[poleDiv_apply];exact le_max_left 0 _)]
     intro W hQW
     rw[poleDivX_apply]
     have hordW_nn:0≤S.ordVal W (Xk C K):=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr (hQW hX)
     dsimp only[Xk] at hordW_nn
     exact max_eq_left (by omega)
    rw[h0,Nat.cast_zero]
   ·
    let xinv:Q.1:=⟨(Xk C K)⁻¹,hXinv⟩
    have hxinv0:xinv≠0:=fun h=>inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
    have hord_inv:S'.ordVal E xinv.1=(multAt Q.1 xinv:ℤ):=
     ordVal_excDiv_eq_multAt S Q hxinv0
    have hord_neg: -S'.ordVal E (Xk C K)=(multAt Q.1 xinv:ℤ):=by
     have h1:S'.ordVal E xinv.1= -S'.ordVal E (Xk C K):=
      SurfaceAtlas7000.dvrOrd_inv E.1 (Xk C K)
     linarith
    dsimp only[S',E,Xk] at hord_neg ⊢
    rw[hord_neg,max_eq_right (Nat.cast_nonneg _)]
    obtain⟨u,hu⟩:=eq_unit_mul_prod_localEq S Q hxinv0
    have hmult_eq:multAt Q.1 xinv=divMultAt S Q (poleDivX S):=by
     have hmult_prod:∀(s:Finset S.toProjModel.PrimeDiv) (f:S.toProjModel.PrimeDiv→ℕ),
       multAt Q.1 (∏W∈s,localEq S Q W^f W) =
        ∑W∈s,f W*multAt Q.1 (localEq S Q W):=by
      intro s f
      induction s using Finset.induction_on with
      | empty=>
       rw[Finset.prod_empty,Finset.sum_empty,
        (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]
      | @insert a s ha ih=>
       rw[Finset.prod_insert ha,Finset.sum_insert ha,
        multAt_mul S Q (pow_ne_zero _ (localEq_ne_zero S Q a))
         (Finset.prod_ne_zero_iff.mpr fun W _=>pow_ne_zero _ (localEq_ne_zero S Q W)),
        ih]
       congr 1
       induction (f a) with
       | zero=>
        rw[pow_zero,zero_mul,(multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]
       | succ k ihk=>
        rw[pow_succ,multAt_mul S Q (pow_ne_zero _ (localEq_ne_zero S Q a))
         (localEq_ne_zero S Q a),ihk];ring
     have hu_ne:(u:Q.1)≠0:=u.isUnit.ne_zero
     have hprod_ne:(∏W∈((S.principalDiv_finite_support
       (fun h0=>hxinv0 (Subtype.ext h0))).toFinset).filter (fun W=>Q.onDiv W),
       localEq S Q W^(S.ordVal W xinv.1).toNat)≠0:=
      Finset.prod_ne_zero_iff.mpr fun W _=>pow_ne_zero _ (localEq_ne_zero S Q W)
     rw[hu,multAt_mul S Q hu_ne hprod_ne,
      (multAt_eq_zero_iff_isUnit hu_ne).mpr u.isUnit,zero_add,hmult_prod]
     unfold divMultAt
     refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
     · intro W hW hnot
       have hQW:Q.onDiv W:=(Finset.mem_filter.mp hW).2
       have hne0:S.ordVal W xinv.1≠0:=
        (S.principalDiv_finite_support (fun h0=>hxinv0 (Subtype.ext h0))).mem_toFinset.mp
         (Finset.mem_filter.mp hW).1
       have hord_nn:0≤S.ordVal W xinv.1:=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinv)
       have hord_eq:S.ordVal W xinv.1= -S.ordVal W (Xk C K):=
        SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
       dsimp only[Xk] at hord_eq
       exfalso;apply hnot
       rw[Finsupp.mem_support_iff,poleDivX_apply];omega
     · intro W hW hnot
       by_cases hQW:Q.onDiv W
       · exfalso;apply hnot
         refine Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support
          (fun h0=>hxinv0 (Subtype.ext h0))).mem_toFinset.mpr ?_,hQW⟩
         change S.ordVal W xinv.1≠0
         have hord_eq:S.ordVal W xinv.1= -S.ordVal W (Xk C K):=
          SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
         have hne:=Finsupp.mem_support_iff.mp hW
         rw[poleDivX_apply] at hne;dsimp only[Xk] at hord_eq;omega
       · rw[localEq_of_not_onDiv S Q W hQW,
          (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one,mul_zero]
     · intro W hW1 _
       have hQW:Q.onDiv W:=(Finset.mem_filter.mp hW1).2
       have hord_nn:0≤S.ordVal W xinv.1:=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinv)
       have hord_eq:S.ordVal W xinv.1= -S.ordVal W (Xk C K):=
        SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
       dsimp only[Xk] at hord_eq
       rw[poleDivX_apply, ←hord_eq,max_eq_right hord_nn]
    rw[hmult_eq]
 · obtain⟨W,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S Q hWE
   rw[pullbackDiv_strictTransform_apply S Q (poleDivX S) W,poleDivX_apply,poleDivX_apply,
    ordVal_congr_subalg (strictTransform_val S' S hdom W)]
omit [IsScalarTower C (K0Field C) K] in
lemma isRatLiftGraph_strictTransform_blowupPoint{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(Q:S.toProjModel.ClosedPt)
  {z_i:C}{C_i:S.toProjModel.PrimeDiv}(hG:IsRatLiftGraph S z_i C_i):
  IsRatLiftGraph (blowupPoint S Q) z_i
   (strictTransform (blowupPoint S Q) S (blowupPoint_dominates S Q) C_i):=by
 let S':=blowupPoint S Q
 let hdom:=blowupPoint_dominates S Q
 refine⟨?_, ?_⟩
 · rw[ordVal_congr_subalg (strictTransform_val S' S hdom C_i)];exact hG.1
 · rw[←pullbackDiv_poleDivX_blowupPoint hnoX Q]
   have h1:=inter_pullback S Q (poleDivX S) (Finsupp.single C_i 1)
   rw[blowupPoint_pullback_prime S Q C_i,map_add,map_zsmul,smul_eq_mul,
    inter_pullback_excDiv S Q (poleDivX S),mul_zero,add_zero] at h1
   rw[h1,hG.2]
lemma localInterLength_congr_mod{R:Type*} [CommRing R][IsSmoothLocal2D R]
  {a b u:R}(h:a-b∈Ideal.span ({u}:Set R)):
  localInterLength R a u=localInterLength R b u:=by
 unfold localInterLength
 have hspan:Ideal.span ({a,u}:Set R)=Ideal.span ({b,u}:Set R):=by
  apply le_antisymm
  · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    refine⟨?_,Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have ha:a=b+(a-b):=by ring
    rw[ha]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
     (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h)
  · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    refine⟨?_,Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    have hb:b=a-(a-b):=by ring
    rw[hb]
    exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _))
     (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h)
 rw[hspan]
lemma localInterLength_pow_left{R:Type*} [CommRing R][IsSmoothLocal2D R]
  {a u:R}(ha:a≠0)(hu:u≠0)
  (hcop:∀(q:Ideal R) [q.IsPrime],q.height=1→ ¬ (a∈q∧u∈q))(n:ℕ):
  localInterLength R (a^n) u=n*localInterLength R a u:=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  unfold localInterLength
  have htop:Ideal.span ({(1:R),u}:Set R)= ⊤ :=
   Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one
  rw[htop]
  have:Subsingleton (R ⧸ (⊤ : Ideal R)):=Ideal.Quotient.subsingleton_iff.mpr rfl
  rw[Module.length_eq_zero_iff.mpr inferInstance];rfl
 | succ k ih=>
  rw[pow_succ,localInterLength_mul_left (pow_ne_zero k ha) ha hu
   (fun q hqp hqh ⟨hpow,huq⟩=>hcop q hqh ⟨hqp.mem_of_pow_mem k hpow,huq⟩) hcop,ih]
  ring
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma poly_aeval_mem_of_mem{R:Subalgebra C K}{x:K}(hx:x∈R)(p:C[X]):
  Polynomial.aeval x p∈R:=by
 induction p using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add];exact R.add_mem hf hg
 | monomial n c=>
  rw[Polynomial.aeval_monomial]
  exact R.mul_mem (R.algebraMap_mem c) (R.pow_mem hx n)
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] in
lemma poly_rev_mem_of_inv_mem{R:Subalgebra C K}{x:K}(hx0:x≠0)
  (hxinv:x⁻¹∈R)(p:C[X])(d:ℕ)(hdeg:p.natDegree≤d):
  (x⁻¹)^d*Polynomial.aeval x p∈R:=by
 have heq:(x⁻¹)^d*Polynomial.aeval x p =
   ∑k∈Finset.range (d+1),algebraMap C K (p.coeff k)*(x⁻¹)^(d-k):=by
  rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk=> ?_
  have hkd:k≤d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw[Algebra.smul_def]
  calc (x⁻¹)^d*(algebraMap C K (p.coeff k)*x^k)
    = algebraMap C K (p.coeff k)*((x⁻¹)^d*x^k):=by ring
   _=algebraMap C K (p.coeff k)*(x⁻¹)^(d-k):=by
     congr 1
     have hd:d-k+k=d:=Nat.sub_add_cancel hkd
     conv_lhs=>rw[←hd,pow_add,mul_assoc, ←mul_pow,inv_mul_cancel₀ hx0,one_pow,mul_one]
 rw[heq]
 exact R.sum_mem fun k _=>R.mul_mem (R.algebraMap_mem _) (R.pow_mem hxinv _)
end BasepointFreeCurveBound
section FiberDegreeBridge
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
def poleDivMobileCurve(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty):CurveRR7000.Divisor F L:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(CurveRR7000.principalDiv F L m).support)
  (fun v=>S_fin.sup' hne fun m=>max 0 (-CurveRR7000.Place.ord F L v m))
  (fun v hv=>by
   by_contra hnot
   apply hv
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:v∉(CurveRR7000.principalDiv F L m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:CurveRR7000.principalDiv F L m v=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0
       have:CurveRR7000.Place.ord F L v 0=0:=by
        unfold CurveRR7000.Place.ord;simp
       rw[this,neg_zero,max_self]
     · rw[CurveRR7000.principalDiv_apply F L hm0] at h0
       rw[h0,neg_zero,max_self]
   · obtain⟨m,hm⟩:=hne
     exact le_trans (le_max_left 0 _)
      (Finset.le_sup' (fun m=>max 0 (-CurveRR7000.Place.ord F L v m)) hm))
lemma poleDivMobileCurve_apply(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty)(v:CurveRR7000.Place F L):
  poleDivMobileCurve F L S_fin hne v =
   S_fin.sup' hne fun m=>max 0 (-CurveRR7000.Place.ord F L v m):=rfl
end FiberDegreeBridge
end
end MobileSystem7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace CoreMode0Hodge7000
set_option autoImplicit false
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 MobileSystem7000
open scoped BigOperators Classical Polynomial
noncomputable section
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
section HodgeWrapper
theorem hodge_perp_comb_nonpos{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:0< inter S (poleDivX S) (poleDivZ S))
  (M:S.Div)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (w:ι→ℚ):
  let A:=poleDivX S
  let B:=poleDivZ S
  let d:ℚ:=(inter S A B:ℚ)
  let x:ℚ:=(inter S M B:ℚ)/d
  (inter S M M:ℚ)-2*(inter S M A:ℚ)*x +
   2 * ∑i∈I,w i*((inter S M (Finsupp.single (C_i i) 1):ℚ)-x) -
   ∑i∈I,(w i)^2*(inter S (differentDiv S) (Finsupp.single (C_i i) 1):ℚ)≤0:=by
 dsimp only
 let A:=poleDivX S
 let B:=poleDivZ S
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
  rw[inter_comm];exact ratLiftGraph_inter_B_eq_zero hnoZ (hG i.1 i.2)
 have hCC:∀i j:{k // k∈I},
   inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1) =
    if i=j then -(inter S (differentDiv S) (Finsupp.single (C_i i.1) 1)) else 0:=fun i j=>by
  by_cases hij:i=j
  · subst hij;rw[ite_eq_left rfl]
    have hadj:=(ratLiftGraph_adjunction hnoX hnoZ (hG i.1 i.2)).2
    linarith
  · rw[ite_eq_right hij]
    have hne_z:z i.1≠z j.1:=fun h=>hij (Subtype.ext (hz_inj i.2 j.2 h))
    exact(ratLiftGraph_disjoint hnoZ hne_z (hG i.1 i.2) (hG j.1 j.2)).2.2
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
 have hform:=P2CechHodge7000.hodge_perp_AB_form_nonpos S A B hAA hBB hAB coeff divs hperpA hperpB
 have hexp: ∑t:Idx, ∑s:Idx,coeff t*coeff s*(inter S (divs t) (divs s):ℚ) =
   (inter S M M:ℚ)-2*(inter S M A:ℚ)*x +
   2 * ∑i∈I,w i*((inter S M (Finsupp.single (C_i i) 1):ℚ)-x) -
   ∑i∈I,(w i)^2*(inter S (differentDiv S) (Finsupp.single (C_i i) 1):ℚ):=by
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
    (w i.1)^2*(inter S (differentDiv S) (Finsupp.single (C_i i.1) 1):ℚ):=fun i=>by
   rw[Fintype.sum_sum_type,Fin.sum_univ_three]
   dsimp only[coeff,divs]
   simp only[hCA,hCB,Int.cast_one,Int.cast_zero,mul_one,mul_zero,add_zero,
    inter_comm S (Finsupp.single (C_i i.1) 1) M]
   have hdiag: ∑j:{k // k∈I},w i.1*w j.1 *
     (inter S (Finsupp.single (C_i i.1) 1) (Finsupp.single (C_i j.1) 1):ℚ) =
     -(w i.1)^2*(inter S (differentDiv S) (Finsupp.single (C_i i.1) 1):ℚ):=by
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
    (inter S (differentDiv S) (Finsupp.single (C_i i.1) 1):ℚ) =
    ∑i∈I,(w i)^2*(inter S (differentDiv S) (Finsupp.single (C_i i) 1):ℚ):=by
   rw[←Finset.sum_attach I fun i=>(w i)^2*(inter S (differentDiv S) (Finsupp.single (C_i i) 1):ℚ)];rfl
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
lemma horiz_different_self_inter_bounds{S:SmoothProjSurface C K}
  (hnef:∀W:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single W 1)):
  let R:=differentDiv S
  let D:=redHorizDifferent S
  let E:=vertDifferent S
  (0≤ inter S R R) ∧
  (inter S D D≤ inter S R R) ∧
  (inter S R D≤ inter S R R) ∧
  (inter S D (poleDivX S)≤ inter S R (poleDivX S)-inter S E (poleDivX S)) ∧
  (inter S D (poleDivZ S)≤ inter S R (poleDivZ S)) ∧
  (0≤ inter S D (poleDivZ S)):=by
 dsimp only
 let R:=differentDiv S
 let R_h:=horizDifferent S
 let D:=redHorizDifferent S
 let E:=vertDifferent S
 have hR_nn:0≤R:=differentDiv_nonneg S
 have hE_nn:0≤E:=vertDifferent_nonneg S
 have hD_nn:0≤D:=redHorizDifferent_nonneg S
 have hRh_sub_D:0≤R_h-D:=fun W=>by
  change (0:ℤ)≤R_h W-D W
  have hle:D W≤R_h W:=redHorizDifferent_le_horizDifferent S W
  omega
 have hR_split:R=R_h+E:=differentDiv_eq_horiz_add_vert S
 have hnef_eff:∀F:S.Div,0≤F→0≤ inter S R F:=fun F hF=>by
  conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (div_nonneg_apply hF W) (hnef W)
 have hRR_nn:0≤ inter S R R:=hnef_eff R hR_nn
 have hRE_nn:0≤ inter S R E:=hnef_eff E hE_nn
 have hR_Rh_sub_D:0≤ inter S R (R_h-D):=hnef_eff (R_h-D) hRh_sub_D
 have hED_nn:0≤ inter S E D:=by
  refine inter_nonneg_of_effective_disjoint hE_nn hD_nn (Finset.disjoint_left.mpr fun W hWE hWD=> ?_)
  have hneE:=Finsupp.mem_support_iff.mp hWE
  rw[vertDifferent_apply] at hneE
  have hW_Rh:W∈R_h.support:=redHorizDifferent_support S ▸ hWD
  have hneRh:=Finsupp.mem_support_iff.mp hW_Rh
  rw[horizDifferent_apply] at hneRh
  have hBpos:0< inter S (poleDivZ S) (Finsupp.single W 1):=by
   by_contra hle;rw[ite_eq_right hle] at hneRh;exact hneRh rfl
  rw[ite_eq_right (not_not.mpr hBpos)] at hneE
  exact hneE rfl
 have hRD_Dj_nn:∀D_j∈D.support,0≤ inter S (R+D) (Finsupp.single D_j 1):=fun D_j hDj=>by
  have hDj_Rh:D_j∈R_h.support:=redHorizDifferent_support S ▸ hDj
  have hB_pos:0< inter S (poleDivZ S) (Finsupp.single D_j 1):=by
   have hne:=Finsupp.mem_support_iff.mp hDj_Rh
   rw[horizDifferent_apply] at hne
   by_contra hle;rw[ite_eq_right hle] at hne;exact hne rfl
  have hA_nn:0≤ inter S (poleDivX S) (Finsupp.single D_j 1):=by
   rw[←poleDiv_X0_eq S]
   exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range D_j
  have hadj_ge:(-2:ℤ)≤ inter S (canonicalDiv S+Finsupp.single D_j 1) (Finsupp.single D_j 1):=by
   obtain⟨ψ,hfin,hsep⟩:=SmoothAdjunction7000.exists_separating_curve_basis S D_j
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
   let:Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=
    ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp
     (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
   have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun _=>rfl
   have:IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField D_j.1):=
    IsScalarTower.of_algebraMap_eq fun c=>by
     change algebraMap C (IsLocalRing.ResidueField D_j.1) c =
      algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)
       (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C _ c))
     rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
      ←IsScalarTower.algebraMap_apply C (RatFunc C)]
   have:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin
   have:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep
   have hdef:=adjunctionDefect_nonneg S D_j
   unfold adjunctionDefect at hdef;omega
  have hDsub_nn:0≤D-Finsupp.single D_j 1:=fun W=>by
   change (0:ℤ)≤D W-Finsupp.single D_j 1 W
   by_cases hWD:W=D_j
   · subst hWD;rw[Finsupp.single_eq_same,redHorizDifferent_apply,ite_eq_left hDj_Rh,sub_self]
   · rw[Finsupp.single_eq_of_ne hWD,sub_zero];exact div_nonneg_apply hD_nn W
  have hDsub_inter:0≤ inter S (D-Finsupp.single D_j 1) (Finsupp.single D_j 1):=by
   refine inter_nonneg_of_effective_disjoint hDsub_nn (Finsupp.single_nonneg.mpr (by omega))
    (Finset.disjoint_right.mpr fun W hW=> ?_)
   have hEq:W=D_j:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
   subst hEq
   rw[Finsupp.notMem_support_iff,Finsupp.sub_apply,redHorizDifferent_apply,
    ite_eq_left hDj_Rh,Finsupp.single_eq_same,sub_self]
  have hsplit:R+D=(canonicalDiv S+Finsupp.single D_j 1) +
    (2:ℤ)•poleDivX S+(2:ℤ)•poleDivZ S+(D-Finsupp.single D_j 1):=by
   dsimp only[R];unfold differentDiv;abel
  rw[hsplit]
  simp only[map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only[map_add,LinearMap.add_apply] at hadj_ge
  linarith
 have hprod_nn:0≤ inter S (R+D) (R_h-D):=by
  conv_rhs=>rw[←Finsupp.sum_single (R_h-D)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W hW=> ?_
  have hW_D:W∈D.support:=by
   rw[redHorizDifferent_support S,Finsupp.mem_support_iff]
   intro h0
   have hne:=Finsupp.mem_support_iff.mp hW
   rw[Finsupp.sub_apply,h0,redHorizDifferent_apply,
    ite_eq_right (Finsupp.notMem_support_iff.mpr h0),sub_zero] at hne
   exact hne rfl
  rw[show Finsupp.single W ((R_h-D) W)=((R_h-D) W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (div_nonneg_apply hRh_sub_D W) (hRD_Dj_nn W hW_D)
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
 have hA_eff:∀F:S.Div,0≤F→0≤ inter S F (poleDivX S):=fun F hF=>by
  rw[inter_comm];conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (div_nonneg_apply hF W) ?_
  rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
 have hB_eff:∀F:S.Div,0≤F→0≤ inter S F (poleDivZ S):=fun F hF=>by
  rw[inter_comm];conv_rhs=>rw[←Finsupp.sum_single F]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (F W)=(F W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (div_nonneg_apply hF W) ?_
  rw[←poleDiv_z0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.zk_notMem_range W
 have hDA_le:inter S D (poleDivX S)≤ inter S R (poleDivX S)-inter S E (poleDivX S):=by
  have hnn:=hA_eff (R_h-D) hRh_sub_D
  have h1:inter S (R_h-D) (poleDivX S) =
    inter S R (poleDivX S)-inter S E (poleDivX S)-inter S D (poleDivX S):=by
   have hRh_eq:R_h=R-E:=by rw[hR_split];abel
   rw[hRh_eq];simp only[map_sub,LinearMap.sub_apply]
  linarith
 have hDB_le:inter S D (poleDivZ S)≤ inter S R (poleDivZ S):=by
  have hnn1:=hB_eff (R_h-D) hRh_sub_D
  have hnn2:=hB_eff E hE_nn
  have h1:inter S R (poleDivZ S)=inter S (R_h-D) (poleDivZ S) +
    inter S D (poleDivZ S)+inter S E (poleDivZ S):=by
   have hsplit2:R=(R_h-D)+D+E:=by rw[hR_split];abel
   rw[hsplit2];simp only[map_add,LinearMap.add_apply]
  linarith
 exact⟨hRR_nn,hDD_le,hRD_le,hDA_le,hDB_le,hB_eff D hD_nn⟩
end HodgeWrapper
end
end CoreMode0Hodge7000
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace CoreMode1Hodge7014
set_option autoImplicit false
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 BranchContact7000 MobileSystem7000
open CoreMode0Hodge7000 LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
section Case1SmallDifferent
lemma mode1_exc_control(t x:ℚ)(ht:1/2≤t)(hx0:0≤x)
  (hx:x≤(89/20:ℚ)*(129/500:ℚ)):
  2*t*x≤((69/20:ℚ)*t+max 0 (1-t)-x)^2:=by
 let c1:ℚ:=(89/20:ℚ)*(129/500:ℚ)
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
theorem njz9{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnef:∀W:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single W 1))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:0< inter S (poleDivX S) (poleDivZ S))
  (hG_pos:0< inter S (differentDiv S) (poleDivZ S))
  (hsmall:ringChar C=0 ∨
   500*inter S (differentDiv S) (poleDivZ S) ≤
    129*(ringChar C:ℤ)*inter S (poleDivX S) (poleDivZ S))
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (a c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (differentDiv S) (poleDivX S)≤2*(a:ℤ)):
  ((I.card+c_missing:ℕ):ℚ)≤(89/10:ℚ)*(a:ℚ):=by
 let A:=poleDivX S
 let B:=poleDivZ S
 let R:=differentDiv S
 let R_h:=horizDifferent S
 let D:=redHorizDifferent S
 let E:=vertDifferent S
 let L_div:S.Div:=(69:ℤ)•R+(20:ℤ)•D
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 obtain⟨hRR_nn,hDD_le,hRD_le,hDA_le,hDB_le,hDB_nn⟩:=horiz_different_self_inter_bounds hnef
 have hR_split:R=R_h+E:=differentDiv_eq_horiz_add_vert S
 have hE_nn:0≤E:=vertDifferent_nonneg S
 have hRE_nn:0≤ inter S R E:=by
  conv_rhs=>rw[←Finsupp.sum_single E]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (E W)=(E W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  exact mul_nonneg (div_nonneg_apply hE_nn W) (hnef W)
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
 let I_ram:=I.filter fun i=> ¬ IsUnramifiedShift S (z i)
 let I_unr:=I.filter fun i=>IsUnramifiedShift S (z i)
 have hI_card:I.card=I_ram.card+I_unr.card:=by
  have h:=Finset.card_filter_add_card_filter_not (s:=I) (p:=fun i=>IsUnramifiedShift S (z i))
  dsimp only[I_ram,I_unr];omega
 have hram_le:(I_ram.card:ℤ)≤ inter S E A:=
  ramified_shifts_card_le_Hv hnoX hnoZ I z hz_inj
 let isNonExc:ι→ Prop:=fun i=>
  ringChar C=0 ∨
   inter S D (Finsupp.single (C_i i) 1)+inter S R (Finsupp.single (C_i i) 1)<(ringChar C:ℤ)
 let I_0:=I_unr.filter isNonExc
 let I_exc:=I_unr.filter fun i=> ¬ isNonExc i
 have hIunr_sub:I_unr⊆I:=Finset.filter_subset _ _
 have hI0_sub:I_0⊆I_unr:=Finset.filter_subset _ _
 have hIexc_sub:I_exc⊆I_unr:=Finset.filter_subset _ _
 have hI0_inj:Set.InjOn z I_0:=hz_inj.mono (Finset.coe_subset.mpr (hI0_sub.trans hIunr_sub))
 have hI0_G:∀i∈I_0,IsRatLiftGraph S (z i) (C_i i):=fun i hi=>hG i (hIunr_sub (hI0_sub hi))
 have hI0_unr:∀i∈I_0,IsUnramifiedShift S (z i):=fun i hi=>(Finset.mem_filter.mp (hI0_sub hi)).2
 have hI0_ne:∀i∈I_0,isNonExc i:=fun i hi=>(Finset.mem_filter.mp hi).2
 have hU_D0: ∑i∈I_0,inter S D (Finsupp.single (C_i i) 1)≤ inter S D (R+D):=by
  have hDsupp:D.support=R_h.support:=redHorizDifferent_support S
  have hD_exp:∀i∈I_0,inter S D (Finsupp.single (C_i i) 1) =
    ∑D_j∈R_h.support,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1):=fun i _=>by
   conv_lhs=>arg 1;arg 2;rw[←Finsupp.sum_single D]
   rw[Finsupp.sum,hDsupp,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j hDj=> ?_
   rw[redHorizDifferent_apply,ite_eq_left hDj]
  rw[Finset.sum_congr rfl hD_exp,Finset.sum_comm]
  have hRHS_exp:inter S D (R+D)= ∑D_j∈R_h.support,inter S (Finsupp.single D_j 1) (R+D):=by
   conv_lhs=>arg 1;arg 2;rw[←Finsupp.sum_single D]
   rw[Finsupp.sum,hDsupp,map_sum,LinearMap.sum_apply]
   refine Finset.sum_congr rfl fun D_j hDj=> ?_
   rw[redHorizDifferent_apply,ite_eq_left hDj]
  rw[hRHS_exp]
  exact Finset.sum_le_sum fun D_j hDj=>
   horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne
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
   (horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne)
   (div_nonneg_apply (horizDifferent_nonneg S) D_j)
 have hU_E0: ∑i∈I_0,inter S E (Finsupp.single (C_i i) 1)≤ inter S D E:=
  sum_vertDifferent_inter_ratLiftGraph_le hnoX hnoZ hAA hBB hAB hnef I_0 z C_i hI0_inj hI0_G hI0_unr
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
  have hunr_i:IsUnramifiedShift S (z i):=(Finset.mem_filter.mp hi_unr).2
  have hnot_ne:¬ isNonExc i:=(Finset.mem_filter.mp hi).2
  dsimp only[isNonExc] at hnot_ne;push Not at hnot_ne
  obtain⟨hp_ne0,hge_p⟩:=hnot_ne
  have hp_pos_q:(0:ℚ)<(ringChar C:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp_ne0)
  have h500G_le:500*inter S R B≤129*(ringChar C:ℤ)*inter S A B:=
   hsmall.resolve_left hp_ne0
  have hx_le:x≤89*129*(ringChar C:ℚ)/500:=by
   dsimp only[x]
   rw[div_le_iff₀ hd_pos]
   have h1:(inter S L_div B:ℚ)≤89*(inter S R B:ℚ):=by exact_mod_cast hLB_le
   have h2:500*(inter S R B:ℚ)≤129*(ringChar C:ℚ)*d:=by
    dsimp only[d];exact_mod_cast h500G_le
   nlinarith
  have hDC_nn:0≤ inter S D (Finsupp.single (C_i i) 1):=by
   have hRC0:R (C_i i)=0:=isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
   have hDC0:D (C_i i)=0:=by
    have hle:D (C_i i)≤R_h (C_i i):=redHorizDifferent_le_horizDifferent S (C_i i)
    have hRh0:R_h (C_i i)=0:=by
     have h1:R (C_i i)=R_h (C_i i)+E (C_i i):=by rw[hR_split,Finsupp.add_apply]
     have h2:0≤R_h (C_i i):=div_nonneg_apply (horizDifferent_nonneg S) (C_i i)
     have h3:0≤E (C_i i):=div_nonneg_apply hE_nn (C_i i);omega
    have h4:0≤D (C_i i):=div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i);omega
   refine inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
    (Finsupp.single_nonneg.mpr (by omega)) (Finset.disjoint_right.mpr fun W hW=> ?_)
   have hEq:W=C_i i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
   subst hEq;exact Finsupp.notMem_support_iff.mpr hDC0
  have hDC_le_RC:inter S D (Finsupp.single (C_i i) 1)≤ inter S R (Finsupp.single (C_i i) 1):=by
   have hRsubD_nn:0≤R-D:=fun W=>by
    change (0:ℤ)≤R W-D W
    have h1:R W=R_h W+E W:=by rw[hR_split,Finsupp.add_apply]
    have h2:D W≤R_h W:=redHorizDifferent_le_horizDifferent S W
    have h3:0≤E W:=div_nonneg_apply hE_nn W;omega
   have hRC0:R (C_i i)=0:=isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
   have hRsubD_0:(R-D) (C_i i)=0:=by
    have h1:0≤(R-D) (C_i i):=div_nonneg_apply hRsubD_nn (C_i i)
    have h2:0≤D (C_i i):=div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i)
    rw[Finsupp.sub_apply] at h1 ⊢;omega
   have hnn:0≤ inter S (R-D) (Finsupp.single (C_i i) 1):=by
    refine inter_nonneg_of_effective_disjoint hRsubD_nn (Finsupp.single_nonneg.mpr (by omega))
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
  have hX_le:X_q≤(89/20:ℚ)*(129/500:ℚ):=by
   dsimp only[X_q]
   rw[div_le_iff₀ (by positivity:(0:ℚ)<20*p_q)]
   linarith
  have hctrl:=mode1_exc_control t_q X_q ht_ge hX_nn hX_le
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
 have hIunr_G:∀i∈I_unr,IsRatLiftGraph S (z i) (C_i i):=fun i hi=>hG i (hIunr_sub hi)
 have hHodge:=hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB L_div I_unr z C_i hIunr_inj hIunr_G w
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
def mobileDiv(S:SmoothProjSurface C K)(S_fin:Finset K)(hne:S_fin.Nonempty):S.Div:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(S.principalDiv m).support)
  (fun W=>S_fin.sup' hne fun m=> -S.ordVal W m)
  (fun W hW=>by
   by_contra hnot
   apply hW
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:W∉(S.principalDiv m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:S.principalDiv m W=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0
       have:S.ordVal W 0=0:=by
        unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd;simp
       rw[this,neg_zero]
     · rw[S.principalDiv_apply hm0] at h0
       rw[h0,neg_zero]
   · obtain⟨m,hm⟩:=hne
     have hm_not:W∉(S.principalDiv m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:S.principalDiv m W=0:=Finsupp.notMem_support_iff.mp hm_not
     have hord0: -S.ordVal W m=0:=by
      by_cases hm0:m=0
      · subst hm0;unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd;simp
      · rw[S.principalDiv_apply hm0] at h0;omega
     rw[←hord0]
     exact Finset.le_sup' (fun m=> -S.ordVal W m) hm)
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_apply(S:SmoothProjSurface C K)(S_fin:Finset K)(hne:S_fin.Nonempty)
  (W:S.toProjModel.PrimeDiv):
  mobileDiv S S_fin hne W=S_fin.sup' hne fun m=> -S.ordVal W m:=rfl
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_add_principalDiv(S:SmoothProjSurface C K)(S_fin:Finset K)
  (h0:∀m∈S_fin,m≠0){m₀:K}(hm₀:m₀∈S_fin):
  let S_norm:Finset K:=S_fin.image (· / m₀)
  have h1:(1:K)∈S_norm:=
   Finset.mem_image.mpr ⟨m₀,hm₀,div_self (h0 m₀ hm₀)⟩
  mobileDiv S S_fin ⟨m₀,hm₀⟩+S.principalDiv m₀=poleDivMobile S S_norm ⟨1,h1⟩:=by
 dsimp only
 have hm₀_ne:m₀≠0:=h0 m₀ hm₀
 have h1:(1:K)∈S_fin.image (· / m₀):=
  Finset.mem_image.mpr ⟨m₀,hm₀,div_self hm₀_ne⟩
 ext W
 rw[Finsupp.add_apply,mobileDiv_apply S S_fin ⟨m₀,hm₀⟩ W,S.principalDiv_apply hm₀_ne,
  poleDivMobile_apply S (S_fin.image (· / m₀)) ⟨1,h1⟩ W]
 have hord_div:∀m∈S_fin, -S.ordVal W (m/m₀)= -S.ordVal W m+S.ordVal W m₀:=fun m hm=>by
  unfold SmoothProjSurface.ordVal
  rw[div_eq_mul_inv,SurfaceAtlas7000.dvrOrd_mul W.1 (h0 m hm) (inv_ne_zero hm₀_ne),
   SurfaceAtlas7000.dvrOrd_inv W.1 m₀];ring
 apply le_antisymm
 · rw[←le_sub_iff_add_le]
   refine Finset.sup'_le _ _ fun m hm=> ?_
   have hmem:m/m₀∈S_fin.image (· / m₀):=Finset.mem_image_of_mem _ hm
   have hle:=Finset.le_sup' (f:=fun u=>max 0 (-S.ordVal W u)) hmem
   have hmax:=le_max_right (0:ℤ) (-S.ordVal W (m/m₀))
   have hd:=hord_div m hm
   omega
 · refine Finset.sup'_le _ _ fun u hu=> ?_
   obtain⟨m,hm,rfl⟩:=Finset.mem_image.mp hu
   rw[hord_div m hm]
   refine max_le ?_ ?_
   · have hle:=Finset.le_sup' (f:=fun x=> -S.ordVal W x) hm₀
     omega
   · have hle:=Finset.le_sup' (f:=fun x=> -S.ordVal W x) hm
     omega
def mobileDivCurve(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty):CurveRR7000.Divisor F L:=
 Finsupp.onFinset (S_fin.biUnion fun m=>(CurveRR7000.principalDiv F L m).support)
  (fun v=>S_fin.sup' hne fun m=> -CurveRR7000.Place.ord F L v m)
  (fun v hv=>by
   by_contra hnot
   apply hv
   refine le_antisymm ?_ ?_
   · rw[Finset.sup'_le_iff]
     intro m hm
     have hm_not:v∉(CurveRR7000.principalDiv F L m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:CurveRR7000.principalDiv F L m v=0:=Finsupp.notMem_support_iff.mp hm_not
     by_cases hm0:m=0
     · subst hm0;simp[CurveRR7000.Place.ord]
     · rw[CurveRR7000.principalDiv_apply F L hm0] at h0;rw[h0,neg_zero]
   · obtain⟨m,hm⟩:=hne
     have hm_not:v∉(CurveRR7000.principalDiv F L m).support:=fun hmem=>
      hnot (Finset.mem_biUnion.mpr ⟨m,hm,hmem⟩)
     have h0:CurveRR7000.principalDiv F L m v=0:=Finsupp.notMem_support_iff.mp hm_not
     have hord0: -CurveRR7000.Place.ord F L v m=0:=by
      by_cases hm0:m=0
      · subst hm0;simp[CurveRR7000.Place.ord]
      · rw[CurveRR7000.principalDiv_apply F L hm0] at h0;omega
     rw[←hord0]
     exact Finset.le_sup' (fun m=> -CurveRR7000.Place.ord F L v m) hm)
lemma mobileDivCurve_apply(F L:Type*)[Field F][Field L][Algebra F L]
  [Algebra (RatFunc F) L][IsScalarTower F (RatFunc F) L]
  [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
  [Algebra (CurveRR7000.InftyRing F) L]
  [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
  [IsScalarTower F (CurveRR7000.InftyRing F) L]
  [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
  (S_fin:Finset L)(hne:S_fin.Nonempty)(v:CurveRR7000.Place F L):
  mobileDivCurve F L S_fin hne v =
   S_fin.sup' hne fun m=> -CurveRR7000.Place.ord F L v m:=rfl
theorem mobileDiv_inter_poleDivX(S:SmoothProjSurface C K)
  (hnoX:NoBasePt S (Xk C K))
  (S_fin:Finset K)(hne:S_fin.Nonempty):
  inter S (mobileDiv S S_fin hne) (poleDivX S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
    (mobileDivCurve (RatFunc C) (FiberX C K)
     (S_fin.image (toFX C K)) (hne.image (toFX C K))):=by
 refine TameJung7000.inter_div_poleDivX_eq_curve_deg S hnoX _ _ fun D hD=> ?_
 rw[mobileDiv_apply,mobileDivCurve_apply,Finset.sup'_image]
 refine Finset.sup'_congr hne rfl fun m _=> ?_
 rw[Function.comp_apply,horizPrimeDivEquivPlace_ord S hnoX ⟨D,hD⟩ m]
theorem mobileDiv_inter_poleDivZ(S:SmoothProjSurface C K)
  (hnoZ:NoBasePt S (zk C K))
  (S_fin:Finset K)(hne:S_fin.Nonempty):
  let S_fin_sw:Finset (SwapK C K):=S_fin
  inter S (mobileDiv S S_fin hne) (poleDivZ S) =
   CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
    (mobileDivCurve (RatFunc C) (FiberZ C K)
     (S_fin_sw.image (toFX C (SwapK C K))) (hne.image (toFX C (SwapK C K)))):=by
 dsimp only
 have hnoX_sw:NoBasePt (SwapK.toSwap S) (Xk C (SwapK C K)):=fun P=>by
  change algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C)∈P.1 ∨
   (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C))⁻¹∈P.1
  rw[SwapK.algebraMap_X0 C K]
  exact hnoZ P
 have h:=mobileDiv_inter_poleDivX (C:=C) (K:=SwapK C K) (SwapK.toSwap S) hnoX_sw S_fin hne
 have hpx:poleDivX (SwapK.toSwap S)=poleDivZ S:=SwapK.poleDivX_eq C K S
 rw[hpx] at h
 exact h
omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
 [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K] in
private lemma isUnit_poly_rev_at_infty{R:Subalgebra C K} [IsLocalRing R]
  {x:K}(hx0:x≠0)(hxinv:x⁻¹∈R)
  (hxinv_m:(⟨x⁻¹,hxinv⟩:R)∈maximalIdeal R)
  {q:C[X]}(hq:q≠0):
  IsUnit (⟨(x⁻¹)^q.natDegree*Polynomial.aeval x q,
   poly_rev_mem_of_inv_mem hx0 hxinv q q.natDegree le_rfl⟩:R):=by
 let d:=q.natDegree
 let rev:R:=⟨(x⁻¹)^d*Polynomial.aeval x q,
  poly_rev_mem_of_inv_mem hx0 hxinv q d le_rfl⟩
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
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem inter_mobile_ratLiftGraph_le_of_basePtFree_scaled {S' : SmoothProjSurface C K}
    (hnoX : NoBasePt S' (Xk C K))
    {S_fin : Finset K} (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {m_star : K} (hm_star : m_star ∈ S_fin)
    {Dm' : S'.Div}
    (hmob : IsMobileSystem S' (S_fin.image (· / m_star)) Dm')
    (hbpf : IsBasePtFree S' (S_fin.image (· / m_star)) Dm')
    {z_i : C} {C_i' : S'.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S' z_i C_i')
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
  have hord_star : S'.ordVal C_i' m_star = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' m_star :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hm_star_ne0).mpr hm_star_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' m_star := by omega
    exact hres_star_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hm_star_ne0).mp hpos).2)
  have hres_aeval : ∀ (hXC : Xk C K ∈ C_i'.1) (p : C[X]),
      IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) p := by
    intro hXC p
    induction p using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (f₁ + f₂), poly_aeval_mem_of_mem hXC (f₁ + f₂)⟩ : C_i'.1) =
          ⟨Polynomial.aeval (Xk C K) f₁, poly_aeval_mem_of_mem hXC f₁⟩ +
          ⟨Polynomial.aeval (Xk C K) f₂, poly_aeval_mem_of_mem hXC f₂⟩ := Subtype.ext (map_add _ f₁ f₂)
      rw [h1, map_add, map_add, hf₁, hf₂]
    | monomial n c =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (Polynomial.monomial n c),
            poly_aeval_mem_of_mem hXC _⟩ : C_i'.1) =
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
  have hqK_in_C : qK ∈ C_i'.1 := poly_aeval_mem_of_mem hXC_star q_star
  have hqK_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ ≠ 0 := by
    rw [hres_aeval hXC_star q_star]; exact hq_star_res_ne0
  have hqK_ne0 : qK ≠ 0 := fun h0_q => hqK_res_ne0 (by
    rw [show (⟨qK, hqK_in_C⟩ : C_i'.1) = 0 from Subtype.ext h0_q, map_zero])
  have hqK_ordC : S'.ordVal C_i' qK = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' qK :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqK_ne0).mpr hqK_in_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' qK := by omega
    exact hqK_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqK_ne0).mp hpos).2)
  have hDC_zero : Dm' C_i' = 0 := by
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmob.2.2 C_i'
    obtain ⟨m₀, hm₀_mem, rfl⟩ := Finset.mem_image.mp hu₀_mem
    obtain ⟨_, hm₀_C, _, _, _⟩ := hpoly m₀ hm₀_mem
    have hu₀_ne0 : m₀ / m_star ≠ 0 := div_ne_zero (h0 m₀ hm₀_mem) hm_star_ne0
    have hord_m₀ : 0 ≤ S'.ordVal C_i' m₀ :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 (h0 m₀ hm₀_mem)).mpr hm₀_C
    have hord_u₀ : 0 ≤ S'.ordVal C_i' (m₀ / m_star) := by
      unfold SmoothProjSurface.ordVal
      rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul C_i'.1 (h0 m₀ hm₀_mem) (inv_ne_zero hm_star_ne0),
        SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]
      change 0 ≤ S'.ordVal C_i' m₀ + -S'.ordVal C_i' m_star
      omega
    rw [Finsupp.add_apply, S'.principalDiv_apply hu₀_ne0] at hu₀_eq
    have hnn := div_nonneg_apply hD_nn C_i'
    omega
  have hCi_not_supp : C_i' ∉ Dm'.support := Finsupp.notMem_support_iff.mpr hDC_zero
  let D_q : S'.Div := (d_star : ℤ) • poleDivX S' + S'.principalDiv qK
  have hDq_nn : 0 ≤ D_q := fun W => by
    change (0 : ℤ) ≤ (d_star : ℤ) * poleDivX S' W + S'.principalDiv qK W
    rw [S'.principalDiv_apply hqK_ne0, poleDivX_apply]
    by_cases hXW : Xk C K ∈ W.1
    · have hqW : qK ∈ W.1 := poly_aeval_mem_of_mem hXW q_star
      have hord : 0 ≤ S'.ordVal W qK := (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 hqK_ne0).mpr hqW
      have hmax : 0 ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_left 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      nlinarith
    · have hXinvW : (Xk C K)⁻¹ ∈ W.1 := by
        have hlt : S'.ordVal W (Xk C K) < 0 := by
          by_contra hge; push Not at hge
          exact hXW ((SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mp hge)
        have hinv_nn : 0 ≤ S'.ordVal W (Xk C K)⁻¹ := by
          unfold SmoothProjSurface.ordVal at hlt ⊢
          rw [SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)]; omega
        exact (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mp hinv_nn
      have hrevW : (Xk C K)⁻¹ ^ d_star * qK ∈ W.1 :=
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvW q_star d_star le_rfl
      have hord_rev : 0 ≤ S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) :=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1
          (mul_ne_zero (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0)).mpr hrevW
      have hord_pow : ∀ n : ℕ, S'.ordVal W ((Xk C K)⁻¹ ^ n) = -(n : ℤ) * S'.ordVal W (Xk C K) := by
        intro n; induction n with
        | zero =>
          rw [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
          exact SurfaceAtlas7000.dvrOrd_one W.1
        | succ k ih =>
          rw [pow_succ]
          unfold SmoothProjSurface.ordVal at ih ⊢
          rw [SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero k (inv_ne_zero Xk_ne_zero))
            (inv_ne_zero Xk_ne_zero), SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K), ih]
          push_cast; ring
      have hord_exp : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
          -(d_star : ℤ) * S'.ordVal W (Xk C K) + S'.ordVal W qK := by
        have h1 : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
            S'.ordVal W ((Xk C K)⁻¹ ^ d_star) + S'.ordVal W qK :=
          SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0
        rw [h1, hord_pow d_star]
      have hmax : -S'.ordVal W (Xk C K) ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_right 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      dsimp only [Xk] at hord_exp hmax
      nlinarith
  have hAC_not_supp : C_i' ∉ (poleDivX S').support := by
    have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
        poleDiv_X0_eq S', hG.2]; omega
    push Not at hnv
    have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
    dsimp only [Xk] at hnv h0'
    rw [Finsupp.notMem_support_iff, poleDivX_apply]; omega
  have hDq_C_not_supp : C_i' ∉ D_q.support := by
    rw [Finsupp.notMem_support_iff]
    dsimp only [D_q]
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hAC_not_supp,
      smul_eq_mul, mul_zero, zero_add, S'.principalDiv_apply hqK_ne0, hqK_ordC]
  have hDq_inter : inter S' D_q (Finsupp.single C_i' 1) = (d_star : ℤ) := by
    dsimp only [D_q]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_principalDiv_left S' qK, hG.2, mul_one, add_zero]
  have hW_ne_C : ∀ W ∈ Dm'.support, W ≠ C_i' := fun W hW hEq => hCi_not_supp (hEq ▸ hW)
  let pts : Finset S'.toProjModel.ClosedPt :=
    Dm'.support.attach.biUnion fun W => (finite_common_closedPt S' (hW_ne_C W.1 W.2)).toFinset
  have hpts_onC : ∀ Q ∈ pts, Q.onDiv C_i' := fun Q hQ => by
    obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
    exact ((finite_common_closedPt S' (hW_ne_C W.1 W.2)).mem_toFinset.mp hQW).2
  let localCost : S'.toProjModel.ClosedPt → ℤ := fun Q =>
    ∑ W ∈ Dm'.support, Dm' W * (localInter S' Q W C_i' : ℤ)
  have hinter_eq : inter S' Dm' (Finsupp.single C_i' 1) = ∑ Q ∈ pts, localCost Q := by
    rw [inter_single_one_right, Finsupp.sum]
    have h1 : ∀ W ∈ Dm'.support,
        Dm' W * primeInter S' W C_i' = ∑ Q ∈ pts, Dm' W * (localInter S' Q W C_i' : ℤ) := fun W hW => by
      have hne := hW_ne_C W hW
      rw [primeInter_of_ne S' hne, ← Finset.mul_sum]
      congr 1
      have hsub : (finite_common_closedPt S' hne).toFinset ⊆ pts := fun Q hQ =>
        Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩
      rw [primeInterDistinct_eq_sum_of_subset S' hne pts (fun Q hQW hQC =>
        hsub ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hcost_bound : ∀ Q ∈ pts,
      (Xk C K ∈ Q.1 → localCost Q ≤ ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ)) ∧
      (Xk C K ∉ Q.1 → localCost Q + (d_star : ℤ) ≤ (lam : ℤ)) := fun Q hQ => by
    have hQC : Q.onDiv C_i' := hpts_onC Q hQ
    obtain ⟨uQ, huQ_mem, huQ_mult0⟩ := hbpf Q
    obtain ⟨mQ, hmQ_mem, rfl⟩ := Finset.mem_image.mp huQ_mem
    have hmQ_ne0 : mQ ≠ 0 := h0 mQ hmQ_mem
    have huQ_ne0 : mQ / m_star ≠ 0 := div_ne_zero hmQ_ne0 hm_star_ne0
    have huQ_zero : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → (Dm' + S'.principalDiv (mQ / m_star)) W = 0 :=
      (divMultAt_eq_zero_iff S' Q (hmob.2.1 (mQ / m_star) huQ_mem).2).mp huQ_mult0
    have hord_inv : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W (mQ / m_star)⁻¹ = Dm' W := fun W hQW => by
      have h0' := huQ_zero W hQW
      rw [Finsupp.add_apply, S'.principalDiv_apply huQ_ne0] at h0'
      have hinv : S'.ordVal W (mQ / m_star)⁻¹ = -S'.ordVal W (mQ / m_star) :=
        SurfaceAtlas7000.dvrOrd_inv W.1 (mQ / m_star)
      omega
    have huQinv_in : (mQ / m_star)⁻¹ ∈ Q.1 := by
      obtain ⟨j, m, hm, hO⟩ := Q.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S'.toProjModel.affineChart j) K := S'.toProjModel.affineChart_isFractionRing j
      have hleA : S'.toProjModel.affineChart j ≤ Q.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
      obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := S'.toProjModel.affineChart j) (mQ / m_star)⁻¹
      rw [← hrs]
      by_cases hr0 : r.1 = 0
      · change r.1 / s.1 ∈ Q.1; rw [hr0, zero_div]; exact Q.1.zero_mem
      · have hs0 : s.1 ≠ 0 := fun h0' => nonZeroDivisors.ne_zero hs (Subtype.ext h0')
        have hsn : (⟨s.1, hleA s.2⟩ : Q.1) ≠ 0 := fun h0' => hs0 (congr_arg Subtype.val h0')
        refine div_mem_closedPt_of_ordVal_le S' Q (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
        intro W hQW
        have hnn : 0 ≤ S'.ordVal W (mQ / m_star)⁻¹ := by rw [hord_inv W hQW]; exact div_nonneg_apply hD_nn W
        rw [← hrs] at hnn
        change 0 ≤ S'.ordVal W (r.1 / s.1) at hnn
        unfold SmoothProjSurface.ordVal at hnn ⊢
        rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hr0 (inv_ne_zero hs0),
          SurfaceAtlas7000.dvrOrd_inv W.1 s.1] at hnn
        dsimp only; omega
    let uinv : Q.1 := ⟨(mQ / m_star)⁻¹, huQinv_in⟩
    have huinv0 : uinv ≠ 0 := fun h => inv_ne_zero huQ_ne0 (congr_arg Subtype.val h)
    have huinv_ordC : S'.ordVal C_i' uinv.1 = 0 := by rw [hord_inv C_i' hQC, hDC_zero]
    have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W uinv.1 ≠ 0 → W ∈ Dm'.support :=
      fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [← hord_inv W hQW]; exact hne0)
    have hlen_eq : (localInterLength Q.1 uinv (localEq S' Q C_i') : ℤ) = localCost Q := by
      rw [localInterLength_eq_sum_ordVal S' Q C_i' hQC huinv0 huinv_ordC Dm'.support hT]
      refine Finset.sum_congr rfl fun W hW => ?_
      by_cases hQW : Q.onDiv W
      · rw [hord_inv W hQW]
      · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
    obtain ⟨qQ, hmQ_C, hXC, hqQ_deg, hqQ_res⟩ := hpoly mQ hmQ_mem
    have hord_mQ : S'.ordVal C_i' mQ = 0 := by
      have h1 : S'.ordVal C_i' (mQ / m_star)⁻¹ = -(S'.ordVal C_i' mQ - S'.ordVal C_i' m_star) := by
        unfold SmoothProjSurface.ordVal
        rw [SurfaceAtlas7000.dvrOrd_inv C_i'.1 (mQ / m_star), div_eq_mul_inv,
          SurfaceAtlas7000.dvrOrd_mul C_i'.1 hmQ_ne0 (inv_ne_zero hm_star_ne0),
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]; ring
      have h2 := huinv_ordC
      change S'.ordVal C_i' (mQ / m_star)⁻¹ = 0 at h2
      omega
    have hres_mQ_ne0 : IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ ≠ 0 := fun h0' => by
      have hpos : 0 < S'.ordVal C_i' mQ :=
        (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hmQ_ne0).mpr ⟨hmQ_C, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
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
    have hres_qQ_eq : IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := hres_aeval hXC qQ
    have hres_qstar_eq : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := hres_aeval hXC q_star
    have hcop_uinv := coprime_localEq_of_ordVal_zero S' C_i' hQC huinv0 huinv_ordC
    constructor
    ·
      intro hXQ
      let qQQ : Q.1 := ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXQ qQ⟩
      let qSQ : Q.1 := ⟨qK, poly_aeval_mem_of_mem hXQ q_star⟩
      have hqQQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ ≠ 0 := by
        have heq : (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ := rfl
        rw [heq, hres_qQ_eq]; exact hqQ_res_ne0
      have hqQQ_ne0_K : qQQ.1 ≠ 0 := fun h0' => hqQQ_res_ne0 (by
        rw [show (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hqQQ0 : qQQ ≠ 0 := fun h => hqQQ_ne0_K (congr_arg Subtype.val h)
      have hqQQ_ordC : S'.ordVal C_i' qQQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' qQQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqQQ_ne0_K).mpr (hQC qQQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' qQQ.1 := by omega
        exact hqQQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqQQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * qQQ - qSQ ∈ Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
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
      have hcop_qQQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hqQQ0 hqQQ_ordC
      have hle_len : localInterLength Q.1 uinv (localEq S' Q C_i') ≤
          localInterLength Q.1 qSQ (localEq S' Q C_i') := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i')
            ≤ localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 qQQ (localEq S' Q C_i') := Nat.le_add_right _ _
          _ = localInterLength Q.1 (uinv * qQQ) (localEq S' Q C_i') :=
                (localInterLength_mul_left huinv0 hqQQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_qQQ).symm
          _ = localInterLength Q.1 qSQ (localEq S' Q C_i') := localInterLength_congr_mod hdiff_in
      have hqSQ0 : qSQ ≠ 0 := fun h => hqK_ne0 (congr_arg Subtype.val h)
      have hDq_eq_ord : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → D_q W = S'.ordVal W qK := fun W hQW => by
        dsimp only [D_q]
        have hXW : Xk C K ∈ W.1 := hQW hXQ
        have hordX_nn : 0 ≤ S'.ordVal W (Xk C K) :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr hXW
        rw [Finsupp.add_apply, Finsupp.smul_apply, poleDivX_apply, S'.principalDiv_apply hqK_ne0]
        dsimp only [Xk] at hordX_nn
        rw [max_eq_left (by omega), smul_eq_mul, mul_zero, zero_add]
      have hT_q : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W qSQ.1 ≠ 0 → W ∈ D_q.support :=
        fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [hDq_eq_ord W hQW]; exact hne0)
      have hq_len_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hqSQ0 hqK_ordC D_q.support hT_q
      have hsum_eq : ∑ W ∈ D_q.support, S'.ordVal W qSQ.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · rw [hDq_eq_ord W hQW]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hlen_eq, ← hsum_eq, ← hq_len_sum]
      exact_mod_cast hle_len
    ·
      intro hXnotQ
      obtain ⟨x, hx_form, hmax⟩ := ratLiftGraph_local_x_param hnoX hG Q hQC
      have hx_inv : x.1 = (Xk C K)⁻¹ := by
        rcases hx_form with ⟨x₀, hx₀⟩ | hinv
        · exfalso; apply hXnotQ
          have h1 : Xk C K = x.1 + algebraMap C K x₀ := by rw [hx₀]; ring
          rw [h1]; exact Q.1.add_mem x.2 (Q.1.algebraMap_mem x₀)
        · exact hinv
      have hx0 : x ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (hx_inv ▸ congr_arg Subtype.val h)
      have hx_ordC : S'.ordVal C_i' x.1 = 0 := by
        have h1 : S'.ordVal C_i' (Xk C K) = 0 := by
          have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
            rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
              poleDiv_X0_eq S', hG.2]; omega
          push Not at hnv
          have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'; omega
        unfold SmoothProjSurface.ordVal at h1 ⊢
        rw [hx_inv, SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), h1, neg_zero]
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := hx_inv ▸ x.2
      have hxinv_m : (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1) ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1).1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      let d := qQ.natDegree
      let revQ : Q.1 := ⟨(Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ qQ d le_rfl⟩
      let revS : Q.1 := ⟨(Xk C K)⁻¹ ^ d_star * qK,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ q_star d_star le_rfl⟩
      have hrevS_u : IsUnit revS := isUnit_poly_rev_at_infty Xk_ne_zero hXinvQ hxinv_m hq_star_ne0
      have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun h0' => by
        have hpos : 0 < S'.ordVal C_i' x.1 :=
          (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 (fun h => hx0 (Subtype.ext h))).mpr
            ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
        omega
      have hrevQ_res : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
        have heq : (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d * ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ :=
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
      have hrevQ_ordC : S'.ordVal C_i' revQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' revQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hrevQ_ne0_K).mpr (hQC revQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' revQ.1 := by omega
        exact hrevQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hrevQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * revQ * x ^ d_star - x ^ d * revS ∈
          Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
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
      have hcop_revQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hrevQ0 hrevQ_ordC
      have hcop_x := coprime_localEq_of_ordVal_zero S' C_i' hQC hx0 hx_ordC
      have hcop_pow : ∀ n : ℕ, ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (x ^ n ∈ q ∧ localEq S' Q C_i' ∈ q) := fun n q hqp hqh ⟨hpow, hloc⟩ =>
        hcop_x q hqh ⟨hqp.mem_of_pow_mem n hpow, hloc⟩
      have hcop_uinv_revQ : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (uinv * revQ ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp hqh ⟨hmul, hloc⟩ => by
        rcases hqp.mem_or_mem hmul with hu | hr
        · exact hcop_uinv q hqh ⟨hu, hloc⟩
        · exact hcop_revQ q hqh ⟨hr, hloc⟩
      have hcop_revS : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (revS ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp _ ⟨hmem, _⟩ =>
        hqp.ne_top (Ideal.eq_top_of_isUnit_mem q hmem hrevS_u)
      have hlen_x : localInterLength Q.1 x (localEq S' Q C_i') = 1 := by
        rw [localInterLength_comm]; exact localInterLength_params hmax
      have hlen_revS : localInterLength Q.1 revS (localEq S' Q C_i') = 0 := by
        unfold localInterLength
        have htop : Ideal.span ({revS, localEq S' Q C_i'} : Set Q.1) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hrevS_u
        rw [htop]
        have : Subsingleton (Q.1 ⧸ (⊤ : Ideal Q.1)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
      have hle_d : localInterLength Q.1 uinv (localEq S' Q C_i') + d_star ≤ d := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i') + d_star
            ≤ (localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 revQ (localEq S' Q C_i')) +
                d_star * localInterLength Q.1 x (localEq S' Q C_i') := by
                rw [hlen_x, mul_one]; omega
          _ = localInterLength Q.1 (uinv * revQ) (localEq S' Q C_i') +
                localInterLength Q.1 (x ^ d_star) (localEq S' Q C_i') := by
                rw [localInterLength_mul_left huinv0 hrevQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_revQ,
                  localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d_star]
          _ = localInterLength Q.1 (uinv * revQ * x ^ d_star) (localEq S' Q C_i') :=
                (localInterLength_mul_left (mul_ne_zero huinv0 hrevQ0) (pow_ne_zero d_star hx0)
                  (localEq_ne_zero S' Q C_i') hcop_uinv_revQ (hcop_pow d_star)).symm
          _ = localInterLength Q.1 (x ^ d * revS) (localEq S' Q C_i') :=
                localInterLength_congr_mod hdiff_in
          _ = localInterLength Q.1 (x ^ d) (localEq S' Q C_i') +
                localInterLength Q.1 revS (localEq S' Q C_i') :=
                localInterLength_mul_left (pow_ne_zero d hx0) hrevS_u.ne_zero
                  (localEq_ne_zero S' Q C_i') (hcop_pow d) hcop_revS
          _ = d := by
                rw [localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d,
                  hlen_x, mul_one, hlen_revS, add_zero]
      rw [← hlen_eq]
      exact_mod_cast le_trans hle_d hqQ_deg
  let finPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∈ Q.1
  let infPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∉ Q.1
  have hfin_sum_le : ∑ Q ∈ finPts, localCost Q ≤ (d_star : ℤ) := by
    calc ∑ Q ∈ finPts, localCost Q
        ≤ ∑ Q ∈ finPts, ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) :=
          Finset.sum_le_sum fun Q hQ => (hcost_bound Q (Finset.mem_filter.mp hQ).1).1
            (Finset.mem_filter.mp hQ).2
      _ = ∑ W ∈ D_q.support, D_q W * ∑ Q ∈ finPts, (localInter S' Q W C_i' : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ W ∈ D_q.support, D_q W * primeInter S' W C_i' := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hW_nn : 0 ≤ D_q W := div_nonneg_apply hDq_nn W
          have hne : W ≠ C_i' := fun hEq => hDq_C_not_supp (hEq ▸ hW)
          rw [primeInter_of_ne S' hne]
          refine mul_le_mul_of_nonneg_left ?_ hW_nn
          let comm := (finite_common_closedPt S' hne).toFinset
          rw [primeInterDistinct_eq_sum_of_subset S' hne (finPts ∪ comm)
            (fun Q hQW hQC => Finset.mem_union_right _
              ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = inter S' D_q (Finsupp.single C_i' 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = (d_star : ℤ) := hDq_inter
  have hinf_card_le : infPts.card ≤ 1 := by
    have hA_ge : ∀ Q ∈ infPts, (1 : ℤ) ≤ ∑ W ∈ (poleDivX S').support,
        poleDivX S' W * (localInter S' Q W C_i' : ℤ) := fun Q hQ => by
      have hQ_pts : Q ∈ pts := (Finset.mem_filter.mp hQ).1
      have hQC : Q.onDiv C_i' := hpts_onC Q hQ_pts
      have hXnotQ : Xk C K ∉ Q.1 := (Finset.mem_filter.mp hQ).2
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := (hnoX Q).resolve_left hXnotQ
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinvQ⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
      have hxinv_m : xinv ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show xinv.1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      have hxinv_ordC : S'.ordVal C_i' xinv.1 = 0 := by
        have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
          rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
            poleDiv_X0_eq S', hG.2]; omega
        push Not at hnv
        have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
        have hordX : S'.ordVal C_i' (Xk C K) = 0 := by omega
        rw [show S'.ordVal C_i' xinv.1 = -S'.ordVal C_i' (Xk C K) from
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), hordX, neg_zero]
      have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W xinv.1 ≠ 0 →
          W ∈ (poleDivX S').support := fun W hQW hne0 => by
        have hnn : 0 ≤ S'.ordVal W xinv.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
        have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
          SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
        dsimp only [Xk] at hord
        exact Finsupp.mem_support_iff.mpr (by rw [poleDivX_apply]; omega)
      have hlen_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hxinv0 hxinv_ordC (poleDivX S').support hT
      have hsum_eq : ∑ W ∈ (poleDivX S').support, S'.ordVal W xinv.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ (poleDivX S').support, poleDivX S' W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · have hnn : 0 ≤ S'.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
          have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord
          rw [poleDivX_apply, ← hord, max_eq_right hnn]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hsum_eq, ← hlen_sum]
      have hcop := coprime_localEq_of_ordVal_zero S' C_i' hQC hxinv0 hxinv_ordC
      have hI_le : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≤ maximalIdeal Q.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hxinv_m, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S' Q C_i' hQC ▸ (primeDiv_comap_height_one S' Q C_i' hQC).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := LocalSurface2D7000.length_quotient_span_pair_ne_top hxinv0 hcop
      have hne0 : Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1))).toNat ≠ 0 :=
        fun h0' => hne0 ((ENat.toNat_eq_zero.mp h0').resolve_right hlen_ne)
      unfold localInterLength; omega
    have hsum_le_1 : (infPts.card : ℤ) ≤ inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
      calc (infPts.card : ℤ) = ∑ _ ∈ infPts, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ infPts, ∑ W ∈ (poleDivX S').support,
              poleDivX S' W * (localInter S' Q W C_i' : ℤ) := Finset.sum_le_sum hA_ge
        _ = ∑ W ∈ (poleDivX S').support, poleDivX S' W *
              ∑ Q ∈ infPts, (localInter S' Q W C_i' : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ W ∈ (poleDivX S').support, poleDivX S' W * primeInter S' W C_i' := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hW_nn : 0 ≤ poleDivX S' W := by rw [poleDivX_apply]; exact le_max_left 0 _
            have hne : W ≠ C_i' := fun hEq => hAC_not_supp (hEq ▸ hW)
            rw [primeInter_of_ne S' hne]
            refine mul_le_mul_of_nonneg_left ?_ hW_nn
            let comm := (finite_common_closedPt S' hne).toFinset
            rw [primeInterDistinct_eq_sum_of_subset S' hne (infPts ∪ comm)
              (fun Q hQW hQC => Finset.mem_union_right _
                ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
            rw [inter_single_one_right, Finsupp.sum]
    rw [hG.2] at hsum_le_1; omega
  rw [hinter_eq, ← Finset.sum_filter_add_sum_filter_not pts (fun Q => Xk C K ∈ Q.1) localCost]
  change ∑ Q ∈ finPts, localCost Q + ∑ Q ∈ infPts, localCost Q ≤ (lam : ℤ)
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
omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
theorem resolve_basepoints_mobile_system_scaled {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (lam : ℕ)
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q))) :
    let D_S := mobileDiv S S_fin hne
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
  have hind : ∀ (n : ℕ) (S_cur : SmoothProjSurface C K) (Dm : S_cur.Div)
      (C_cur : ι → S_cur.toProjModel.PrimeDiv),
      NoBasePt S_cur (Xk C K) →
      NoBasePt S_cur (zk C K) →
      IsMobileSystem S_cur S_0 Dm →
      (inter S_cur Dm Dm).toNat ≤ n →
      (∀ i ∈ I, IsRatLiftGraph S_cur (z i) (C_cur i)) →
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
      have hself_nn : 0 ≤ inter S_cur Dm Dm := isMobileSystem_self_inter_nonneg S_cur hmob_c
      by_cases hbpf : IsBasePtFree S_cur S_0 Dm
      · refine ⟨0, by simpa using hself_nn, ?_⟩
        rw [Nat.cast_zero, add_zero]
        calc ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1)
            ≤ ∑ _ ∈ I, (lam : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨g, ⟨m_star, hm_star, hm_star_C, hres_star⟩, hpoly_i⟩ := hpoly_c i hi
              have hm_star_ne : m_star ≠ 0 := h0 m_star hm_star
              let u_star : K := m_star / m_base
              have hu_star_ne : u_star ≠ 0 := div_ne_zero hm_star_ne hm_base_ne
              let D_plus : S_cur.Div := Dm + S_cur.principalDiv u_star
              have hdiv_shift : ∀ m ∈ S_fin,
                  D_plus + S_cur.principalDiv (m / m_star) = Dm + S_cur.principalDiv (m / m_base) := fun m hm => by
                dsimp only [D_plus, u_star]
                have hm_ne : m ≠ 0 := h0 m hm
                have hmul : (m_star / m_base) * (m / m_star) = m / m_base := by
                  field_simp [hm_star_ne, hm_base_ne]
                have hp : S_cur.principalDiv (m_star / m_base) + S_cur.principalDiv (m / m_star) =
                    S_cur.principalDiv (m / m_base) := by
                  ext W
                  rw [Finsupp.add_apply, S_cur.principalDiv_apply hu_star_ne,
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_star_ne),
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_base_ne), ← hmul]
                  exact (SurfaceAtlas7000.dvrOrd_mul W.1 hu_star_ne (div_ne_zero hm_ne hm_star_ne)).symm
                rw [add_assoc, hp]
              have hmob_plus : IsMobileSystem S_cur (S_fin.image (· / m_star)) D_plus := by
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
              have hbpf_plus : IsBasePtFree S_cur (S_fin.image (· / m_star)) D_plus := fun Q => by
                obtain ⟨v, hv_mem, hv0⟩ := hbpf Q
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                rw [hdiv_shift m hm]; exact hv0
              have hinter_eq : inter S_cur Dm (Finsupp.single (C_cur i) 1) =
                  inter S_cur D_plus (Finsupp.single (C_cur i) 1) := by
                dsimp only [D_plus]
                rw [map_add, LinearMap.add_apply, inter_principalDiv_left S_cur u_star, add_zero]
              rw [hinter_eq]
              exact inter_mobile_ratLiftGraph_le_of_basePtFree_scaled hnoX_c h0 hm_star
                hmob_plus hbpf_plus (hG_c i hi) lam g ⟨hm_star_C, hres_star⟩ hpoly_i
          _ = (I.card : ℤ) * (lam : ℤ) := by simp
      · unfold IsBasePtFree at hbpf; push Not at hbpf
        obtain ⟨Q, hQ⟩ := hbpf
        have hbase : ∀ u ∈ S_0, 1 ≤ divMultAt S_cur Q (Dm + S_cur.principalDiv u) := fun u hu => by
          have := hQ u hu; omega
        obtain ⟨hbQ_ge1, hmob', hself', hcurve⟩ := mobile_blowup_step S_cur S_0 Dm hmob_c Q hbase
        let S' := blowupPoint S_cur Q
        let hdom := blowupPoint_dominates S_cur Q
        let bQ : ℕ := S_0.inf' ⟨1, hmob_c.1⟩ fun u => divMultAt S_cur Q (Dm + S_cur.principalDiv u)
        let Dm' : S'.Div := pullbackDiv S' S_cur Dm - (bQ : ℤ) • Finsupp.single (excDiv S_cur Q) 1
        let C_next : ι → S'.toProjModel.PrimeDiv := fun i => strictTransform S' S_cur hdom (C_cur i)
        have hself'_nn : 0 ≤ inter S' Dm' Dm' := isMobileSystem_self_inter_nonneg S' hmob'
        have hbQ_sq_ge : (1 : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
        have hlt_n : (inter S' Dm' Dm').toNat < n := by
          have hlt_z : inter S' Dm' Dm' < inter S_cur Dm Dm := by linarith
          omega
        have hnoX' : NoBasePt S' (Xk C K) := noBasePt_blowupPoint hnoX_c Q
        have hnoZ' : NoBasePt S' (zk C K) := noBasePt_blowupPoint hnoZ_c Q
        have hG' : ∀ i ∈ I, IsRatLiftGraph S' (z i) (C_next i) := fun i hi =>
          isRatLiftGraph_strictTransform_blowupPoint hnoX_c Q (hG_c i hi)
        have hpoly' : ∀ i ∈ I, ∃ g : C[X],
            (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_next i).1, IsLocalRing.residue (C_next i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
            (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_next i).1) (hXC : Xk C K ∈ (C_next i).1),
              q.natDegree ≤ lam ∧
              IsLocalRing.residue (C_next i).1 ⟨m, hmC⟩ =
                Polynomial.aeval (IsLocalRing.residue (C_next i).1 ⟨Xk C K, hXC⟩) (g * q)) := fun i hi => by
          obtain ⟨g, hstar_i, hpoly_i⟩ := hpoly_c i hi
          have hval : (C_next i).1 = (C_cur i).1 := strictTransform_val S' S_cur hdom (C_cur i)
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
        have hmult_le_one : ∀ i ∈ I, multAt Q.1 (localEq S_cur Q (C_cur i)) ≤ 1 := fun i hi => by
          by_cases hQC : Q.onDiv (C_cur i)
          · have hsm := ratLiftGraph_isSmoothCurve hnoX_c (hG_c i hi) Q hQC
            omega
          · rw [localEq_of_not_onDiv S_cur Q (C_cur i) hQC,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]; omega
        have hsum_mult_le : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ 1 := by
          let onQ := I.filter fun i => Q.onDiv (C_cur i)
          have hcard : onQ.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne'
            have hzi_ne : z i ≠ z j := fun h => hne' (hz_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
            exact (ratLiftGraph_disjoint hnoZ_c hzi_ne (hG_c i (Finset.mem_filter.mp hi).1)
              (hG_c j (Finset.mem_filter.mp hj).1)).2.1 Q
              ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
          have hfilt : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) =
              ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have hnotQ : ¬ Q.onDiv (C_cur i) := fun hQ' => hnot (Finset.mem_filter.mpr ⟨hi, hQ'⟩)
            rw [localEq_of_not_onDiv S_cur Q (C_cur i) hnotQ,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one, Nat.cast_zero]
          rw [hfilt]
          calc ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ)
              ≤ ∑ _ ∈ onQ, (1 : ℤ) := Finset.sum_le_sum fun i hi => by
                exact_mod_cast hmult_le_one i (Finset.mem_filter.mp hi).1
            _ = (onQ.card : ℤ) := by simp
            _ ≤ 1 := by omega
        refine ⟨B' + bQ ^ 2, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_step : ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) =
              ∑ i ∈ I, inter S' Dm' (Finsupp.single (C_next i) 1) +
              (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => hcurve (C_cur i)
          have hbQ_le_sq : (bQ : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
          have hmul_le : (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ (bQ : ℤ) := by
            nlinarith
          push_cast; linarith
  let D_0 := poleDivMobile S S_0 ⟨1, h1_0⟩
  have hD0_eq : mobileDiv S S_fin hne + S.principalDiv m_base = D_0 :=
    mobileDiv_add_principalDiv S S_fin h0 hm_base
  obtain ⟨B_0, hB0_le, hsum_le⟩ := hind (inter S D_0 D_0).toNat S D_0 C_i hnoX hnoZ
    (poleDivMobile_isMobile S S_0 h1_0 h0_0) le_rfl hG hpoly
  have hself_eq : inter S D_0 D_0 = inter S (mobileDiv S S_fin hne) (mobileDiv S S_fin hne) := by
    rw [← hD0_eq]
    simp only [map_add, LinearMap.add_apply, inter_principalDiv_right, inter_principalDiv_left]
    ring
  have hcurve_eq : ∀ i ∈ I, inter S D_0 (Finsupp.single (C_i i) 1) =
      inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) := fun i _ => by
    rw [← hD0_eq, map_add, LinearMap.add_apply, inter_principalDiv_left S, add_zero]
  refine ⟨B_0, ?_, ?_⟩
  · rwa [← hself_eq]
  · rw [← Finset.sum_congr rfl hcurve_eq]; exact hsum_le
end ScaledMobileSystem
section Case2LargeDifferent
private lemma niE2(N a H_q c_m ε u:ℚ)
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
private lemma niE1(N a H c_m x y ε U B0 S_DC lam:ℚ)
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
     exact niE2 N a H_q c_m ε u ha_nn hHq_nn hHq_le1 hcm_le_a
      hcm_le_Hq hε_pos hε_le_one hIneq1 hIneq2
theorem njA0{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (hnef:∀W:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single W 1))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:0< inter S (poleDivX S) (poleDivZ S))
  (hG_pos:0< inter S (differentDiv S) (poleDivZ S))
  (hlarge:0<ringChar C ∧
   129*(ringChar C:ℤ)*inter S (poleDivX S) (poleDivZ S) <
    500*inter S (differentDiv S) (poleDivZ S))
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (mobileDiv S S_fin hne) (poleDivX S)≤(a:ℤ))
  (hDB:inter S (mobileDiv S S_fin hne) (poleDivZ S)=(b_0:ℤ))
  (hG_le:inter S (differentDiv S) (poleDivZ S)≤2*(b_0:ℤ))
  (lam:ℕ)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤lam ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (differentDiv S) (poleDivX S)≤2*(a:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤(4*(1+ε)/ε^2)*(a:ℚ):=by
 dsimp only
 let p_q:ℚ:=(ringChar C:ℚ)
 have hp_pos:(0:ℚ)<p_q:=Nat.cast_pos.mpr hlarge.1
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
 have hRA_nn:0≤ inter S (differentDiv S) (poleDivX S):=by
  rw[inter_comm]
  conv_rhs=>rw[←Finsupp.sum_single (differentDiv S)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (differentDiv S W)=(differentDiv S W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (div_nonneg_apply (differentDiv_nonneg S) W) ?_
  rw[←poleDiv_X0_eq S];exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
 have hRA_nn_q:(0:ℚ)≤(inter S (differentDiv S) (poleDivX S):ℚ):=by exact_mod_cast hRA_nn
 have hmiss_q:2*(c_missing:ℚ)+(inter S (differentDiv S) (poleDivX S):ℚ)≤2*(a:ℚ):=by
  exact_mod_cast hmiss
 by_cases hI0:I.card=0
 · push_cast;rw[hI0,Nat.cast_zero,zero_add]
   have hcm_le_a:(c_missing:ℚ)≤(a:ℚ):=by linarith
   have h1_le:(1:ℚ)≤4*(1+ε)/ε^2:=by
    rw[le_div_iff₀ (sq_pos_of_pos hε_pos)];nlinarith
   calc (c_missing:ℚ)≤1*(a:ℚ):=by linarith
    _≤(4*(1+ε)/ε^2)*(a:ℚ):=mul_le_mul_of_nonneg_right h1_le ha_nn
 have hN_pos:(0:ℚ)<(I.card:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
 let A:=poleDivX S
 let B:=poleDivZ S
 let R:=differentDiv S
 let D_S:=mobileDiv S S_fin hne
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 let N:ℚ:=(I.card:ℚ)
 let x:ℚ:=(inter S R B:ℚ)/d
 let y:ℚ:=(b_0:ℚ)/d
 have hx_gt:129*p_q/500<x:=by
  dsimp only[x]
  rw[div_lt_div_iff₀ (by norm_num) hd_pos]
  have hlt:129*p_q*d<500*(inter S R B:ℚ):=by
   dsimp only[p_q,d,A,B,R]
   have hcast:((129*(ringChar C:ℤ)*inter S (poleDivX S) (poleDivZ S):ℤ):ℚ) <
     ((500*inter S (differentDiv S) (poleDivZ S):ℤ):ℚ):=Int.cast_lt.mpr hlarge.2
   push_cast at hcast;exact hcast
  linarith
 have hx_pos:(0:ℚ)<x:=lt_trans (by positivity) hx_gt
 have h2y_ge_x:x≤2*y:=by
  dsimp only[x,y]
  rw[show 2*((b_0:ℚ)/d)=(2*(b_0:ℚ))/d by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
 have hy_gt:129*p_q/1000<y:=by linarith
 have hy_pos:(0:ℚ)<y:=lt_trans (by positivity) hy_gt
 have hlam_lt:(lam:ℚ)≤(1-ε)*y:=by
  have hlam_eq:(lam:ℚ)=(1-ε)*(129*p_q/1000):=by
   dsimp only[ε];field_simp [ne_of_gt hp_pos];ring
  rw[hlam_eq]
  have h1m_nn:0≤1-ε:=by linarith
  nlinarith
 have hℓ_pos:∀i∈I,(1:ℚ)≤(inter S R (Finsupp.single (C_i i) 1):ℚ):=fun i hi=>by
  have hpos:(1:ℤ)≤ inter S R (Finsupp.single (C_i i) 1):=
   ratLiftGraph_ell_pos_of_G_pos hnoX hnoZ hAA hBB (TameJung7000.inter_poleDivX_poleDivZ S hnoX)
    hnef hG_pos (hG i hi)
  exact_mod_cast hpos
 let U:ℚ:= ∑i∈I,(inter S R (Finsupp.single (C_i i) 1):ℚ)
 have hU_ge_N:N≤U:=by
  calc N= ∑_∈I,(1:ℚ):=by simp[N]
   _≤U:=Finset.sum_le_sum hℓ_pos
 have hU_pos:(0:ℚ)<U:=lt_of_lt_of_le hN_pos hU_ge_N
 have hU_ne0:U≠0:=ne_of_gt hU_pos
 obtain⟨B_0_nat,hB0_le_DS2,hsum_DS_le⟩:=
  resolve_basepoints_mobile_system_scaled hnoX hnoZ S_fin hne h0 I z C_i hz_inj hG lam hpoly
 let B0:ℚ:=(B_0_nat:ℚ)
 have hB0_nn:(0:ℚ)≤B0:=Nat.cast_nonneg B_0_nat
 have hB0_le_DS2_q:B0≤(inter S D_S D_S:ℚ):=by
  dsimp only[B0,D_S];exact_mod_cast hB0_le_DS2
 have hDA_q:(inter S D_S A:ℚ)≤(a:ℚ):=by exact_mod_cast hDA
 have hDS2_le_2ay:(inter S D_S D_S:ℚ)≤2*(a:ℚ)*y:=by
  have h:=P2CechHodge7000.inter_self_le_two_mul_AB_div S A B D_S hAA hBB hAB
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
  have h:=(horiz_different_self_inter_bounds hnef).1
  exact_mod_cast h
 have hHodge1:(U-N*x)^2≤2*(inter S R A:ℚ)*x*U:=by
  let w1:ℚ:=(U-N*x)/U
  have hH:=hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB R I z C_i hz_inj hG (fun _=>w1)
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
  have hH:=hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _=>w2)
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
 have hS_DC_le:S_DC≤N*(lam:ℚ)+B0:=by
  dsimp only[S_DC,N,B0,D_S]
  have hcast:((∑i∈I,inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1):ℤ):ℚ) ≤
    (((I.card:ℤ)*(lam:ℤ)+(B_0_nat:ℤ):ℤ):ℚ):=Int.cast_le.mpr hsum_DS_le
  push_cast at hcast;exact hcast
 push_cast
 exact niE1 N (a:ℚ) (inter S R A:ℚ) (c_missing:ℚ) x y ε U B0 S_DC (lam:ℚ)
  hN_pos ha_nn hRA_nn_q hcm_nn hmiss_q hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos
  hB0_nn hB0_le_2ay hlam_lt hS_DC_le hHodge1 hHodge2
end Case2LargeDifferent
section UnifiedCoreMode1
theorem core_mode1_surface_bound{S:SmoothProjSurface C K}
  (hnoX:NoBasePt S (Xk C K))(hnoZ:NoBasePt S (zk C K))
  (htame:ringChar C=0∨Module.finrank (K0Field C) K<ringChar C)
  (hnef:∀W:S.toProjModel.PrimeDiv,0≤ inter S (differentDiv S) (Finsupp.single W 1))
  (hAA:inter S (poleDivX S) (poleDivX S)=0)
  (hBB:inter S (poleDivZ S) (poleDivZ S)=0)
  (hAB:0< inter S (poleDivX S) (poleDivZ S))
  (hG_pos:0< inter S (differentDiv S) (poleDivZ S))
  (hp_pos:0<ringChar C)
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (mobileDiv S S_fin hne) (poleDivX S)≤(a:ℤ))
  (hDB:inter S (mobileDiv S S_fin hne) (poleDivZ S)=(b_0:ℤ))
  (hG_le:inter S (differentDiv S) (poleDivZ S)≤2*(b_0:ℤ))
  (lam:ℕ)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.PrimeDiv)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,IsRatLiftGraph S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤lam ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (c_missing:ℕ)
  (hmiss:2*(c_missing:ℤ)+inter S (differentDiv S) (poleDivX S)≤2*(a:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤ max (89/10:ℚ) (4*(1+ε)/ε^2)*(a:ℚ):=by
 dsimp only
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 by_cases hsmall:500*inter S (differentDiv S) (poleDivZ S) ≤
   129*(ringChar C:ℤ)*inter S (poleDivX S) (poleDivZ S)
 · have h1:=njz9 hnoX hnoZ htame hnef hAA hBB hAB hG_pos
    (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
   exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
 · push Not at hsmall
   have h2:=njA0 hnoX hnoZ hnef hAA hBB hAB hG_pos
    ⟨hp_pos,hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam heps_pos I z C_i hz_inj hG
    hpoly c_missing hmiss
   exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)
end UnifiedCoreMode1
end
end CoreMode1Hodge7014
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Bezoutian4Cap7014
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial Pointwise
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 RatZ Poly3Z toPoly3Z)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap nae7 deg4Cap Support4Cap_finite zero_mem_Support4Cap na0u)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)
open K1_14 (L)
open SurfaceAtlas7000 SurfaceBlowup7000 SurfaceCanonical7000 CurveFiberDeg7000 TameJung7000
open CurveRR7000 CurveRRConst7000 BezoutianSpan4Cap7014
open Bezoutian3Cap7000 (charP_L na3q ringChar_L charP_baseField charP_ratZ baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap ratZEquivRatFunc ratZEquivRatFunc_algebraMap_poly ratZEquivRatFunc_algebraMap_base ratZEquivRatFunc_X ratZEquivK0Field ratZEquivK0Field_z poly4SubmonoidZ toPoly3Z_aeval_X3 toPoly3Z_X_lt toPoly3Z_C embed3 proj3 naT3 toPoly3Z_coeff_eq toPoly3Z_injective isLocalization_poly3Z exists_notMem_biUnion_of_infinite finrank_rrSpace_le_deg_add_constRank poly_coeff_one_eq_of_linear_sandwich)
section CurveK4Setup
lemma isPrime_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsPrime:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 have hdisj:Disjoint (poly4SubmonoidZ:Set Poly4) (C:Set Poly4):=by
  rw[Set.disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ hmem
  exact hC.dom_z f hf hmem
 exact IsLocalization.isPrime_of_isPrime_disjoint poly4SubmonoidZ Poly3Z C hC.isPrime hdisj
lemma comap_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).comap toPoly3Z=C:=by
 let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
 have hloc:=isLocalization_poly3Z
 apply le_antisymm
 · intro p hp
   change toPoly3Z p∈C.map (algebraMap Poly4 Poly3Z) at hp
   rw[IsLocalization.mem_map_algebraMap_iff poly4SubmonoidZ Poly3Z] at hp
   obtain⟨⟨⟨c,hcC⟩,⟨s,f,hf,rfl⟩⟩,hEq⟩:=hp
   have hmul:Polynomial.aeval (MvPolynomial.X 3) f*p=c:=
    toPoly3Z_injective (by rw[map_mul,mul_comm];exact hEq)
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f*p∈C:=hmul ▸ hcC
   exact(hC.isPrime.mem_or_mem hmem).resolve_left (hC.dom_z f hf)
 · exact Ideal.le_comap_map
lemma isMaximal_map_toPoly3Z{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  (C.map toPoly3Z).IsMaximal:=by
 have:(C.map toPoly3Z).IsPrime:=isPrime_map_toPoly3Z hC
 have:IsDomain (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.isDomain _
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:Algebra.IsIntegral RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Algebra.IsIntegral.of_finite RatZ _
 have hinj:Function.Injective (algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z)):=
  RingHom.injective _
 have hfield:IsField (Poly3Z ⧸ C.map toPoly3Z):=
  (Algebra.IsIntegral.isField_iff_isField (R:=RatZ) (S:=Poly3Z ⧸ C.map toPoly3Z) hinj).mp
   (Field.toIsField RatZ)
 exact(Ideal.Quotient.maximal_ideal_iff_isField_quotient (C.map toPoly3Z)).mpr hfield
structure CurveK4{T k:ℕ} {L0:Cap4} (C:Ideal Poly4) (_hC:IsolatedCurve22J_7014 T k L0 C) where
 val:Poly3Z ⧸ C.map toPoly3Z
namespace CurveK4
variable{T k:ℕ}{L0:Cap4}(C:Ideal Poly4)(hC:IsolatedCurve22J_7014 T k L0 C)
def equivQuot:CurveK4 C hC ≃ (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
instance instField:Field (CurveK4 C hC):=
 letI:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 letI:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 (equivQuot C hC).field
def ringEquivQuot:CurveK4 C hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
def mkQuot:Poly3Z →+* CurveK4 C hC:=
 (ringEquivQuot C hC).symm.toRingHom.comp (Ideal.Quotient.mk (C.map toPoly3Z))
instance instAlgebraRatZ:Algebra RatZ (CurveK4 C hC):=
 ((mkQuot C hC).comp MvPolynomial.C).toAlgebra
instance instAlgebraK0:Algebra (K0Field L) (CurveK4 C hC):=
 ((algebraMap RatZ (CurveK4 C hC)).comp ratZEquivK0Field.symm.toRingHom).toAlgebra
instance instAlgebraL:Algebra L (CurveK4 C hC):=
 ((algebraMap (K0Field L) (CurveK4 C hC)).comp (algebraMap L (K0Field L))).toAlgebra
instance instIsScalarTowerLK0:IsScalarTower L (K0Field L) (CurveK4 C hC):=
 IsScalarTower.of_algebraMap_eq fun _=>rfl
def fromPoly4:Poly4 →+* CurveK4 C hC:=
 (mkQuot C hC).comp toPoly3Z
lemma fromPoly4_eq_mk_toPoly3Z(p:Poly4):
  fromPoly4 C hC p=CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)):=rfl
lemma fromPoly4_C(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r):=by
 rw[fromPoly4_eq_mk_toPoly3Z,toPoly3Z_C];rfl
lemma fromPoly4_X3:
  fromPoly4 C hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (K0Field L) (CurveK4 C hC) (K0Field.z0 L):=by
 rw[fromPoly4_eq_mk_toPoly3Z]
 have h1:toPoly3Z (MvPolynomial.X (3:Fin 4)) =
   MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X):=by
  unfold toPoly3Z;rw[MvPolynomial.eval₂Hom_X'];rfl
 rw[h1]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap (Polynomial BaseField) RatZ Polynomial.X) =
  algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (K0Field.z0 L))
 rw[←ratZEquivK0Field_z,AlgEquiv.symm_apply_apply]
lemma fromPoly4_C_baseField(r:BaseField):
  fromPoly4 C hC (MvPolynomial.C r) =
   algebraMap (K0Field L) (CurveK4 C hC)
    (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)):=by
 rw[fromPoly4_C]
 change algebraMap RatZ (CurveK4 C hC) (algebraMap BaseField RatZ r) =
  algebraMap RatZ (CurveK4 C hC)
   (ratZEquivK0Field.symm (algebraMap (RatFunc L) (K0Field L) (baseFieldEquivRatFunc r)))
 congr 1
 apply ratZEquivK0Field.injective
 rw[AlgEquiv.apply_symm_apply]
 unfold ratZEquivK0Field
 rw[AlgEquiv.trans_apply,ratZEquivRatFunc_algebraMap_base]
 rfl
lemma ker_fromPoly4:RingHom.ker (fromPoly4 C hC)=C:=by
 ext p
 rw[RingHom.mem_ker,fromPoly4_eq_mk_toPoly3Z]
 change CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0↔p∈C
 rw[show(CurveK4.mk (Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p))=CurveK4.mk 0)↔
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z p)=0 from
   ⟨fun h=>congr_arg CurveK4.val h,fun h=>congr_arg CurveK4.mk h⟩,
  Ideal.Quotient.eq_zero_iff_mem]
 have h:=comap_map_toPoly3Z hC
 exact⟨fun hp=>by rw[←h];exact hp,fun hp=>by rw[←h] at hp;exact hp⟩
def toQuotEquiv:CurveK4 C hC ≃ₗ[RatZ] (Poly3Z ⧸ C.map toPoly3Z) where
 toFun:=CurveK4.val
 invFun:=CurveK4.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' r x:=by
  obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective x.val
  change Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.C r)*x.val=r•x.val
  rw[←hp, ←map_mul, ←MvPolynomial.smul_eq_C_mul]
  exact map_smul (Ideal.Quotient.mkₐ RatZ (C.map toPoly3Z)) r p
instance instFiniteDimensionalRatZ:FiniteDimensional RatZ (CurveK4 C hC):=
 haveI:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 (toQuotEquiv C hC).symm.finiteDimensional
instance instFiniteDimensionalK0 : FiniteDimensional (K0Field L) (CurveK4 C hC) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatZ) (M := CurveK4 C hC)
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span RatZ (s : Set (CurveK4 C hC)) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun y _ => y ∈ Submodule.span (K0Field L) (s : Set (CurveK4 C hC)))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun r y _ hy => ?_) hx
  have hsmul : r • y = (ratZEquivK0Field r) • y := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap RatZ (CurveK4 C hC) r * y =
      algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r)) * y
    rw [AlgEquiv.symm_apply_apply]
  rw [hsmul]
  exact Submodule.smul_mem _ _ hy
lemma finrank_K0_eq:
  Module.finrank (K0Field L) (CurveK4 C hC)=Module.finrank RatZ (Poly3Z ⧸ C.map toPoly3Z):=by
 let b:=Module.finBasis RatZ (CurveK4 C hC)
 let e:CurveK4 C hC ≃ₗ[K0Field L] (Fin (Module.finrank RatZ (CurveK4 C hC))→K0Field L):=
  { toFun:=fun x i=>ratZEquivK0Field (b.repr x i)
    invFun:=fun v=> ∑i,(ratZEquivK0Field.symm (v i))•b i
    map_add':=fun x y=>funext fun i=>by simp[map_add]
    map_smul':=fun r x=>funext fun i=>by
     have hsmul:r•x=(ratZEquivK0Field.symm r)•x:=by
      rw[Algebra.smul_def,Algebra.smul_def];rfl
     rw[hsmul,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
      AlgEquiv.apply_symm_apply];rfl
    left_inv:=fun x=>by
     dsimp only
     conv_rhs=>rw[←b.sum_repr x]
     refine Finset.sum_congr rfl fun i _=>by rw[AlgEquiv.symm_apply_apply]
    right_inv:=fun v=>funext fun i=>by
     dsimp only
     rw[map_sum]
     change ratZEquivK0Field ((Finsupp.applyAddHom i)
      (∑x,b.repr (ratZEquivK0Field.symm (v x)•b x)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun,(toQuotEquiv C hC).finrank_eq]
instance instIsSeparableK0:Algebra.IsSeparable (K0Field L) (CurveK4 C hC):=by
 have:CharP RatZ p7000:=charP_ratZ
 have:CharP (K0Field L) p7000:=
  charP_of_injective_ringHom ratZEquivK0Field.toRingHom.injective p7000
 have hlt:Module.finrank (K0Field L) (CurveK4 C hC)<p7000:=by
  rw[finrank_K0_eq C hC];exact hC.deg_lt_p
 exact Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char na3q hlt
lemma tame_K0:
  ringChar L=0∨Module.finrank (K0Field L) (CurveK4 C hC)<ringChar L:=by
 right
 rw[ringChar_L,finrank_K0_eq C hC]
 exact hC.deg_lt_p
end CurveK4
end CurveK4Setup
section BezoutianBridge
theorem support4Cap3_spans_curveK{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C):
  Submodule.span (RatFunc (RatFunc L))
   ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
    (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
     nae7 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2)= ⊤ := by
 have:(C.map toPoly3Z).IsMaximal:=isMaximal_map_toPoly3Z hC
 let:Field (Poly3Z ⧸ C.map toPoly3Z):=Ideal.Quotient.field (C.map toPoly3Z)
 have:Module.Finite RatZ (Poly3Z ⧸ C.map toPoly3Z):=hC.fin_over_z
 have:CharP RatZ p7000:=charP_ratZ
 have:Algebra.IsSeparable RatZ (Poly3Z ⧸ C.map toPoly3Z):=
  Bezoutian3Cap7000.CurveK.isSeparable_of_finrank_lt_char na3q hC.deg_lt_p
 obtain⟨s,P,_,hs1,hs2,hs3,hs4,hP,hmin⟩:=hC.isolated
 have hspan_ratZ:=
  BezoutianSpan4Cap7014.nfj5 (C.map toPoly3Z) L0 s P
   hs1 hs2 hs3 hs4 hP hmin
 rw[eq_top_iff]
 intro x _
 let xQ:Poly3Z ⧸ C.map toPoly3Z:=
  CurveK4.toQuotEquiv C hC ((TameJung7000.toFX L (CurveK4 C hC)).symm x)
 have hx_mem:xQ∈Submodule.span RatZ
   ((fun α=>Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))) ''
    Cap4_3 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2):=by
  rw[hspan_ratZ];trivial
 have hmem:=Submodule.span_induction
  (p:=fun y _=>
   TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y) ∈
    Submodule.span (RatFunc (RatFunc L))
     ((fun m=>TameJung7000.toFX L (CurveK4 C hC)
      (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 m) 1))) ''
       nae7 L0.1 L0.2.1 L0.2.2.1 L0.2.2.2))
  (by
   rintro _ ⟨α,hα,rfl⟩
   refine Submodule.subset_span ⟨α,hα, ?_⟩
   change TameJung7000.toFX L (CurveK4 C hC)
     (CurveK4.fromPoly4 C hC (MvPolynomial.monomial (embed3 α) 1)) =
    TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm
     (Ideal.Quotient.mk (C.map toPoly3Z) (MvPolynomial.monomial α (1:RatZ))))
   congr 1
   rw[CurveK4.fromPoly4_eq_mk_toPoly3Z,naT3];rfl)
  (by rw[map_zero,map_zero];exact Submodule.zero_mem _)
  (fun _ _ _ _ ha hb=>by rw[map_add,map_add];exact Submodule.add_mem _ ha hb)
  (fun r y _ hy=>by
   have hsmul:TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm (r•y)) =
     (ratZEquivRatFunc r) •
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y):=by
    rw[map_smul]
    change TameJung7000.toFX L (CurveK4 C hC)
      (algebraMap RatZ (CurveK4 C hC) r*(CurveK4.toQuotEquiv C hC).symm y) =
     algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (ratZEquivRatFunc r) *
      TameJung7000.toFX L (CurveK4 C hC) ((CurveK4.toQuotEquiv C hC).symm y)
    rw[map_mul]
    congr 1
    change algebraMap RatZ (CurveK4 C hC) r =
     algebraMap RatZ (CurveK4 C hC) (ratZEquivK0Field.symm (ratZEquivK0Field r))
    rw[AlgEquiv.symm_apply_apply]
   rw[hsmul]
   exact Submodule.smul_mem _ _ hy) hx_mem
 simpa[xQ] using hmem
end BezoutianBridge
section Deg4CapBridge
private lemma place_ord_zero{F K:Type*} [Field F][Field K]
  [Algebra F K][Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra F[X] K][IsScalarTower F F[X] K][IsScalarTower F[X] (RatFunc F) K]
  [Algebra (InftyRing F) K][IsScalarTower F (InftyRing F) K]
  [IsScalarTower (InftyRing F) (RatFunc F) K]
  [FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
  (v:Place F K):
  Place.ord F K v 0=0:=by
 simp[Place.ord]
section ForFixedCurve
variable{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}(hC:IsolatedCurve22J_7014 T k L0 C)
def evalFX:Poly4 →+* FiberX L (CurveK4 C hC):=
 (TameJung7000.toFX L (CurveK4 C hC)).toRingHom.comp (CurveK4.fromPoly4 C hC)
lemma evalFX_C(r:BaseField):
  evalFX hC (MvPolynomial.C r) =
   algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (baseFieldEquivRatFunc r):=by
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC (MvPolynomial.C r))=_
 rw[CurveK4.fromPoly4_C_baseField]
 rfl
lemma evalFX_X3:
  evalFX hC (MvPolynomial.X (3:Fin 4)) =
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
    (RatFunc.X:RatFunc (RatFunc L)):=by
 change TameJung7000.toFX L (CurveK4 C hC)
  (CurveK4.fromPoly4 C hC (MvPolynomial.X (3:Fin 4)))=_
 rw[CurveK4.fromPoly4_X3, ←FiberX.algebraMap_curve_X L (CurveK4 C hC)]
 rfl
lemma ker_evalFX:RingHom.ker (evalFX hC)=C:=by
 ext p
 rw[RingHom.mem_ker]
 change TameJung7000.toFX L (CurveK4 C hC) (CurveK4.fromPoly4 C hC p)=0↔p∈C
 rw[map_eq_zero_iff _ (TameJung7000.toFX L (CurveK4 C hC)).injective, ←RingHom.mem_ker,
  CurveK4.ker_fromPoly4 C hC]
private def poleSupportSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Finset (Place (RatFunc L) (FiberX L (CurveK4 C hC))):=
 S.toFinite.toFinset.biUnion fun m=>
  (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
   (evalFX hC (MvPolynomial.monomial m 1))).support
def poleDivOfSet(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 Finsupp.onFinset (poleSupportSet hC S)
  (fun v=>(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ))
  (fun v hv=>by
   have hpos:0<S.toFinite.toFinset.sup fun m=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    have hne:(((S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ)≠0:=hv
    omega
   obtain⟨m,hm,hm_pos⟩:∃m∈S.toFinite.toFinset,
     0<(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat:=by
    by_contra hall;push Not at hall
    have h0:(S.toFinite.toFinset.sup fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat)≤0:=
     Finset.sup_le fun m hm=>Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall m hm))
    omega
   refine Finset.mem_biUnion.mpr ⟨m,hm, ?_⟩
   have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
    rw[h0,place_ord_zero] at hm_pos;simp at hm_pos
   rw[Finsupp.mem_support_iff,poleDivElem_apply hm_ne v]
   omega)
lemma poleDivOfSet_apply(S:Set (Fin 4 →₀ ℕ))[Finite S]
  (v:Place (RatFunc L) (FiberX L (CurveK4 C hC))):
  poleDivOfSet hC S v=(((S.toFinite.toFinset.sup fun m=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m 1)))).toNat):ℕ):ℤ):=rfl
lemma poleDivOfSet_nonneg(S:Set (Fin 4 →₀ ℕ))[Finite S]:
  0≤poleDivOfSet hC S:=fun v=>by
 rw[Finsupp.zero_apply,poleDivOfSet_apply]
 exact Nat.cast_nonneg _
lemma poleDivOfSet_congr{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂](hEq:S₁=S₂):
  poleDivOfSet hC S₁=poleDivOfSet hC S₂:=by
 ext v
 rw[poleDivOfSet_apply,poleDivOfSet_apply]
 congr 1
 have hfin:S₁.toFinite.toFinset=S₂.toFinite.toFinset:=by
  ext m;simp[Set.Finite.mem_toFinset,hEq]
 rw[hfin]
lemma monomial_mem_rrSpace_poleDivOfSet{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  {m:Fin 4 →₀ ℕ}(hm:m∈S):
  evalFX hC (MvPolynomial.monomial m 1) ∈
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S):=by
 intro v
 by_cases hx0:evalFX hC (MvPolynomial.monomial m 1)=0
 · rw[hx0,map_zero];exact zero_le
 · rw[Place.val_le_exp_iff _ _ v hx0,poleDivOfSet_apply]
   have hm_fin:m∈S.toFinite.toFinset:=S.toFinite.mem_toFinset.mpr hm
   have hsup:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat ≤
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
    Finset.le_sup (f:=fun m'=>
     (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin
   omega
lemma poleDivOfSet_add{S₁ S₂:Set (Fin 4 →₀ ℕ)} [Finite S₁][Finite S₂]
  (h0₁:(0:Fin 4 →₀ ℕ)∈S₁)(h0₂:(0:Fin 4 →₀ ℕ)∈S₂):
  letI:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
  poleDivOfSet hC (S₁+S₂)=poleDivOfSet hC S₁+poleDivOfSet hC S₂:=by
 let:Finite (S₁+S₂):=(S₁.toFinite.add S₂.toFinite).to_subtype
 have hwitness:∀(S:Set (Fin 4 →₀ ℕ)) [Finite S],(0:Fin 4 →₀ ℕ)∈S →
   ∀v:Place (RatFunc L) (FiberX L (CurveK4 C hC)),
    ∃m∈S,evalFX hC (MvPolynomial.monomial m 1)≠0 ∧
     -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1))=poleDivOfSet hC S v:=by
  intro S _ h0S v
  by_cases hzero:poleDivOfSet hC S v=0
  · refine⟨0,h0S, ?_, ?_⟩
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1];exact one_ne_zero
    · have h1:evalFX hC (MvPolynomial.monomial (0:Fin 4 →₀ ℕ) 1)=1:=by simp
      rw[h1,Place.ord_one,neg_zero,hzero]
  · have hnn:=poleDivOfSet_nonneg hC S v
    rw[Finsupp.zero_apply] at hnn
    have hpos:0<S.toFinite.toFinset.sup (fun m=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
     rw[poleDivOfSet_apply] at hzero hnn;omega
    have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
    obtain⟨m,hm_fin,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
     (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
    have hm_eq:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
      S.toFinite.toFinset.sup (fun m'=>
       (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=
     le_antisymm
      (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm_fin)
      (Finset.sup_le hmax)
    have hm_ne:evalFX hC (MvPolynomial.monomial m 1)≠0:=fun h0=>by
     rw[h0,place_ord_zero] at hm_eq;simp at hm_eq;omega
    refine⟨m,S.toFinite.mem_toFinset.mp hm_fin,hm_ne, ?_⟩
    rw[poleDivOfSet_apply, ←hm_eq];omega
 ext v
 rw[Finsupp.add_apply,poleDivOfSet_apply,poleDivOfSet_apply,poleDivOfSet_apply,
  ←Nat.cast_add]
 congr 1
 apply le_antisymm
 · refine Finset.sup_le fun m hm=> ?_
   have hm_add:m∈S₁+S₂:=(S₁+S₂).toFinite.mem_toFinset.mp hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm_add
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul]
   by_cases hprod0:evalFX hC (MvPolynomial.monomial m₁ 1) *
     evalFX hC (MvPolynomial.monomial m₂ 1)=0
   · rw[hprod0,place_ord_zero];simp
   · have hne₁:evalFX hC (MvPolynomial.monomial m₁ 1)≠0:=fun h=>hprod0 (by simp[h])
     have hne₂:evalFX hC (MvPolynomial.monomial m₂ 1)≠0:=fun h=>hprod0 (by simp[h])
     rw[Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
     have hle₁:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₁.toFinite.mem_toFinset.mpr hm₁)
     have hle₂:=Finset.le_sup (f:=fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) (S₂.toFinite.mem_toFinset.mpr hm₂)
     omega
 · obtain⟨m₁,hm₁,hne₁,hord₁⟩:=hwitness S₁ h0₁ v
   obtain⟨m₂,hm₂,hne₂,hord₂⟩:=hwitness S₂ h0₂ v
   have hmem:m₁+m₂∈(S₁+S₂).toFinite.toFinset:=
    (S₁+S₂).toFinite.mem_toFinset.mpr (Set.add_mem_add hm₁ hm₂)
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) 1) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   have hord_sum: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial (m₁+m₂) 1)) =
     poleDivOfSet hC S₁ v+poleDivOfSet hC S₂ v:=by
    rw[hmul,Place.ord_mul (RatFunc L) (FiberX L (CurveK4 C hC)) v hne₁ hne₂]
    omega
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   rw[hord_sum,poleDivOfSet_apply,poleDivOfSet_apply] at hle
   omega
def poleDiv4Cap:Divisor (RatFunc L) (FiberX L (CurveK4 C hC)):=
 poleDivOfSet hC (Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0)
lemma poleDivOfSet_sub_eq_poleDiv4Cap:
  poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) -
  poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDiv4Cap hC:=by
 let S₀:=Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0
 let S₁:=Support4Cap 1 1 1 2 1
 have h0₀:(0:Fin 4 →₀ ℕ)∈S₀:=zero_mem_Support4Cap _ _ _ _ _
 have h0₁:(0:Fin 4 →₀ ℕ)∈S₁:=zero_mem_Support4Cap _ _ _ _ _
 obtain⟨hset2,hset1⟩:=na0u hC.chamber
 have h2S₀:(2:ℕ)•S₀=S₀+S₀:=by
  rw[succ_nsmul,one_nsmul]
 have h0_add:(0:Fin 4 →₀ ℕ)∈S₀+S₀:=by
  simpa using Set.add_mem_add h0₀ h0₀
 let:Finite (S₀+S₀):=(S₀.toFinite.add S₀.toFinite).to_subtype
 let:Finite (S₀+S₀+S₁):=((S₀+S₀).toFinite.add S₁.toFinite).to_subtype
 let:Finite (S₀+S₁):=(S₀.toFinite.add S₁.toFinite).to_subtype
 have hdiv2:poleDivOfSet hC
   (Support4Cap (2*L0.1+1) (2*L0.2.1+1) (2*L0.2.2.1+1) (2*L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC (h2S₀ ▸ hset2).symm,
   poleDivOfSet_add hC h0_add h0₁,poleDivOfSet_add hC h0₀ h0₀]
 have hdiv1:poleDivOfSet hC
   (Support4Cap (L0.1+1) (L0.2.1+1) (L0.2.2.1+1) (L0.2.2.2+2) 1) =
   poleDivOfSet hC S₀+poleDivOfSet hC S₁:=by
  rw[poleDivOfSet_congr hC hset1.symm,poleDivOfSet_add hC h0₀ h0₁]
 rw[hdiv2,hdiv1]
 unfold poleDiv4Cap
 abel
private lemma bivar_transpose_eval_and_deriv
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (Q:Polynomial (Polynomial (RatFunc L))):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
  let Hpoly:Polynomial (Polynomial (RatFunc L)):=
   ∑k∈Finset.range (mDeg+1),
    Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
  let H:Polynomial (RatFunc (RatFunc L)):=
   Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
  Polynomial.eval₂ ιu zK H =
   Polynomial.eval₂ (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q ∧
  Polynomial.aeval u (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
   Polynomial.eval₂ ιu zK H.derivative:=by
 intro φu hφu_inj ιu zK mDeg Hpoly H
 have hιu_poly:∀g:Polynomial (RatFunc L),
   ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) g) =
    Polynomial.aeval (R:=RatFunc L) u g:=fun g=>
  IsFractionRing.lift_algebraMap hφu_inj g
 have hC_eq:∀c:RatFunc L,
   algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) (Polynomial.C c) =
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c:=fun c=>by
  change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
   (algebraMap (RatFunc L) (Polynomial (RatFunc L)) c)=_
  rw[←IsScalarTower.algebraMap_apply (RatFunc L) (Polynomial (RatFunc L))
   (FiberX L (CurveK4 C hC))]
 have hX_eq:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) Polynomial.X=zK:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))];rfl
 have hH_eval_eq:∀(r:Polynomial (Polynomial (RatFunc L))),
   Polynomial.eval₂ ιu zK (r.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) =
   ∑k∈r.support,Polynomial.aeval (R:=RatFunc L) u (r.coeff k)*zK^k:=fun r=>by
  rw[Polynomial.eval₂_map]
  conv_lhs=>rw[r.as_sum_support_C_mul_X_pow]
  change Polynomial.eval₂RingHom
   (ιu.comp (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))) zK
   (∑x∈r.support,Polynomial.C (r.coeff x)*Polynomial.X^x)=_
  rw[map_sum]
  refine Finset.sum_congr rfl fun k _=> ?_
  change Polynomial.eval₂ _ zK (Polynomial.C (r.coeff k)*Polynomial.X^k)=_
  rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow,RingHom.comp_apply,
   hιu_poly]
 have hH_supp:∀k∈Finset.range (mDeg+1),
   Hpoly.coeff k= ∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k):=fun k hk=>by
  dsimp only[Hpoly]
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k]
  · simp[Polynomial.lcoeff_apply]
  · intro j _ hjk;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
  · intro hnot;exact absurd hk hnot
 constructor
 · rw[hH_eval_eq Hpoly]
   have hQ_sum:Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
     ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i):=by
    conv_lhs=>rw[Q.as_sum_support_C_mul_X_pow]
    exact map_sum
     (Polynomial.eval₂RingHom (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u)
     _ _
   rw[hQ_sum]
   have hQ_exp: ∑i∈Q.support,Polynomial.eval₂
      (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u
      (Polynomial.C (Q.coeff i)*Polynomial.X^i) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       u^i*zK^k:=by
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow]
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hC_eq,hX_eq];ring
   rw[hQ_exp,Finset.sum_comm]
   have hH_sub:Hpoly.support⊆Finset.range (mDeg+1):=by
    intro k hk
    by_contra hnot
    have h0:Hpoly.coeff k=0:=by
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun j hj=> ?_
     have hjk:j≠k:=fun h=>hnot (h ▸ hj)
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hjk]
    exact(Polynomial.mem_support_iff.mp hk) h0
   rw[Finset.sum_subset hH_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[hH_supp k hk,map_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial]
 · have hH_der_eq:H.derivative =
     Hpoly.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))):=by
    dsimp only[H];rw[Polynomial.derivative_map]
   rw[hH_der_eq,hH_eval_eq Hpoly.derivative]
   have hLHS:Polynomial.aeval u
      (polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q) =
     ∑i∈Q.support, ∑k∈Finset.range (mDeg+1),
      algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) ((Q.coeff i).coeff k) *
       ((k:FiberX L (CurveK4 C hC))*zK^(k-1))*u^i:=by
    rw[Polynomial.aeval_def]
    have hsupp_sub:(polyCoeffDer (polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Q).support ⊆
      Q.support:=by
     intro i hi
     rw[Polynomial.mem_support_iff,coeff_polyCoeffDer] at hi
     rw[Polynomial.mem_support_iff]
     intro h0;exact hi (by rw[h0,map_zero])
    rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_subset hsupp_sub (fun i _ hnot=>by
     rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
    refine Finset.sum_congr rfl fun i hi=> ?_
    rw[coeff_polyCoeffDer]
    change algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))
     (Q.coeff i).derivative*u^i=_
    have hdeg_le:(Q.coeff i).natDegree≤ mDeg:=
     Finset.le_sup (f:=fun i=>(Q.coeff i).natDegree) hi
    conv_lhs=>rw[Polynomial.as_sum_range' (Q.coeff i) (mDeg+1) (Nat.lt_succ_of_le hdeg_le)]
    rw[map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul_X_pow]
    cases k with
    | zero=>simp
    | succ k'=>
     simp only[Nat.add_sub_cancel,map_mul,map_pow,map_natCast]
     rw[hC_eq,hX_eq];ring
   rw[hLHS,Finset.sum_comm]
   have hHder_sub:Hpoly.derivative.support⊆Finset.range mDeg:=by
    intro k hk
    have hlt:k<Hpoly.natDegree:=by
     have:=Polynomial.le_natDegree_of_mem_supp k hk
     have h2:=Polynomial.natDegree_derivative_lt (p:=Hpoly) (by
      intro h0
      rw[Polynomial.eq_C_of_natDegree_eq_zero h0,Polynomial.derivative_C] at hk;simp at hk)
     omega
    have hH_le:Hpoly.natDegree≤ mDeg:=by
     refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj=> ?_
     dsimp only[Hpoly]
     rw[←Polynomial.lcoeff_apply,map_sum]
     refine Finset.sum_eq_zero fun r hr=> ?_
     have hrj:r≠j:=by have:=Finset.mem_range.mp hr;omega
     simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hrj]
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hH_le)
   rw[Finset.sum_subset hHder_sub (fun k _ hnot=>by
    rw[Polynomial.notMem_support_iff.mp hnot,map_zero,zero_mul])]
   rw[Finset.sum_range_succ']
   simp only[Nat.cast_zero,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
   refine Finset.sum_congr rfl fun k hk=> ?_
   rw[Polynomial.coeff_derivative]
   have hk1:k+1∈Finset.range (mDeg+1):=
    Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hk) 1)
   rw[hH_supp (k+1) hk1,map_mul,map_add,map_natCast,map_one,map_sum,Finset.sum_mul,
    Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=> ?_
   rw[Polynomial.aeval_monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one];ring
private lemma exists_separable_poly_for_z_over_u
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
  let zK:FiberX L (CurveK4 C hC):=
   algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
  ∃H:Polynomial (RatFunc (RatFunc L)),
   Polynomial.eval₂ ιu zK H=0∧Polynomial.eval₂ ιu zK H.derivative≠0:=by
 intro φu hφu_inj ιu zK
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 let p:Polynomial (RatFunc (RatFunc L)):=minpoly (RatFunc (RatFunc L)) u
 have hp_sep:p.Separable:=Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) u
 have hp_deriv_ne:Polynomial.aeval u p.derivative≠0:=
  hp_sep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc (RatFunc L)) u)
 have hclr:∀i:ℕ, ∃(num den:Polynomial (RatFunc L)),den≠0 ∧
   p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) den =
    algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) num:=fun i=>by
  obtain⟨⟨num,⟨den,hden⟩⟩,hEq⟩:=
   IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) (p.coeff i)
  exact⟨num,den,nonZeroDivisors.ne_zero hden,hEq⟩
 choose num den hden_ne hden_eq using hclr
 let D₀:Polynomial (RatFunc L):= ∏i∈p.support,den i
 have hD₀_ne:D₀≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hden_ne i
 let Q:Polynomial (Polynomial (RatFunc L)):=
  ∑i∈p.support,Polynomial.monomial i (num i * ∏j∈p.support.erase i,den j)
 have hQ_map:Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))) =
   Polynomial.C (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀)*p:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hi:i∈p.support
  · dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single i]
    · simp only[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_eq_same]
      have hD_sp:D₀=den i * ∏j∈p.support.erase i,den j:=
       (Finset.mul_prod_erase p.support den hi).symm
      have hmul1:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) D₀*p.coeff i =
        (p.coeff i*algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (den i)) *
         algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
          (∏j∈p.support.erase i,den j):=by
       rw[hD_sp,map_mul];ring
      rw[hmul1,hden_eq i, ←map_mul]
    · intro j _ hji;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
    · intro hnot;exact absurd hi hnot
  · have hp0:p.coeff i=0:=Polynomial.notMem_support_iff.mp hi
    rw[hp0,mul_zero]
    dsimp only[Q]
    rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_zero]
    · exact map_zero _
    · intro j hj
      have hji:j≠i:=fun h=>hi (h ▸ hj)
      simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
 have hD₀_K_ne:algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) D₀≠0:=by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC))]
  have hinj:Function.Injective (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))):=
   (injective_iff_map_eq_zero _).mpr fun r hr=>by
    by_contra hr0
    have h1:algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (r*r⁻¹)=0:=by
     rw[map_mul,hr,zero_mul]
    rw[@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hr0,map_one] at h1
    exact one_ne_zero h1
  exact(map_ne_zero_iff _ hinj).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (RatFunc L))
    (RatFunc (RatFunc L)))).mpr hD₀_ne)
 have hQ_eval0:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q=0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q =
    Polynomial.aeval u (Q.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1,hQ_map,map_mul,minpoly.aeval,mul_zero]
 obtain⟨hHz_eq_Q,hHder_eq⟩:=bivar_transpose_eval_and_deriv hC u hu_trans Q
 let mDeg:ℕ:=Q.support.sup fun i=>(Q.coeff i).natDegree
 let Hpoly:Polynomial (Polynomial (RatFunc L)):=
  ∑k∈Finset.range (mDeg+1),
   Polynomial.monomial k (∑i∈Q.support,Polynomial.monomial i ((Q.coeff i).coeff k))
 let H:Polynomial (RatFunc (RatFunc L)):=
  Hpoly.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))
 have hHz_zero:Polynomial.eval₂ ιu zK H=0:=hHz_eq_Q.trans hQ_eval0
 have hcomp_der:∀g:Polynomial (RatFunc L),
   Dz (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g) =
    algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC)) g.derivative:=fun g=>by
  rw[IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
   (FiberX L (CurveK4 C hC)),hDz_base,
   CurveFiberDeg7000.derRatFuncX_algebraMap_poly (RatFunc L) g,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
 have hDzQ:Dz (Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q) =
   Polynomial.eval₂ ιu zK H.derivative +
   Polynomial.eval₂
    (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative*Dz u:=by
  have hchain:=SurfaceCanonical7000.derivation_aeval_eq
   (SurfaceCanonical7000.polyDerivDer (C:=RatFunc L) (A:=RatFunc L)) Dz hcomp_der Q u
  change Dz (Polynomial.aeval u Q)=_
  rw[hchain,hHder_eq];rfl
 have hQT_ne:Polynomial.eval₂
   (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative≠0:=by
  have h1:Polynomial.eval₂
     (algebraMap (Polynomial (RatFunc L)) (FiberX L (CurveK4 C hC))) u Q.derivative =
    Polynomial.aeval u
     (Q.derivative.map (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))):=by
   rw[Polynomial.aeval_map_algebraMap];rfl
  rw[h1, ←Polynomial.derivative_map,hQ_map,Polynomial.derivative_C_mul,map_mul,
   Polynomial.aeval_C,
   ←IsScalarTower.algebraMap_apply (Polynomial (RatFunc L)) (RatFunc (RatFunc L))
    (FiberX L (CurveK4 C hC))]
  exact mul_ne_zero hD₀_K_ne hp_deriv_ne
 refine⟨H,hHz_zero,fun h0=> ?_⟩
 rw[hQ_eval0,map_zero,h0,zero_add] at hDzQ
 exact mul_ne_zero hQT_ne hDz_ne hDzQ.symm
lemma isSeparable_over_element_of_derZ_ne_zero
  (u:FiberX L (CurveK4 C hC))
  (hu_trans:∀f:Polynomial (RatFunc L),f≠0 →
   Polynomial.aeval (R:=RatFunc L) u f≠0)
  (hDz_ne:(SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0):
  let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   (Polynomial.aeval (R:=RatFunc L) u).toRingHom
  have hφu_inj:Function.Injective φu:=by
   rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
  let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=
   IsFractionRing.lift hφu_inj
  letI:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
  FiniteDimensional (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) ∧
   Algebra.IsSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
 intro φu hφu_inj ιu
 let zK:FiberX L (CurveK4 C hC):=
  algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) (RatFunc.X:RatFunc (RatFunc L))
 obtain⟨H,hHz_zero,hH_deriv_ne⟩:=exists_separable_poly_for_z_over_u hC u hu_trans hDz_ne
 let algU:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=ιu.toAlgebra
 have hH_ne0:H≠0:=fun h0=>by
  rw[h0,Polynomial.derivative_zero,Polynomial.eval₂_zero] at hH_deriv_ne;exact hH_deriv_ne rfl
 let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=algU
 have hz_int:IsIntegral (RatFunc (RatFunc L)) zK:=
  isAlgebraic_iff_isIntegral.mp ⟨H,hH_ne0,hHz_zero⟩
 have hz_sep:(minpoly (RatFunc (RatFunc L)) zK).Separable:=by
  let mp:=minpoly (RatFunc (RatFunc L)) zK
  obtain⟨g,hg⟩:=minpoly.dvd (RatFunc (RatFunc L)) zK hHz_zero
  have hmp_deriv_ne:mp.derivative≠0:=by
   intro h0
   have h1:=congr_arg Polynomial.derivative hg
   rw[Polynomial.derivative_mul,h0,zero_mul,zero_add] at h1
   have h2:Polynomial.eval₂
      (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK H.derivative =
     Polynomial.eval₂ (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp *
      Polynomial.eval₂
       (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK g.derivative:=by
    rw[h1,Polynomial.eval₂_mul]
   have hmp0:Polynomial.eval₂
     (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))) zK mp=0:=
    minpoly.aeval (RatFunc (RatFunc L)) zK
   rw[hmp0,zero_mul] at h2
   exact hH_deriv_ne h2
  exact Bezoutian3Cap7000.CurveK.separable_of_irreducible_deriv_ne_zero
   (minpoly.irreducible hz_int) hmp_deriv_ne
 let E_zu:IntermediateField (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
  IntermediateField.adjoin (RatFunc (RatFunc L)) ({zK}:Set (FiberX L (CurveK4 C hC)))
 have hF_in_Ezu:∀c:RatFunc L,
   (FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c∈E_zu:=fun c=>by
  have heq:(FiberX.instAlgebraBase (C:=L) (K:=CurveK4 C hC)).algebraMap c =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c)):=by
   change _=ιu (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
    Polynomial.aeval (R:=RatFunc L) u (Polynomial.C c)
   rw[Polynomial.aeval_C]
  rw[heq];exact E_zu.algebraMap_mem _
 have hFz_in_Ezu:∀r:RatFunc (RatFunc L),
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r∈E_zu:=by
  intro r
  obtain⟨⟨a,s⟩,hrs⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial (RatFunc L))) r
  have hs0:algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1≠0:=
   fun h0=>nonZeroDivisors.ne_zero s.2 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp h0)
  have hpoly_in:∀q:Polynomial (RatFunc L),
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) q)∈E_zu:=fun q=>by
   induction q using Polynomial.induction_on' with
   | add q₁ q₂ h₁ h₂=>rw[map_add,map_add];exact E_zu.add_mem h₁ h₂
   | monomial n c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
    have hX_zK:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
      (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)=zK:=rfl
    rw[hX_zK]
    exact E_zu.mul_mem (hF_in_Ezu c)
     (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton zK)) n)
  have hmul_E:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap hrs
  rw[map_mul] at hmul_E
  have hs_K_ne:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1)≠0:=by
   intro h0
   have h1:=congr_arg (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
    (@mul_inv_cancel₀ (RatFunc (RatFunc L)) _ _ hs0)
   rw[map_mul,h0,zero_mul,map_one] at h1
   exact zero_ne_one h1
  have hr_div:(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r =
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) a) /
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) s.1):=
   eq_div_of_mul_eq hs_K_ne hmul_E
  rw[hr_div]
  exact E_zu.div_mem (hpoly_in a) (hpoly_in s.1)
 have:FiniteDimensional (RatFunc (RatFunc L)) E_zu:=
  IntermediateField.adjoin.finiteDimensional hz_int
 have:Algebra.IsSeparable (RatFunc (RatFunc L)) E_zu:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
   (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))).mpr hz_sep
 have:FiniteDimensional E_zu (FiberX L (CurveK4 C hC)):=by
  obtain⟨s,hs⟩:=
   @Module.Finite.fg_top (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).toModule
    (FiberX.instFiniteDimensional (C:=L) (K:=CurveK4 C hC))
  refine Module.Finite.of_fg_top ⟨s,eq_top_iff.mpr fun x _=> ?_⟩
  let:Algebra (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=
   FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)
  have hx:x∈Submodule.span (RatFunc (RatFunc L)) (s:Set (FiberX L (CurveK4 C hC))):=by
   rw[hs];trivial
  refine Submodule.span_induction
   (p:=fun y _=>y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC))))
   (fun y hy=>Submodule.subset_span hy) (Submodule.zero_mem _)
   (fun _ _ _ _ ha hb=>Submodule.add_mem _ ha hb)
   (fun r y _ hy=> ?_) hx
  let rE:E_zu:=
   ⟨(FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap r,hFz_in_Ezu r⟩
  change rE•y∈Submodule.span E_zu (s:Set (FiberX L (CurveK4 C hC)))
  exact Submodule.smul_mem _ rE hy
 have:Algebra.IsSeparable E_zu (FiberX L (CurveK4 C hC)):=by
  refine⟨fun x=> ?_⟩
  have hx_sep_z:(@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).Separable:=
   @Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC))
    (FiberX.instIsSeparable (C:=L) (K:=CurveK4 C hC)) x
  let ιFz:RatFunc (RatFunc L) →+* E_zu:=
   (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)).algebraMap.codRestrict
    E_zu.toSubring hFz_in_Ezu
  let qE:Polynomial E_zu:=
   (@minpoly (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x).map ιFz
  have hqE_sep:qE.Separable:=hx_sep_z.map
  have hqE_root:Polynomial.aeval x qE=0:=by
   dsimp only[qE]
   rw[Polynomial.aeval_def,Polynomial.eval₂_map]
   exact @minpoly.aeval (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) _ _
    (FiberX.instAlgebraRatFunc (C:=L) (K:=CurveK4 C hC)) x
  exact Polynomial.Separable.of_dvd hqE_sep (minpoly.dvd E_zu x hqE_root)
 exact⟨Module.Finite.trans E_zu (FiberX L (CurveK4 C hC)),
  Algebra.IsSeparable.trans (RatFunc (RatFunc L)) E_zu (FiberX L (CurveK4 C hC))⟩
private structure FiberOverElem(u:FiberX L (CurveK4 C hC))
  (_hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0) where
 val:FiberX L (CurveK4 C hC)
namespace FiberOverElem
private def equivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃ FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
private instance instField {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Field (FiberOverElem hC u hu):=
 (equivFX hC u hu).field
private def ringEquivFX{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  FiberOverElem hC u hu ≃+* FiberX L (CurveK4 C hC) where
 toFun:=FiberOverElem.val
 invFun:=FiberOverElem.mk
 left_inv _:=rfl
 right_inv _:=rfl
 map_mul' _ _:=rfl
 map_add' _ _:=rfl
private def ιuHom{T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  RatFunc (RatFunc L) →+* FiberOverElem hC u hu:=
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu f hf0 hf
 (ringEquivFX hC u hu).symm.toRingHom.comp (IsFractionRing.lift hφu_inj)
private instance instAlgebraRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 (ιuHom hC u hu).toAlgebra
private instance instAlgebraBase {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (RatFunc L) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (RatFunc L) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def r x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraPoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBasePoly {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (Polynomial (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r p y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
private instance instIsScalarTowerPolyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun p x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def p x,map_mul,
   mul_assoc]
  rfl⟩
private instance instAlgebraInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  Algebra (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ((algebraMap (RatFunc (RatFunc L)) (FiberOverElem hC u hu)).comp
  (algebraMap (InftyRing (RatFunc L)) (RatFunc (RatFunc L)))).toAlgebra
private instance instIsScalarTowerBaseInfty {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (RatFunc L) (InftyRing (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun r x y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  congr 1⟩
private instance instIsScalarTowerInftyRatFunc {T k:ℕ}{L0:Cap4}{C:Ideal Poly4}
  (hC:IsolatedCurve22J_7014 T k L0 C)(u:FiberX L (CurveK4 C hC))
  (hu:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):
  IsScalarTower (InftyRing (RatFunc L)) (RatFunc (RatFunc L)) (FiberOverElem hC u hu):=
 ⟨fun x r y=>by
  rw[Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  rfl⟩
end FiberOverElem
private lemma evalFX_C_mul(r:BaseField)(q:Poly4):
  evalFX hC (MvPolynomial.C r*q)=(baseFieldEquivRatFunc r)•evalFX hC q:=by
 rw[map_mul,evalFX_C]
 exact(Algebra.smul_def (baseFieldEquivRatFunc r) (evalFX hC q)).symm
private def ιQMap(S:Set (Fin 4 →₀ ℕ)):
  (MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)) →+*
   FiberX L (CurveK4 C hC):=
 Ideal.Quotient.lift (C.comap (MvPolynomial.monomialMap BaseField S))
  ((evalFX hC).comp (MvPolynomial.monomialMap BaseField S).toRingHom)
  fun p hp=>by
   change evalFX hC (MvPolynomial.monomialMap BaseField S p)=0
   rw[←RingHom.mem_ker,ker_evalFX hC];exact hp
private lemma ιQMap_mk(S:Set (Fin 4 →₀ ℕ))(p:MvPolynomial S BaseField):
  ιQMap hC S (Ideal.Quotient.mk _ p)=evalFX hC (MvPolynomial.monomialMap BaseField S p):=rfl
private lemma ιQMap_injective(S:Set (Fin 4 →₀ ℕ)):Function.Injective (ιQMap hC S):=by
 rw[injective_iff_map_eq_zero]
 intro x hx
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw[ιQMap_mk] at hx
 rw[Ideal.Quotient.eq_zero_iff_mem]
 change MvPolynomial.monomialMap BaseField S p∈C
 rw[←ker_evalFX hC];exact hx
private lemma ιQMap_smul(S:Set (Fin 4 →₀ ℕ))(r:BaseField)
  (x:MvPolynomial S BaseField ⧸ C.comap (MvPolynomial.monomialMap BaseField S)):
  ιQMap hC S (r•x)=(baseFieldEquivRatFunc r)•ιQMap hC S x:=by
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
 have hsm:r•Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) p =
   Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.C r*p):=by
  rw[←MvPolynomial.smul_eq_C_mul]
  exact(map_smul (Ideal.Quotient.mkₐ BaseField
   (C.comap (MvPolynomial.monomialMap BaseField S))) r p).symm
 rw[hsm,ιQMap_mk,ιQMap_mk,
  map_mul,MvPolynomial.monomialMap,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,
  evalFX_C_mul]
private def imgSubmod(S:Set (Fin 4 →₀ ℕ))(N:ℕ):
  Submodule (RatFunc L) (FiberX L (CurveK4 C hC)) where
 carrier:=ιQMap hC S ''
  (MvPolynomial.quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S)) N:Set _)
 add_mem':=by
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact⟨a+b,Submodule.add_mem _ ha hb,map_add (ιQMap hC S) a b⟩
 zero_mem':=⟨0,Submodule.zero_mem _,map_zero (ιQMap hC S)⟩
 smul_mem':=by
  rintro c _ ⟨a,ha,rfl⟩
  refine⟨(baseFieldEquivRatFunc.symm c)•a,Submodule.smul_mem _ _ ha, ?_⟩
  rw[ιQMap_smul,AlgEquiv.apply_symm_apply]
private lemma finrank_imgSubmod_eq_affineHilbertFunction(S:Set (Fin 4 →₀ ℕ))[Finite S](N:ℕ):
  MvPolynomial.affineHilbertFunction (C.comap (MvPolynomial.monomialMap BaseField S)) N =
   Module.finrank (RatFunc L) (imgSubmod hC S N):=by
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let ιQ:=ιQMap hC S
 have hιQ_inj:=ιQMap_injective hC S
 have hιQ_smul:=ιQMap_smul hC S
 unfold MvPolynomial.affineHilbertFunction
 let b:=Module.finBasis BaseField (MvPolynomial.quotientDegreeLE I_S N)
 let e:(imgSubmod hC S N) ≃ₗ[RatFunc L]
   (Fin (Module.finrank BaseField (MvPolynomial.quotientDegreeLE I_S N))→RatFunc L):=
  { toFun:=fun y i=>
     baseFieldEquivRatFunc (b.repr ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩ i)
    invFun:=fun v=>⟨∑i,(v i)•ιQ (b i).1,Submodule.sum_mem _ fun i _=>
     Submodule.smul_mem _ (v i) ⟨(b i).1,(b i).2,rfl⟩⟩
    map_add':=fun y₁ y₂=>funext fun i=>by
     let a₁:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₁.2,(Classical.choose_spec y₁.2).1⟩
     let a₂:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y₂.2,(Classical.choose_spec y₂.2).1⟩
     let a12:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (y₁+y₂).2,(Classical.choose_spec (y₁+y₂).2).1⟩
     have heq:a12=a₁+a₂:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_add,map_add,(Classical.choose_spec (y₁+y₂).2).2,
       (Classical.choose_spec y₁.2).2,(Classical.choose_spec y₂.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr a12 i) =
      baseFieldEquivRatFunc (b.repr a₁ i)+baseFieldEquivRatFunc (b.repr a₂ i)
     rw[heq,map_add,Finsupp.add_apply,map_add]
    map_smul':=fun c y=>funext fun i=>by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     let ca:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose (c•y).2,(Classical.choose_spec (c•y).2).1⟩
     have heq:ca=(baseFieldEquivRatFunc.symm c)•a:=Subtype.ext (hιQ_inj (by
      rw[Submodule.coe_smul,(Classical.choose_spec (c•y).2).2,hιQ_smul,
       AlgEquiv.apply_symm_apply,(Classical.choose_spec y.2).2];rfl))
     change baseFieldEquivRatFunc (b.repr ca i)=c*baseFieldEquivRatFunc (b.repr a i)
     rw[heq,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,AlgEquiv.apply_symm_apply]
    left_inv:=fun y=>Subtype.ext (by
     let a:MvPolynomial.quotientDegreeLE I_S N:=
      ⟨Classical.choose y.2,(Classical.choose_spec y.2).1⟩
     change ∑i,(baseFieldEquivRatFunc (b.repr a i))•ιQ (b i).1=y.1
     have hspec:ιQ a.1=y.1:=(Classical.choose_spec y.2).2
     rw[←hspec]
     have ha_sum:a.1= ∑i,(b.repr a i)•(b i).1:=by
      have:=congr_arg Subtype.val (b.sum_repr a).symm
      rw[Submodule.coe_sum] at this
      exact this
     rw[ha_sum,map_sum]
     refine Finset.sum_congr rfl fun i _=>(hιQ_smul _ _).symm)
    right_inv:=fun v=>funext fun i=>by
     let a_sum:MvPolynomial.quotientDegreeLE I_S N:=
      ∑j,(baseFieldEquivRatFunc.symm (v j))•b j
     have hsum_img:ιQ a_sum.1= ∑j,(v j)•ιQ (b j).1:=by
      have ha_val:a_sum.1= ∑j,(baseFieldEquivRatFunc.symm (v j))•(b j).1:=by
       simp[a_sum]
      rw[ha_val,map_sum]
      refine Finset.sum_congr rfl fun j _=>by
       rw[hιQ_smul,AlgEquiv.apply_symm_apply]
     let y_v:imgSubmod hC S N:=⟨∑j,(v j)•ιQ (b j).1,Submodule.sum_mem _ fun j _=>
      Submodule.smul_mem _ (v j) ⟨(b j).1,(b j).2,rfl⟩⟩
     have heq:(⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩:
       MvPolynomial.quotientDegreeLE I_S N)=a_sum:=
      Subtype.ext (hιQ_inj ((Classical.choose_spec y_v.2).2.trans hsum_img.symm))
     change baseFieldEquivRatFunc
      (b.repr ⟨Classical.choose y_v.2,(Classical.choose_spec y_v.2).1⟩ i)=v i
     rw[heq]
     have hrepr_sum:b.repr a_sum= ∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j):=
      map_sum b.repr.toLinearMap _ _
     rw[hrepr_sum]
     change baseFieldEquivRatFunc ((Finsupp.applyAddHom i)
      (∑j,b.repr ((baseFieldEquivRatFunc.symm (v j))•b j)))=v i
     rw[map_sum,Finset.sum_eq_single i]
     · simp[AlgEquiv.apply_symm_apply]
     · intro j _ hji;simp[hji.symm]
     · intro hnot;exact absurd (Finset.mem_univ i) hnot }
 rw[e.finrank_eq,Module.finrank_fin_fun]
private lemma imgSubmod_le_rrSpace{S:Set (Fin 4 →₀ ℕ)} [Finite S](h0S:(0:Fin 4 →₀ ℕ)∈S)
  (N:ℕ):
  imgSubmod hC S N ≤
   rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S):=by
 have hmon_nsmul:∀(n:ℕ), ∀m∈n•S,
   evalFX hC (MvPolynomial.monomial m 1) ∈
    rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((n:ℤ)•poleDivOfSet hC S):=fun n=>by
  induction n with
  | zero=>
   intro m hm
   rw[zero_nsmul,Set.mem_zero] at hm
   subst hm
   have h1:evalFX hC (MvPolynomial.monomial 0 (1:BaseField))=1:=by simp
   rw[h1,Nat.cast_zero,zero_smul]
   intro v;simp
  | succ k ih=>
   intro m hm
   rw[succ_nsmul] at hm
   obtain⟨m₁,hm₁,m₂,hm₂,rfl⟩:=Set.mem_add.mp hm
   have hmul:evalFX hC (MvPolynomial.monomial (m₁+m₂) (1:BaseField)) =
     evalFX hC (MvPolynomial.monomial m₁ 1)*evalFX hC (MvPolynomial.monomial m₂ 1):=by
    rw[←map_mul,MvPolynomial.monomial_mul_monomial,mul_one]
   rw[hmul,Nat.cast_succ,add_smul,one_smul]
   exact rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) (ih m₁ hm₁)
    (monomial_mem_rrSpace_poleDivOfSet hC hm₂)
 rintro _ ⟨x,hx,rfl⟩
 obtain⟨p,hp_deg,rfl⟩:=MvPolynomial.mem_quotientDegreeLE.mp hx
 have hmem_nsmul:MvPolynomial.monomialMap BaseField S p ∈
   MvPolynomial.restrictSupport BaseField (N•S):=
  MvPolynomial.monomialMap_mem_restrictSupport_nsmul h0S hp_deg
 let q:=MvPolynomial.monomialMap BaseField S p
 rw[ιQMap_mk]
 change evalFX hC q ∈
  rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•poleDivOfSet hC S)
 rw[q.as_sum,map_sum]
 refine Submodule.sum_mem _ fun m hm=> ?_
 rw[show MvPolynomial.monomial m (q.coeff m) =
   MvPolynomial.C (q.coeff m)*MvPolynomial.monomial m 1 from by
    rw[MvPolynomial.C_mul_monomial,mul_one],evalFX_C_mul]
 exact Submodule.smul_mem _ (baseFieldEquivRatFunc (q.coeff m)) (hmon_nsmul N m (hmem_nsmul hm))
private lemma exists_generic_separating_elem{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(h3S:Finsupp.single (3:Fin 4) 1∈S):
  ∃u:FiberX L (CurveK4 C hC),
   u∈imgSubmod hC S 1 ∧
   poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=poleDivOfSet hC S ∧
   (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
    (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1 u≠0 ∧
   (∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0):=by
 let Δ:=poleDivOfSet hC S
 let Dz:Derivation (RatFunc L) (FiberX L (CurveK4 C hC)) (FiberX L (CurveK4 C hC)):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).1
 have hDz_base:∀e:RatFunc (RatFunc L),
   Dz (algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)) e) =
    algebraMap (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC))
     (derRatFuncX (RatFunc L) e):=
  (SurfaceCanonical7000.extDerivationSpec (C:=RatFunc L) (E:=RatFunc (RatFunc L))
   (L:=FiberX L (CurveK4 C hC)) (derRatFuncX (RatFunc L))).2
 have hmon_in_img1:∀m∈S,evalFX hC (MvPolynomial.monomial m 1)∈imgSubmod hC S 1:=
  fun m hm=>
   ⟨Ideal.Quotient.mk (C.comap (MvPolynomial.monomialMap BaseField S)) (MvPolynomial.X ⟨m,hm⟩),
    MvPolynomial.mk_X_mem_quotientDegreeLE (C.comap (MvPolynomial.monomialMap BaseField S))
     ⟨m,hm⟩,
    by rw[ιQMap_mk,MvPolynomial.monomialMap_X]⟩
 let H_der:Submodule (RatFunc L) (imgSubmod hC S 1):=
  LinearMap.ker ((Dz.toLinearMap).comp (imgSubmod hC S 1).subtype)
 have hHder_proper:H_der≠ ⊤ := by
  intro htop
  have hz_in:evalFX hC (MvPolynomial.X (3:Fin 4))∈imgSubmod hC S 1:=by
   simpa[MvPolynomial.X] using hmon_in_img1 (Finsupp.single 3 1) h3S
  have h0:Dz (evalFX hC (MvPolynomial.X (3:Fin 4)))=0:=by
   have hmem:(⟨evalFX hC (MvPolynomial.X 3),hz_in⟩:imgSubmod hC S 1)∈H_der:=by
    rw[htop];trivial
   exact hmem
  rw[evalFX_X3,hDz_base,derRatFuncX_X,map_one] at h0
  exact one_ne_zero h0
 let H_pole:Place (RatFunc L) (FiberX L (CurveK4 C hC)) →
   Submodule (RatFunc L) (imgSubmod hC S 1):=
  fun v=>
   { carrier:={x | Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x.1<WithZero.exp (Δ v)}
     add_mem':=fun {a b} ha hb=>
      (Valuation.map_add (Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v) _ _).trans_lt
       (max_lt ha hb)
     zero_mem':=by simp
     smul_mem':=fun c {a} ha=>
      (Place.val_smul_F (RatFunc L) (FiberX L (CurveK4 C hC)) v c a.1).trans_lt ha }
 have hHpole_proper:∀v∈Δ.support,H_pole v≠ ⊤ := fun v hv htop=>by
  have hpos:0<Δ v:=by
   have hne:=Finsupp.mem_support_iff.mp hv
   have hnn:=poleDivOfSet_nonneg hC S v
   rw[Finsupp.zero_apply] at hnn
   change 0<poleDivOfSet hC S v
   change poleDivOfSet hC S v≠0 at hne
   omega
  have hsup_pos:0<S.toFinite.toFinset.sup (fun m=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat):=by
   rw[show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply] at hpos;omega
  obtain⟨m,hm,hm_eq⟩:∃m∈S.toFinite.toFinset,
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat =
     S.toFinite.toFinset.sup (fun m'=>
      (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (evalFX hC (MvPolynomial.monomial m' 1)))).toNat):=by
   have hne:S.toFinite.toFinset.Nonempty:=⟨0,S.toFinite.mem_toFinset.mpr h0S⟩
   obtain⟨m,hm,hmax⟩:=Finset.exists_max_image S.toFinite.toFinset
    (fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hne
   exact⟨m,hm,le_antisymm
    (Finset.le_sup (f:=fun m'=>(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm)
    (Finset.sup_le hmax)⟩
  have hm_S:m∈S:=S.toFinite.mem_toFinset.mp hm
  let x_m:imgSubmod hC S 1:=⟨evalFX hC (MvPolynomial.monomial m 1),hmon_in_img1 m hm_S⟩
  have hxm_val:x_m.1=evalFX hC (MvPolynomial.monomial m 1):=rfl
  have hlt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1<WithZero.exp (Δ v):=by
   have hmem:x_m∈H_pole v:=by rw[htop];trivial
   exact hmem
  have hxm_ne:x_m.1≠0:=by
   intro h0
   have:(max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m 1)))).toNat=0:=by
    rw[←hxm_val,h0,place_ord_zero];simp
   omega
  have hord_m: -Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=Δ v:=by
   rw[hxm_val,show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply, ←hm_eq];omega
  have hval_m:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v x_m.1=WithZero.exp (Δ v):=by
   rw[←hord_m]
   unfold Place.ord
   rw[ite_eq_right hxm_ne,neg_neg,WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hxm_ne)]
  exact(lt_irrefl _) (hval_m ▸ hlt)
 let idxFin:Finset (Option (Place (RatFunc L) (FiberX L (CurveK4 C hC)))):=
  insert none (Δ.support.image some)
 let H_all:Option (Place (RatFunc L) (FiberX L (CurveK4 C hC))) →
   Submodule (RatFunc L) (imgSubmod hC S 1)
  | none=>H_der
  | some v=>H_pole v
 have hHall_proper:∀i∈idxFin,H_all i≠ ⊤ := fun i hi=>by
  rcases Finset.mem_insert.mp hi with rfl | hmem
  · exact hHder_proper
  · obtain⟨v,hv,rfl⟩:=Finset.mem_image.mp hmem
    exact hHpole_proper v hv
 have:Infinite (RatFunc L):=
  Infinite.of_injective (algebraMap L (RatFunc L)) (algebraMap L (RatFunc L)).injective
 obtain⟨uSub,hu_avoid⟩:=exists_notMem_biUnion_of_infinite idxFin H_all hHall_proper
 let u:FiberX L (CurveK4 C hC):=uSub.1
 have hu_Dz:Dz u≠0:=hu_avoid none (Finset.mem_insert_self none _)
 have hu0:u≠0:=fun h0=>hu_Dz (by rw[h0,map_zero])
 have hu_pole:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) u=Δ:=by
  ext v
  rw[poleDivElem_apply hu0 v]
  have hle_val:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤WithZero.exp (Δ v):=by
   have hmem_rr:=imgSubmod_le_rrSpace hC h0S 1 uSub.2
   rw[Nat.cast_one,one_smul] at hmem_rr
   exact hmem_rr v
  by_cases hv:v∈Δ.support
  · have hnot_lt:¬ Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u<WithZero.exp (Δ v):=
     hu_avoid (some v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hv))
    have hval_eq:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u=WithZero.exp (Δ v):=
     le_antisymm hle_val (not_lt.mp hnot_lt)
    have hord_u:Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u= -Δ v:=by
     unfold Place.ord;rw[ite_eq_right hu0,hval_eq,WithZero.log_exp]
    have hnn:0≤Δ v:=poleDivOfSet_nonneg hC S v
    rw[hord_u,neg_neg,max_eq_right hnn]
  · have hΔ0:Δ v=0:=Finsupp.notMem_support_iff.mp hv
    rw[hΔ0] at hle_val ⊢
    have hord_nn:0≤Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=by
     have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp hle_val
     omega
    omega
 have hu_trans:∀f:Polynomial (RatFunc L),f≠0→ Polynomial.aeval (R:=RatFunc L) u f≠0:=by
  intro f hf0 hfu
  have hΔ0:Δ=0:=by
   rw[←hu_pole]
   ext v
   rw[poleDivElem_apply hu0 v,Finsupp.zero_apply]
   have hu_int:IsIntegral (RatFunc L) u:=isAlgebraic_iff_isIntegral.mp ⟨f,hf0,hfu⟩
   have hval_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u≤1:=by
    by_contra hgt
    have h1lt:1<Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u:=lt_of_not_ge hgt
    obtain⟨q,hq_mon,hq_ev⟩:=hu_int
    have hq_ev':q.aeval u=0:=hq_ev
    rw[Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,
     hq_mon.coeff_natDegree,map_one,one_mul] at hq_ev'
    have hun_eq:u^q.natDegree =
      - ∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i:=
     eq_neg_of_add_eq_zero_right hq_ev'
    have hval_un:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v (u^q.natDegree) =
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=map_pow _ _ _
    have hterm_lt:∀i∈Finset.range q.natDegree,
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun i hi=>by
     rw[map_mul,map_pow]
     have hc_le:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
       (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i))≤1:=by
      rcases eq_or_ne (q.coeff i) 0 with hc0 | hc0
      · simp[hc0]
      · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc0]
     have hpow_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^i <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=
      pow_lt_pow_right₀ h1lt (Finset.mem_range.mp hi)
     exact(mul_le_of_le_one_left' hc_le).trans_lt hpow_lt
    have hsum_lt:Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
      (∑i∈Finset.range q.natDegree,
       algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
      Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=by
     have hfin:∀s:Finset ℕ,(∀i∈s,
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree) →
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (∑i∈s,algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (q.coeff i)*u^i) <
       Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v u^q.natDegree:=fun s=>by
      induction s using Finset.induction_on with
      | empty=>
       intro _;rw[Finset.sum_empty,map_zero]
       exact zero_lt_one.trans_le (one_le_pow₀ h1lt.le)
      | insert a s ha ih=>
       intro hall
       rw[Finset.sum_insert ha]
       exact(Valuation.map_add _ _ _).trans_lt (max_lt
        (hall a (Finset.mem_insert_self a s))
        (ih fun i hi=>hall i (Finset.mem_insert_of_mem hi)))
     exact hfin _ hterm_lt
    rw[hun_eq,Valuation.map_neg] at hval_un
    exact ne_of_lt hsum_lt hval_un
   have:=(Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hu0 0).mp
    (by rwa[WithZero.exp_zero])
   omega
  have hz_ne:evalFX hC (MvPolynomial.X (3:Fin 4))≠0:=by
   intro h0
   have hmem:MvPolynomial.X (3:Fin 4)∈C:=(ker_evalFX hC).symm ▸ h0
   exact hC.dom_z Polynomial.X Polynomial.X_ne_zero (by simpa using hmem)
  have hz_pole_le:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
    (evalFX hC (MvPolynomial.X (3:Fin 4)))≤Δ:=fun v=>by
   rw[poleDivElem_apply hz_ne v,
    show Δ v=poleDivOfSet hC S v from rfl,poleDivOfSet_apply]
   have hmem:Finsupp.single (3:Fin 4) 1∈S.toFinite.toFinset:=
    S.toFinite.mem_toFinset.mpr h3S
   have hle:=Finset.le_sup (f:=fun m'=>
    (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
     (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hmem
   have hX3:MvPolynomial.monomial (Finsupp.single (3:Fin 4) 1) (1:BaseField) =
     MvPolynomial.X 3:=rfl
   rw[hX3] at hle
   have hleZ:=Int.ofNat_le.mpr hle
   omega
  have hdeg_z:Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC))
     (evalFX hC (MvPolynomial.X (3:Fin 4)))) =
    (Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):ℤ):=by
   rw[evalFX_X3,CurveRRConst7000.poleDivElem_X,
    CurveRR7000.deg_poleDivX (RatFunc L) (FiberX L (CurveK4 C hC))]
  have hdeg_le:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hz_pole_le
  rw[hΔ0,Divisor.deg_zero,hdeg_z] at hdeg_le
  have hd_pos:1≤Module.finrank (RatFunc (RatFunc L)) (FiberX L (CurveK4 C hC)):=by
   rw[FiberX.finrank_eq,CurveK4.finrank_K0_eq C hC];exact hC.deg_pos
  omega
 exact⟨u,uSub.2,hu_pole,hu_Dz,hu_trans⟩
private lemma transfer_fd_sep_of_ringEquiv{K₁ K₂:Type*} [Field K₁][Field K₂]
  (alg₁:Algebra (RatFunc (RatFunc L)) K₁)[Algebra (RatFunc (RatFunc L)) K₂](e:K₁ ≃+* K₂)
  (hcomm:∀r:RatFunc (RatFunc L),
   e (alg₁.algebraMap r)=algebraMap (RatFunc (RatFunc L)) K₂ r)
  (hfd: @FiniteDimensional (RatFunc (RatFunc L)) K₁ _ _ alg₁.toModule)
  (hsep: @Algebra.IsSeparable (RatFunc (RatFunc L)) K₁ _ _ alg₁):
  FiniteDimensional (RatFunc (RatFunc L)) K₂∧Algebra.IsSeparable (RatFunc (RatFunc L)) K₂:=by
 let:Algebra (RatFunc (RatFunc L)) K₁:=alg₁
 let eA:K₁ ≃ₐ[RatFunc (RatFunc L)] K₂:=
  { toRingEquiv:=e
    commutes':=hcomm }
 refine⟨eA.toLinearEquiv.finiteDimensional,⟨fun x=> ?_⟩⟩
 have hsep_x:(minpoly (RatFunc (RatFunc L)) (eA.symm x)).Separable:=
  Algebra.IsSeparable.isSeparable (RatFunc (RatFunc L)) (eA.symm x)
 have heq_mp:minpoly (RatFunc (RatFunc L)) (eA.symm x)=minpoly (RatFunc (RatFunc L)) x:=
  minpoly.algEquiv_eq eA.symm x
 change (minpoly (RatFunc (RatFunc L)) x).Separable
 rwa[←heq_mp]
private lemma affineHilbertFunction_lower_bound{S:Set (Fin 4 →₀ ℕ)} [Finite S]
  (h0S:(0:Fin 4 →₀ ℕ)∈S)(hsingleS:∀i:Fin 4,Finsupp.single i 1∈S):
  let eDeg:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)).toNat
  ∃M₁:ℕ, ∀N:ℕ,M₁≤N →
   (eDeg:ℚ)*((N:ℚ)-(M₁:ℚ)) ≤
    (MvPolynomial.affineHilbertFunction
     (C.comap (MvPolynomial.monomialMap BaseField S)) N:ℚ):=by
 intro eDeg
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 obtain⟨u,hu_img1,hu_pole,hu_Dz,hu_trans⟩:=
  exists_generic_separating_elem hC h0S (hsingleS 3)
 let φu:Polynomial (RatFunc L) →+* FiberX L (CurveK4 C hC):=
  (Polynomial.aeval (R:=RatFunc L) u).toRingHom
 have hφu_inj:Function.Injective φu:=by
  rw[injective_iff_map_eq_zero];intro f hf;by_contra hf0;exact hu_trans f hf0 hf
 let ιu:RatFunc (RatFunc L) →+* FiberX L (CurveK4 C hC):=IsFractionRing.lift hφu_inj
 obtain⟨hfd_u,hsep_u⟩:=isSeparable_over_element_of_derZ_ne_zero hC u hu_trans hu_Dz
 let K_u:=FiberOverElem hC u hu_trans
 obtain⟨hfd_Ku,hsep_Ku⟩:=transfer_fd_sep_of_ringEquiv ιu.toAlgebra
  (FiberOverElem.ringEquivFX hC u hu_trans).symm (fun _=>rfl) hfd_u hsep_u
 have hfinrank_u:(Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  change (Module.finrank (RatFunc (RatFunc L)) K_u:ℤ) =
   Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet hC S)
  rw[←hu_pole]
  let eId:FiberX L (CurveK4 C hC) ≃ₐ[RatFunc L] K_u:=
   { toRingEquiv:=(FiberOverElem.ringEquivFX hC u hu_trans).symm
     commutes':=fun c=>(FiberOverElem.ringEquivFX hC u hu_trans).injective (by
      change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c =
       IsFractionRing.lift hφu_inj
        (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (Polynomial.C c))
      rw[IsFractionRing.lift_algebraMap hφu_inj]
      simp[φu]) }
  have hu_eq_X:eId u=algebraMap (RatFunc (RatFunc L)) K_u (RatFunc.X:RatFunc (RatFunc L)):=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   change u=IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) Polynomial.X)
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   simp[φu]
  exact(CurveRRConst7000.deg_poleDivElem_eq_finrank
   (F:=RatFunc L) (K₁:=FiberX L (CurveK4 C hC)) (K₂:=K_u) eId u hu_eq_X).symm
 have hfinrank_u_nat:Module.finrank (RatFunc (RatFunc L)) K_u=eDeg:=by omega
 have:Module.Free (RatFunc (RatFunc L)) K_u:=
  Module.Free.of_divisionRing (RatFunc (RatFunc L)) K_u
 let bU:=Module.finBasis (RatFunc (RatFunc L)) K_u
 have hfrac_KX:∀y:FiberX L (CurveK4 C hC),
   ∃(a s:Poly4),evalFX hC s≠0∧y*evalFX hC s=evalFX hC a:=by
  intro y
  obtain⟨g,hg⟩:=Ideal.Quotient.mk_surjective ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val
  let:Algebra Poly4 Poly3Z:=toPoly3Z.toAlgebra
  have:IsLocalization poly4SubmonoidZ Poly3Z:=isLocalization_poly3Z
  obtain⟨⟨a,⟨s,f,hf,rfl⟩⟩,hgs⟩:=IsLocalization.surj poly4SubmonoidZ g
  have hs_ne:evalFX hC (Polynomial.aeval (MvPolynomial.X 3) f)≠0:=by
   intro h0
   have hmem:Polynomial.aeval (MvPolynomial.X 3) f∈C:=by
    rw[←ker_evalFX hC];exact h0
   exact hC.dom_z f hf hmem
  refine⟨a,Polynomial.aeval (MvPolynomial.X 3) f,hs_ne, ?_⟩
  apply(TameJung7000.toFX L (CurveK4 C hC)).symm.injective
  rw[map_mul]
  apply CurveK4.equivQuot C hC |>.injective
  change ((TameJung7000.toFX L (CurveK4 C hC)).symm y).val *
    Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) f)) =
   Ideal.Quotient.mk (C.map toPoly3Z) (toPoly3Z a)
  rw[←hg, ←map_mul]
  exact congr_arg (Ideal.Quotient.mk (C.map toPoly3Z)) hgs
 choose numB denB hdenB_ne hdenB_eq using
  fun j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)=>hfrac_KX (bU j).val
 let gPoly:Poly4:= ∏j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),denB j
 have hg_ne:evalFX hC gPoly≠0:=by
  rw[map_prod];exact Finset.prod_ne_zero_iff.mpr fun j _=>hdenB_ne j
 have hw_in_range:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃p:Poly4,evalFX hC p=evalFX hC gPoly*(bU j).val:=fun j=>by
  refine⟨numB j * ∏i∈Finset.univ.erase j,denB i, ?_⟩
  have hg_sp:gPoly=denB j * ∏i∈Finset.univ.erase j,denB i:=
   (Finset.mul_prod_erase Finset.univ denB (Finset.mem_univ j)).symm
  rw[hg_sp,map_mul,map_mul,mul_comm (evalFX hC (denB j)),mul_assoc,
   mul_comm (evalFX hC (denB j)),hdenB_eq j,mul_comm]
 choose pB hpB using hw_in_range
 have hlift_deg:∀j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
   ∃M:ℕ,evalFX hC (pB j)∈imgSubmod hC S M:=fun j=>by
  obtain⟨q,hq⟩:=MvPolynomial.monomialMap_surjective hsingleS (pB j)
  refine⟨q.totalDegree,Ideal.Quotient.mk I_S q,MvPolynomial.mk_mem_quotientDegreeLE le_rfl, ?_⟩
  rw[ιQMap_mk,hq]
 choose degB hdegB using hlift_deg
 let M₁:ℕ:=Finset.univ.sup degB
 have himg_mono:∀{a b:ℕ},a≤b→imgSubmod hC S a≤ imgSubmod hC S b:=
  fun hab _ ⟨x,hx,hEq⟩=>⟨x,MvPolynomial.quotientDegreeLE_mono I_S hab hx,hEq⟩
 have himg_mul:∀{a b:ℕ} {x y:FiberX L (CurveK4 C hC)},
   x∈imgSubmod hC S a→y∈imgSubmod hC S b→x*y∈imgSubmod hC S (a+b):=by
  rintro a b _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact⟨x*y,MvPolynomial.mul_mem_quotientDegreeLE hx hy,map_mul _ x y⟩
 have hu_pow_mem:∀k:ℕ,u^k∈imgSubmod hC S k:=fun k=>by
  induction k with
  | zero=>
   rw[pow_zero]
   exact⟨1,MvPolynomial.one_mem_quotientDegreeLE I_S 0,map_one _⟩
  | succ k ih=>
   rw[pow_succ];exact himg_mul ih hu_img1
 refine⟨M₁,fun N hMN=> ?_⟩
 rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
 let K_span:=N-M₁
 let vec:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→imgSubmod hC S N:=
  fun ⟨k,j⟩=>
   ⟨u^(k:ℕ)*(evalFX hC gPoly*(bU j).val),by
    have h1:u^(k:ℕ)∈imgSubmod hC S (k:ℕ):=hu_pow_mem k
    have h2:evalFX hC gPoly*(bU j).val∈imgSubmod hC S M₁:=by
     rw[←hpB j]
     exact himg_mono (Finset.le_sup (f:=degB) (Finset.mem_univ j)) (hdegB j)
    exact himg_mono (by omega) (himg_mul h1 h2)⟩
 have hli:LinearIndependent (RatFunc L) vec:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  have hval0: ∑p:Fin K_span×Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c p) *
     (u^(p.1:ℕ)*(evalFX hC gPoly*(bU p.2).val))=0:=by
   have h:=congr_arg Subtype.val hc
   simpa[vec,Algebra.smul_def] using h
  have hfact:evalFX hC gPoly * ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=by
   rw[←hval0,Finset.mul_sum,Fintype.sum_prod_type_right]
   refine Finset.sum_congr rfl fun j _=> ?_
   rw[Finset.sum_mul,Finset.mul_sum]
   refine Finset.sum_congr rfl fun k _=>by ring
  have hsum0: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ)) *
     (bU j).val=0:=
   (mul_eq_zero.mp hfact).resolve_left hg_ne
  let q:Fin (Module.finrank (RatFunc (RatFunc L)) K_u)→ Polynomial (RatFunc L):=fun j=>
   ∑k:Fin K_span,Polynomial.monomial (k:ℕ) (c (k,j))
  have hq_eval:∀j,(algebraMap (RatFunc (RatFunc L)) K_u
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val =
    ∑k:Fin K_span,
     algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) (c (k,j))*u^(k:ℕ):=fun j=>by
   change IsFractionRing.lift hφu_inj
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))=_
   rw[IsFractionRing.lift_algebraMap hφu_inj]
   change Polynomial.aeval (R:=RatFunc L) u (q j)=_
   dsimp only[q];rw[map_sum]
   refine Finset.sum_congr rfl fun k _=>by rw[Polynomial.aeval_monomial]
  have hlin_u: ∑j:Fin (Module.finrank (RatFunc (RatFunc L)) K_u),
    (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))•bU j=0:=by
   apply(FiberOverElem.ringEquivFX hC u hu_trans).injective
   rw[map_sum,map_zero, ←hsum0]
   refine Finset.sum_congr rfl fun j _=> ?_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))*bU j).val=_
   change (algebraMap (RatFunc (RatFunc L)) K_u
     (algebraMap (Polynomial (RatFunc L)) (RatFunc (RatFunc L)) (q j))).val*(bU j).val=_
   rw[hq_eval j]
  have hq_zero:=Fintype.linearIndependent_iff.mp bU.linearIndependent _ hlin_u
  intro ⟨k,j⟩
  have hqj0:q j=0:=
   (map_eq_zero_iff _
    (IsFractionRing.injective (Polynomial (RatFunc L)) (RatFunc (RatFunc L)))).mp (hq_zero j)
  have hcoeff:=congr_arg (fun f:Polynomial (RatFunc L)=>f.coeff (k:ℕ)) hqj0
  rw[Polynomial.coeff_zero] at hcoeff
  dsimp only[q] at hcoeff
  rw[←Polynomial.lcoeff_apply,map_sum,Finset.sum_eq_single k] at hcoeff
  · simpa[Polynomial.lcoeff_apply] using hcoeff
  · intro k' _ hk'k
    have hne:(k':ℕ)≠(k:ℕ):=fun h=>hk'k (Fin.ext h)
    simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hne]
  · intro hnot;exact absurd (Finset.mem_univ k) hnot
 have:FiniteDimensional (RatFunc L) (imgSubmod hC S N):=
  Submodule.finiteDimensional_of_le (imgSubmod_le_rrSpace hC h0S N)
 have hcard_le:=hli.fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hfinrank_u_nat] at hcard_le
 have hnat:eDeg*(N-M₁)≤Module.finrank (RatFunc L) (imgSubmod hC S N):=by
  rwa[mul_comm] at hcard_le
 have hq:((eDeg*(N-M₁):ℕ):ℚ)≤(Module.finrank (RatFunc L) (imgSubmod hC S N):ℚ):=by
  exact_mod_cast hnat
 rwa[Nat.cast_mul,Nat.cast_sub hMN] at hq
theorem affineHilbertPolynomial_coeff_one_support4Cap{d t u w:ℕ}
  (hu:1≤u)(ht:1≤t)(hw:2≤w)(hd:1≤d):
  (MvPolynomial.affineHilbertPolynomial
   (C.comap (MvPolynomial.monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
    (poleDivOfSet hC (Support4Cap d t u w 1)):ℚ):=by
 let S:=Support4Cap d t u w 1
 let I_S:=C.comap (MvPolynomial.monomialMap BaseField S)
 let Δ:=poleDivOfSet hC S
 have h0S:(0:Fin 4 →₀ ℕ)∈S:=zero_mem_Support4Cap d t u w 1
 have hsingleS:∀i:Fin 4,Finsupp.single i 1∈S:=fun i=>by
  fin_cases i<;>simp[S,Support4Cap]<;>omega
 let:FiniteDimensional (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC))):=
  ConstFiber.finiteDimensional_constField (RatFunc L) (FiberX L (CurveK4 C hC))
 let rConst:ℕ:=Module.finrank (RatFunc L) (constField (RatFunc L) (FiberX L (CurveK4 C hC)))
 have hdeg_nonneg:0≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=by
  have h0:=Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDivOfSet_nonneg hC S)
  rwa[Divisor.deg_zero] at h0
 let eDeg:ℕ:=(Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ).toNat
 have heDeg_cast:(eDeg:ℤ)=Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) Δ:=
  Int.toNat_of_nonneg hdeg_nonneg
 have hhi_bound:∀N:ℕ,(MvPolynomial.affineHilbertFunction I_S N:ℚ) ≤
   (eDeg:ℚ)*(N:ℚ)+(rConst:ℚ):=fun N=>by
  rw[finrank_imgSubmod_eq_affineHilbertFunction hC S N]
  have hle1:Module.finrank (RatFunc L) (imgSubmod hC S N) ≤
    Module.finrank (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):=
   Submodule.finrank_mono (imgSubmod_le_rrSpace hC h0S N)
  have hle2:=finrank_rrSpace_le_deg_add_constRank
   (F:=RatFunc L) (K:=FiberX L (CurveK4 C hC)) (D:=(N:ℤ)•Δ)
   (smul_nonneg (Nat.cast_nonneg N) (poleDivOfSet_nonneg hC S))
  rw[Divisor.deg_smul, ←heDeg_cast] at hle2
  have hZ:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
    (eDeg:ℤ)*(N:ℤ)+(rConst:ℤ):=by
   have:(Module.finrank (RatFunc L) (imgSubmod hC S N):ℤ) ≤
     (Module.finrank (RatFunc L)
      (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) ((N:ℤ)•Δ)):ℤ):=
    Int.ofNat_le.mpr hle1
   linarith
  exact_mod_cast hZ
 obtain⟨M₁,hlo_bound⟩:=affineHilbertFunction_lower_bound hC h0S hsingleS
 obtain⟨N_hilb,hN_hilb⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial I_S
 have hcoeff1:=poly_coeff_one_eq_of_linear_sandwich
  (MvPolynomial.affineHilbertPolynomial I_S) eDeg M₁ rConst (max N_hilb M₁)
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hlo_bound N (le_of_max_le_right hN))
  (fun N hN=>by
   rw[hN_hilb N (le_of_max_le_left hN)]
   exact hhi_bound N)
 rw[hcoeff1, ←heDeg_cast]
 exact_mod_cast rfl
theorem deg4Cap_eq_poleDiv4Cap_deg:
  deg4Cap C L0 =
   (Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):ℚ):=by
 unfold deg4Cap
 rw[affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   affineHilbertPolynomial_coeff_one_support4Cap hC (by omega) (by omega) (by omega) (by omega),
   ←Int.cast_sub, ←Divisor.deg_sub,poleDivOfSet_sub_eq_poleDiv4Cap hC]
theorem one_le_deg_poleDiv4Cap:
  1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC)) (poleDiv4Cap hC):=by
 let Yk:FiberX L (CurveK4 C hC):=evalFX hC (MvPolynomial.X (0:Fin 4))
 have hYk_ne:Yk≠0:=fun h0=>
  hC.dom_Y Polynomial.X Polynomial.X_ne_zero (by
   rw[←ker_evalFX hC,RingHom.mem_ker,Polynomial.aeval_X];exact h0)
 have hY_in_S:Finsupp.single (0:Fin 4) 1∈Support4Cap L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0:=by
  have:=hC.cap_pos;simp[Support4Cap];omega
 have hle:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk≤poleDiv4Cap hC:=fun v=>by
  rw[poleDivElem_apply hYk_ne v,poleDiv4Cap,poleDivOfSet_apply]
  have hm:=(Support4Cap_finite L0.1 L0.2.1 L0.2.2.1 L0.2.2.2 0).mem_toFinset.mpr hY_in_S
  have hsup:=Finset.le_sup (f:=fun m'=>
   (max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v
    (evalFX hC (MvPolynomial.monomial m' 1)))).toNat) hm
  have hX0:MvPolynomial.monomial (Finsupp.single (0:Fin 4) 1) (1:BaseField) =
    MvPolynomial.X 0:=rfl
  rw[hX0] at hsup
  have hsupZ:(((max 0 (-Place.ord (RatFunc L) (FiberX L (CurveK4 C hC)) v Yk)).toNat:ℕ):ℤ) ≤
    _:=Int.ofNat_le.mpr hsup
  omega
 have hY_pole_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
   (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
  by_contra hlt;push Not at hlt
  have hnn:0≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk:=fun v=>by
   rw[Finsupp.zero_apply,poleDivElem_apply hYk_ne v];omega
  have h0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk=0:=by
   ext v
   by_contra hne
   have hne':poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v≠0:=by simpa using hne
   have hpos:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v:=by
    have:=hnn v;rw[Finsupp.zero_apply] at this;omega
   have hdeg_pos:1≤Divisor.deg (RatFunc L) (FiberX L (CurveK4 C hC))
     (poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk):=by
    unfold Divisor.deg
    rw[Finsupp.sum]
    have hv_mem:v∈(poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk).support:=
     Finsupp.mem_support_iff.mpr hne'
    have hterm:1≤poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) v:ℤ):=
     one_le_mul_of_one_le_of_one_le hpos
      (by exact_mod_cast Place.deg_pos (RatFunc L) (FiberX L (CurveK4 C hC)) v)
    have hsum_ge:=Finset.single_le_sum
     (f:=fun w=>poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk w *
      (Place.deg (RatFunc L) (FiberX L (CurveK4 C hC)) w:ℤ))
     (fun w _=>mul_nonneg (hnn w) (Nat.cast_nonneg _)) hv_mem
    linarith
   omega
  have hYk_rr0:Yk∈rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:=fun v=>by
   have hv0:poleDivElem (RatFunc L) (FiberX L (CurveK4 C hC)) Yk v=0:=by rw[h0];rfl
   rw[poleDivElem_apply hYk_ne v] at hv0
   rw[Finsupp.zero_apply,
    Place.val_le_exp_iff (RatFunc L) (FiberX L (CurveK4 C hC)) v hYk_ne 0]
   omega
  have hYk_alg:IsAlgebraic (RatFunc L) Yk:=by
   let A0:Subalgebra (RatFunc L) (FiberX L (CurveK4 C hC)):=
    { carrier:=
       (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0:Set (FiberX L (CurveK4 C hC)))
      add_mem':=(rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0).add_mem
      one_mem':=fun v=>by simp
      mul_mem':=fun hf hg=>by
       simpa using rrSpace_mul_mem (RatFunc L) (FiberX L (CurveK4 C hC)) hf hg
      algebraMap_mem':=fun c v=>by
       change Place.val (RatFunc L) (FiberX L (CurveK4 C hC)) v
        (algebraMap (RatFunc L) (FiberX L (CurveK4 C hC)) c)≤WithZero.exp 0
       rw[WithZero.exp_zero]
       rcases eq_or_ne c 0 with rfl | hc
       · simp
       · rw[Place.val_algebraMap_F (RatFunc L) (FiberX L (CurveK4 C hC)) v hc] }
   have:FiniteDimensional (RatFunc L) A0:=
    inferInstanceAs
     (FiniteDimensional (RatFunc L) (rrSpace (RatFunc L) (FiberX L (CurveK4 C hC)) 0))
   exact(IsIntegral.map A0.val (Algebra.IsIntegral.isIntegral (⟨Yk,hYk_rr0⟩:A0))).isAlgebraic
  obtain⟨f,hf0,hfev⟩:=hYk_alg
  let fB:Polynomial BaseField:=f.map baseFieldEquivRatFunc.symm.toRingHom
  have hfB0:fB≠0:=fun hzero=>
   hf0 (Polynomial.map_injective _ baseFieldEquivRatFunc.symm.injective
    (by simpa[fB] using hzero))
  have hev_all:∀g:Polynomial (RatFunc L),
    evalFX hC (Polynomial.aeval (MvPolynomial.X (0:Fin 4))
      (g.map baseFieldEquivRatFunc.symm.toRingHom)) =
     Polynomial.aeval (R:=RatFunc L) Yk g:=fun g=>by
   induction g using Polynomial.induction_on' with
   | add g₁ g₂ h₁ h₂=>rw[Polynomial.map_add,map_add,map_add,map_add,h₁,h₂]
   | monomial n c=>
    rw[Polynomial.map_monomial,Polynomial.aeval_monomial,Polynomial.aeval_monomial,
     map_mul,map_pow,MvPolynomial.algebraMap_eq,evalFX_C]
    change algebraMap (RatFunc L) (FiberX L (CurveK4 C hC))
      (baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm c))*Yk^n=_
    rw[AlgEquiv.apply_symm_apply]
  have hmemC:Polynomial.aeval (MvPolynomial.X (0:Fin 4)) fB∈C:=by
   rw[←ker_evalFX hC,RingHom.mem_ker,hev_all f,hfev]
  exact hC.dom_Y fB hfB0 hmemC
 exact le_trans hY_pole_pos (Divisor.deg_mono (RatFunc L) (FiberX L (CurveK4 C hC)) hle)
end ForFixedCurve
end Deg4CapBridge
end
end Bezoutian4Cap7014
end

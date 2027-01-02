-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart060
import ProximityPrize.SubmissionLower.LegacyPart061
import Mathlib.RingTheory.Polynomial.Basic
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace lwC
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Polynomial
open Polynomial
open IsLocalRing
open k4t
open gfm
open gfm.ProjModel
open gfq
open gfn
open k8T
open gfo
open ge0
open lcD
open gfs
open geV
open lvB
open lvN
open lv3
section DominanceAndPlaces
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
lemma lwN{S' S:k6J C K}
  (hdom:k73 S'.toProjModel S.toProjModel){f:K}(hno:lgd S f):
  lgd S' f:=fun Q=>by
 rcases hno (k8B hdom Q) with hf | hfinv
 · exact Or.inl (k8D hdom Q hf)
 · exact Or.inr (k8D hdom Q hfinv)
lemma lwG(S:k6J C K)
  (P:S.toProjModel.k6E)(W_O:Subalgebra C K)
  [IsDiscreteValuationRing W_O][IsFractionRing W_O K]
  (hPW:P.1≤W_O)
  {x_out:P.1}(hx_mP:x_out∈maximalIdeal P.1)
  (hx_not_mW:(⟨x_out.1,hPW x_out.2⟩:W_O)∉maximalIdeal W_O):
  ∃W_S:S.toProjModel.gfg,W_S.1=W_O:=by
 rcases S.toProjModel.k7j W_O with ⟨P_W,hdom_PW⟩ | ⟨D,hdom_D⟩
 ·
  exfalso
  have hP_eq:P=P_W:=by
   obtain⟨j₁,m₁,hm₁,hP₁⟩:=P.2
   obtain⟨j₂,m₂,hm₂,hP₂⟩:=P_W.2
   have hA1_le_P:S.toProjModel.k6K j₁≤P.1:=
    hP₁.symm ▸ @k7z C K _ _ _ (S.toProjModel.k6K j₁) m₁ hm₁.isPrime
   have hA2_le_PW:S.toProjModel.k6K j₂≤P_W.1:=
    hP₂.symm ▸ @k7z C K _ _ _ (S.toProjModel.k6K j₂) m₂ hm₂.isPrime
   let r:K:=S.toProjModel.coords j₂/S.toProjModel.coords j₁
   let rinv:K:=S.toProjModel.coords j₁/S.toProjModel.coords j₂
   have hr_P:r∈P.1:=hA1_le_P (S.toProjModel.k7X j₂ j₁)
   have hrinv_PW:rinv∈P_W.1:=hA2_le_PW (S.toProjModel.k7X j₁ j₂)
   have hr_mul:r*rinv=1:=by
    dsimp only[r,rinv]
    field_simp [S.toProjModel.k6P j₁,S.toProjModel.k6P j₂]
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
     have hrinv0:rinv≠0:=div_ne_zero (S.toProjModel.k6P j₁) (S.toProjModel.k6P j₂)
     exact mul_right_cancel₀ hrinv0 (h1.trans hr_mul.symm)
    exact hu_eq ▸ u.2
   have hA1_le_PW:S.toProjModel.k6K j₁≤P_W.1:=by
    show Algebra.adjoin C (Set.range fun i=>S.toProjModel.coords i/S.toProjModel.coords j₁)≤P_W.1
    rw[Algebra.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    dsimp only
    have hEq:S.toProjModel.coords i/S.toProjModel.coords j₁ =
      (S.toProjModel.coords i/S.toProjModel.coords j₂)*r:=by
     dsimp only[r];field_simp [S.toProjModel.k6P j₁,S.toProjModel.k6P j₂]
    rw[hEq]
    exact P_W.1.mul_mem (hA2_le_PW (S.toProjModel.k7X i j₂)) hr_PW
   obtain⟨hm₁',hP₁_loc⟩:=P.k7a j₁ hA1_le_P
   obtain⟨hm₂',hP₂_loc⟩:=P_W.k7a j₁ hA1_le_PW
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
  have hyinv_D:y⁻¹∈D.1:=(k69 D.1).mem_or_inv_mem y |>.resolve_left hy_not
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
def lwD{S:k6J C K}(D_j:S.toProjModel.gfg)
  (P:S.toProjModel.k6E)(hPD:P.k7O D_j)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  (v:ge2.Place C (IsLocalRing.ResidueField D_j.1)):Prop:=
 (∀a:P.1,ge2.Place.val C (IsLocalRing.ResidueField D_j.1) v
  (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩)≤1) ∧
 (∀a:P.1,a∈maximalIdeal P.1→ ge2.Place.val C (IsLocalRing.ResidueField D_j.1) v
  (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩)<1)
lemma lwF{S:k6J C K}(D_j:S.toProjModel.gfg)
  {P₁ P₂:S.toProjModel.k6E}{hP₁D:P₁.k7O D_j}{hP₂D:P₂.k7O D_j}
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  {v:ge2.Place C (IsLocalRing.ResidueField D_j.1)}
  (h1:lwD D_j P₁ hP₁D v)(h2:lwD D_j P₂ hP₂D v):
  P₁=P₂:=by
 let L:=IsLocalRing.ResidueField D_j.1
 obtain⟨j₁,m₁,hm₁,hP₁⟩:=P₁.2
 obtain⟨j₂,m₂,hm₂,hP₂⟩:=P₂.2
 have hA1_le_P1:S.toProjModel.k6K j₁≤P₁.1:=
  hP₁.symm ▸ @k7z C K _ _ _ (S.toProjModel.k6K j₁) m₁ hm₁.isPrime
 have hA2_le_P2:S.toProjModel.k6K j₂≤P₂.1:=
  hP₂.symm ▸ @k7z C K _ _ _ (S.toProjModel.k6K j₂) m₂ hm₂.isPrime
 let r:K:=S.toProjModel.coords j₂/S.toProjModel.coords j₁
 let rinv:K:=S.toProjModel.coords j₁/S.toProjModel.coords j₂
 have hr_P1:r∈P₁.1:=hA1_le_P1 (S.toProjModel.k7X j₂ j₁)
 have hrinv_P2:rinv∈P₂.1:=hA2_le_P2 (S.toProjModel.k7X j₁ j₂)
 have hr_mul:r*rinv=1:=by
  dsimp only[r,rinv]
  field_simp [S.toProjModel.k6P j₁,S.toProjModel.k6P j₂]
 have hres_mul:IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩*IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩=1:=by
  rw[←map_mul];exact(congr_arg (IsLocalRing.residue D_j.1) (Subtype.ext hr_mul)).trans (map_one _)
 have hval_r_le:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩)≤1:=h1.1 ⟨r,hr_P1⟩
 have hval_rinv_le:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)≤1:=h2.1 ⟨rinv,hrinv_P2⟩
 have hval_prod:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩) *
   ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)=1:=by
  rw[←map_mul,hres_mul,map_one]
 have hrinv_not_mP2:(⟨rinv,hrinv_P2⟩:P₂.1)∉maximalIdeal P₂.1:=fun hmem=>by
  have hlt:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)<1:=
   h2.2 ⟨rinv,hrinv_P2⟩ hmem
  have hprod_lt:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨r,hP₁D hr_P1⟩) *
    ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨rinv,hP₂D hrinv_P2⟩)<1:=
   (mul_le_mul_of_nonneg_right hval_r_le zero_le).trans_lt (by simpa using hlt)
  exact lt_irrefl 1 (hval_prod ▸ hprod_lt)
 have hr_P2:r∈P₂.1:=by
  have hinv_u:IsUnit (⟨rinv,hrinv_P2⟩:P₂.1):=by
   by_contra hnu;exact hrinv_not_mP2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hinv_u.exists_left_inv
  have hu_eq:u.1=r:=by
   have h1':u.1*rinv=1:=congr_arg Subtype.val hu
   have hrinv0:rinv≠0:=div_ne_zero (S.toProjModel.k6P j₁) (S.toProjModel.k6P j₂)
   exact mul_right_cancel₀ hrinv0 (h1'.trans hr_mul.symm)
  exact hu_eq ▸ u.2
 have hA1_le_P2:S.toProjModel.k6K j₁≤P₂.1:=by
  show Algebra.adjoin C (Set.range fun i=>S.toProjModel.coords i/S.toProjModel.coords j₁)≤P₂.1
  rw[Algebra.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  dsimp only
  have hEq:S.toProjModel.coords i/S.toProjModel.coords j₁ =
    (S.toProjModel.coords i/S.toProjModel.coords j₂)*r:=by
   dsimp only[r];field_simp [S.toProjModel.k6P j₁,S.toProjModel.k6P j₂]
  rw[hEq]
  exact P₂.1.mul_mem (hA2_le_P2 (S.toProjModel.k7X i j₂)) hr_P2
 obtain⟨hm₁',hP₁_loc⟩:=P₁.k7a j₁ hA1_le_P1
 obtain⟨hm₂',hP₂_loc⟩:=P₂.k7a j₁ hA1_le_P2
 have hm_eq:(maximalIdeal P₁.1).comap (Subalgebra.inclusion hA1_le_P1).toRingHom =
   (maximalIdeal P₂.1).comap (Subalgebra.inclusion hA1_le_P2).toRingHom:=by
  refine hm₁'.eq_of_le hm₂'.ne_top fun a ha=> ?_
  have hlt1:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩)<1:=
   h1.2 ⟨a.1,hA1_le_P1 a.2⟩ ha
  let c₂:C:=P₂.ev ⟨a.1,hA1_le_P2 a.2⟩
  have hsub_m2:(⟨a.1,hA1_le_P2 a.2⟩:P₂.1)-algebraMap C P₂.1 c₂∈maximalIdeal P₂.1:=
   P₂.k72 ⟨a.1,hA1_le_P2 a.2⟩
  have hlt2:ge2.Place.val C L v (IsLocalRing.residue D_j.1 ⟨a.1,hP₁D (hA1_le_P1 a.2)⟩ -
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
   have hlt_c:ge2.Place.val C L v (algebraMap C L c₂)<1:=by
    rw[hrew];exact(Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
   rw[ge2.Place.k4h C L v hc2] at hlt_c
   exact lt_irrefl 1 hlt_c
  exact(ProjModel.k6E.k7c P₂ ⟨a.1,hA1_le_P2 a.2⟩).mp hc2_zero
 apply Subtype.ext
 rw[hP₁_loc,hP₂_loc];congr 1
lemma lwO[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  {S S₁:k6J C K}
  (hdom:k73 S₁.toProjModel S.toProjModel)
  (D_j:S.toProjModel.gfg)(hnoZ₁:lgd S₁ (zk C K))
  (P₁:S₁.toProjModel.k6E)
  (hP₁D:P₁.k7O (laa S₁ S hdom D_j))
  (hm1:k9H P₁.1 (kZy S₁ P₁ (laa S₁ S hdom D_j))=1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]:
  let D₁:=laa S₁ S hdom D_j
  let hD₁_val:D₁.1=D_j.1:=lad S₁ S hdom D_j
  let hPD:(k8B hdom P₁).k7O D_j:=
   (k8D hdom P₁).trans (hD₁_val ▸ hP₁D)
  ∃v:ge2.Place C (IsLocalRing.ResidueField D_j.1),
   lwD D_j (k8B hdom P₁) hPD v ∧
   (∀a:P₁.1,a≠0→ S₁.k7P D₁ a.1=0 →
    ge2.Place.ord C (IsLocalRing.ResidueField D_j.1) v
     (IsLocalRing.residue D_j.1 ⟨a.1,hD₁_val ▸ hP₁D a.2⟩) =
    (k4t.k4H P₁.1 a (kZy S₁ P₁ D₁):ℤ)):=by
 dsimp only
 let L:=IsLocalRing.ResidueField D_j.1
 let D₁:=laa S₁ S hdom D_j
 have hD₁_val:D₁.1=D_j.1:=lad S₁ S hdom D_j
 have hPD:(k8B hdom P₁).k7O D_j:=(k8D hdom P₁).trans (hD₁_val ▸ hP₁D)
 obtain⟨S_sm,hdom_sm,hsm,_,_,_,hover⟩:=lvF S₁ D₁ hnoZ₁
 let D_sm:=laa S_sm S₁ hdom_sm D₁
 have hDsm_val:D_sm.1=D_j.1:=(lad S_sm S₁ hdom_sm D₁).trans hD₁_val
 have hplace_bij_aux:∀(D':S_sm.toProjModel.gfg) (hD:D'.1=D_j.1),lcC S_sm D' →
   ∃e:{Q:S_sm.toProjModel.k6E // Q.k7O D'} ≃ ge2.Place C L,
    ∀(Q:{Q:S_sm.toProjModel.k6E // Q.k7O D'}) (a:Q.1.1),
     a≠0→ S_sm.k7P D' a.1=0 →
     (k4t.k4H Q.1.1 a (kZy S_sm Q.1 D'):ℤ) =
      ge2.Place.ord C L (e Q) (IsLocalRing.residue D_j.1 ⟨a.1,hD ▸ Q.2 a.2⟩):=by
  intro D' hD hsmD
  cases D' with
  | mk R' hR'=>
   dsimp only at hD;subst hD
   obtain⟨e,_,hlen⟩:=lcD.lc4 S_sm ⟨D_j.1,hR'⟩ hsmD
   exact⟨e,hlen⟩
 obtain⟨e,he_len⟩:=hplace_bij_aux D_sm hDsm_val hsm
 obtain⟨overP,_,hsum_len⟩:=hover P₁ hP₁D
 obtain⟨t,hmax_t⟩:=lcJ hm1
 have ht_mP:t∈maximalIdeal P₁.1:=hmax_t.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
 have ht_ne0:t≠0:=
  (k4s.k4P (by rwa[Set.pair_comm])).1
 have ht_ord:S₁.k7P D₁ t.1=0:=by
  have hnn:0≤S₁.k7P D₁ t.1:=
   (k64 D₁.1 (fun h=>ht_ne0 (Subtype.ext h))).mpr (hP₁D t.2)
  by_contra hne0
  have hpos:0<S₁.k7P D₁ t.1:=by omega
  have hm:t∈(maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁D).toRingHom:=
   ((k67 D₁.1 (fun h=>ht_ne0 (Subtype.ext h))).mp hpos).2
  rw[k8z S₁ P₁ D₁ hP₁D] at hm
  exact(k4s.k4P hmax_t).2.2.1 hm
 have ht_len1:k4t.k4H P₁.1 t (kZy S₁ P₁ D₁)=1:=by
  rw[k4t.k4I];exact k4t.k4K hmax_t
 have hsum_t: ∑Q∈overP,
   (k4t.k4H Q.1.1
    ⟨t.1,(Q.2.2 ▸ k8D hdom_sm Q.1) t.2⟩ (kZy S_sm Q.1 D_sm):ℤ)=1:=by
  rw[hsum_len t ht_ne0 ht_ord,ht_len1];rfl
 have hterm_pos:∀Q∈overP,(1:ℤ) ≤
   (k4t.k4H Q.1.1
    ⟨t.1,(Q.2.2 ▸ k8D hdom_sm Q.1) t.2⟩ (kZy S_sm Q.1 D_sm):ℤ):=fun Q _=>by
  have hle_Q:P₁.1≤Q.1.1:=by have h:=k8D hdom_sm Q.1;rwa[Q.2.2] at h
  have hdom_Q:=ProjModel.k6E.k7t P₁ Q.1 hle_Q
  let tQ:Q.1.1:=⟨t.1,hle_Q t.2⟩
  have htQ_m:tQ∈maximalIdeal Q.1.1:=hdom_Q.2 t ht_mP
  have htQ_ne0:tQ≠0:=fun h=>ht_ne0 (Subtype.ext (by simpa[tQ] using congr_arg Subtype.val h))
  have htQ_ord:S_sm.k7P D_sm tQ.1=0:=by
   rw[laW (lad S_sm S₁ hdom_sm D₁)];exact ht_ord
  have hcop:=lsp S_sm D_sm Q.2.1 htQ_ne0 htQ_ord
  have hI_le:Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1)≤ maximalIdeal Q.1.1:=by
   rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
   exact⟨htQ_m,IsLocalRing.le_maximalIdeal
    (k8z S_sm Q.1 D_sm Q.2.1 ▸ (k8H S_sm Q.1 D_sm Q.2.1).1).ne_top
    (Ideal.subset_span rfl)⟩
  have hne_top:Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1)≠ ⊤ := fun htop=>
   (IsLocalRing.maximalIdeal.isMaximal Q.1.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
  have hlen_ne:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1))≠ ⊤ :=
   k4t.k4G htQ_ne0 hcop
  have hnt:Nontrivial (Q.1.1 ⧸ Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1)):=
   Ideal.Quotient.nontrivial_iff.mpr hne_top
  have hne0:Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1))≠0:=
   ne_of_gt (Module.length_pos_iff.mpr hnt)
  have htoNat:(Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1))).toNat≠0:=
   fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
  change (1:ℤ)≤((Module.length Q.1.1 (Q.1.1 ⧸ Ideal.span ({tQ,kZy S_sm Q.1 D_sm}:Set Q.1.1))).toNat:ℤ)
  omega
 have hcard_eq_one:overP.card=1:=by
  have hle1:(overP.card:ℤ)≤1:=by
   calc (overP.card:ℤ)= ∑_∈overP,(1:ℤ):=by simp
    _≤ ∑Q∈overP,(k4t.k4H Q.1.1
       ⟨t.1,(Q.2.2 ▸ k8D hdom_sm Q.1) t.2⟩ (kZy S_sm Q.1 D_sm):ℤ):=
      Finset.sum_le_sum hterm_pos
    _=1:=hsum_t
  have hne:overP.Nonempty:=by
   by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.sum_empty] at hsum_t
   exact zero_ne_one hsum_t
  have hge1:1≤overP.card:=Finset.one_le_card.mpr hne
  omega
 obtain⟨Q₀,hover_eq⟩:=Finset.card_eq_one.mp hcard_eq_one
 let v:ge2.Place C L:=e ⟨Q₀.1,Q₀.2.1⟩
 have hord_eq:∀a:P₁.1,a≠0→ S₁.k7P D₁ a.1=0 →
   ge2.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hD₁_val ▸ hP₁D a.2⟩) =
   (k4t.k4H P₁.1 a (kZy S₁ P₁ D₁):ℤ):=fun a ha0 ha_ord=>by
  have hsum_a:=hsum_len a ha0 ha_ord
  rw[hover_eq,Finset.sum_singleton] at hsum_a
  rw[←hsum_a]
  let aQ:Q₀.1.1:=⟨a.1,(Q₀.2.2 ▸ k8D hdom_sm Q₀.1) a.2⟩
  have haQ_ne0:aQ≠0:=fun h=>ha0 (Subtype.ext (by simpa[aQ] using congr_arg Subtype.val h))
  have haQ_ord:S_sm.k7P D_sm aQ.1=0:=by
   rw[laW (lad S_sm S₁ hdom_sm D₁)];exact ha_ord
  exact(he_len ⟨Q₀.1,Q₀.2.1⟩ aQ haQ_ne0 haQ_ord).symm
 refine⟨v,⟨?_, ?_⟩,hord_eq⟩
 · intro a
   let a₁:P₁.1:=⟨a.1,k8D hdom P₁ a.2⟩
   by_cases hres0:IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
   · rw[hres0,map_zero];exact bot_le
   · have ha₁_ne0:a₁≠0:=fun h0=>hres0 (by
      have h1:a.1=0:=congr_arg Subtype.val h0
      change IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
      rw[show(⟨a.1,hPD a.2⟩:D_j.1)=0 from Subtype.ext h1,map_zero])
     have ha₁_ord:S₁.k7P D₁ a₁.1=0:=by
      have hnn:0≤S₁.k7P D₁ a₁.1:=(k64 D₁.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
      by_contra hne0
      have hpos:0<S.k7P D_j a.1:=by
       have:0<S₁.k7P D₁ a₁.1:=by omega
       rwa[laW hD₁_val] at this
      have hm:=((k67 D_j.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mp hpos).2
      exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
     have hord_nn:0≤ge2.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩):=by
      rw[hord_eq a₁ ha₁_ne0 ha₁_ord];exact Nat.cast_nonneg _
     rw[ge2.Place.ggk C L v hres0, ←WithZero.exp_zero,WithZero.exp_le_exp]
     omega
 · intro a ha_m
   let a₁:P₁.1:=⟨a.1,k8D hdom P₁ a.2⟩
   have ha₁_m:a₁∈maximalIdeal P₁.1:=
    (ProjModel.k6E.k7t (k8B hdom P₁) P₁ (k8D hdom P₁)).2 a ha_m
   by_cases hres0:IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩=0
   · rw[hres0,map_zero];exact zero_lt_one
   · have ha₁_ne0:a₁≠0:=fun h0=>hres0 (by
      have h1:a.1=0:=congr_arg Subtype.val h0
      rw[show(⟨a.1,hPD a.2⟩:D_j.1)=0 from Subtype.ext h1,map_zero])
     have ha₁_ord:S₁.k7P D₁ a₁.1=0:=by
      have hnn:0≤S₁.k7P D₁ a₁.1:=(k64 D₁.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mpr (hP₁D a₁.2)
      by_contra hne0
      have hpos:0<S.k7P D_j a.1:=by
       have:0<S₁.k7P D₁ a₁.1:=by omega
       rwa[laW hD₁_val] at this
      have hm:=((k67 D_j.1 (fun h=>ha₁_ne0 (Subtype.ext h))).mp hpos).2
      exact hres0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
     have hcop:=lsp S₁ D₁ hP₁D ha₁_ne0 ha₁_ord
     have hI_le:Ideal.span ({a₁,kZy S₁ P₁ D₁}:Set P₁.1)≤ maximalIdeal P₁.1:=by
      rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact⟨ha₁_m,IsLocalRing.le_maximalIdeal
       (k8z S₁ P₁ D₁ hP₁D ▸ (k8H S₁ P₁ D₁ hP₁D).1).ne_top
       (Ideal.subset_span rfl)⟩
     have hne_top:Ideal.span ({a₁,kZy S₁ P₁ D₁}:Set P₁.1)≠ ⊤ := fun htop=>
      (IsLocalRing.maximalIdeal.isMaximal P₁.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
     have hlen_ne:Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,kZy S₁ P₁ D₁}:Set P₁.1))≠ ⊤ :=
      k4t.k4G ha₁_ne0 hcop
     have hne0:Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,kZy S₁ P₁ D₁}:Set P₁.1))≠0:=
      ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
     have htoNat:(Module.length P₁.1 (P₁.1 ⧸ Ideal.span ({a₁,kZy S₁ P₁ D₁}:Set P₁.1))).toNat≠0:=
      fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
     have hord_pos:1≤ge2.Place.ord C L v (IsLocalRing.residue D_j.1 ⟨a.1,hPD a.2⟩):=by
      rw[hord_eq a₁ ha₁_ne0 ha₁_ord];unfold k4t.k4H;omega
     rw[ge2.Place.ggk C L v hres0, ←WithZero.exp_zero,WithZero.exp_lt_exp]
     omega
end DominanceAndPlaces
section InsepCases
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma lwE{S:k6J C K}
  {P:S.toProjModel.k6E}{x u:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({x,u}:Set P.1))
  (Q:(k89 S P).toProjModel.k6E)
  (c:C)(hPQ:P.1≤Q.1)(htQ:u.1/x.1∈Q.1)
  (hmaxQ:maximalIdeal Q.1 =
   Ideal.span ({(⟨x.1,hPQ x.2⟩:Q.1),⟨u.1/x.1,htQ⟩-algebraMap C Q.1 c}:Set Q.1)):
  ∃hBQ:k84 P x u≤Q.1,
   ∀b:k84 P x u,
    Q.ev ⟨b.1,hBQ b.2⟩=(k8Y S P hmax b).eval c:=by
 let B:=k84 P x u
 have hBQ:B≤Q.1:=by
  have hpoly:∀F:P.1[X],(k8U P x u F).1∈Q.1:=fun F=>by
   induction F using Polynomial.induction_on' with
   | add F₁ F₂ h₁ h₂=>rw[map_add,Subalgebra.coe_add];exact Q.1.add_mem h₁ h₂
   | monomial n a=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow]
    have h1:(k8U P x u (Polynomial.C a)).1=a.1:=by simp[k8U]
    have h2:(k8U P x u Polynomial.X).1=u.1/x.1:=by simp[k8U]
    rw[h1,h2];exact Q.1.mul_mem (hPQ a.2) (pow_mem htQ n)
  intro y hy
  obtain⟨F,hF⟩:=k8W P x u ⟨y,hy⟩
  have hyEq:y=(k8U P x u F).1:=(congr_arg Subtype.val hF).symm
  rw[hyEq];exact hpoly F
 refine⟨hBQ,fun b=> ?_⟩
 have hdomPQ:=ProjModel.k6E.k7t P Q hPQ
 have hev_P:∀a:P.1,Q.ev ⟨a.1,hPQ a.2⟩=P.ev a:=fun a=>by
  have hm:(⟨a.1,hPQ a.2⟩:Q.1)-algebraMap C Q.1 (P.ev a)∈maximalIdeal Q.1:=
   hdomPQ.2 (a-algebraMap C P.1 (P.ev a)) (P.k72 a)
  have h0:=(ProjModel.k6E.k7c Q _).mpr hm
  rw[map_sub,ProjModel.k6E.k7b] at h0
  exact sub_eq_zero.mp h0
 have hev_t:Q.ev ⟨u.1/x.1,htQ⟩=c:=by
  have hm:(⟨u.1/x.1,htQ⟩:Q.1)-algebraMap C Q.1 c∈maximalIdeal Q.1:=
   hmaxQ.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h0:=(ProjModel.k6E.k7c Q _).mpr hm
  rw[map_sub,ProjModel.k6E.k7b] at h0
  exact sub_eq_zero.mp h0
 obtain⟨F,rfl⟩:=k8W P x u b
 rw[k8Z S P hmax]
 induction F using Polynomial.induction_on' with
 | add F₁ F₂ h₁ h₂=>
  have hsum:(⟨(k8U P x u (F₁+F₂)).1,hBQ (k8U P x u (F₁+F₂)).2⟩:Q.1) =
    ⟨(k8U P x u F₁).1,hBQ (k8U P x u F₁).2⟩ +
    ⟨(k8U P x u F₂).1,hBQ (k8U P x u F₂).2⟩:=
   Subtype.ext (by rw[map_add];rfl)
  rw[hsum,map_add,h₁,h₂,Polynomial.map_add,Polynomial.eval_add]
 | monomial n a=>
  have h1:(k8U P x u (Polynomial.C a)).1=a.1:=by simp[k8U]
  have h2:(k8U P x u Polynomial.X).1=u.1/x.1:=by simp[k8U]
  have hmon:(⟨(k8U P x u (Polynomial.monomial n a)).1,
    hBQ (k8U P x u (Polynomial.monomial n a)).2⟩:Q.1) =
    ⟨a.1,hPQ a.2⟩*⟨u.1/x.1,htQ⟩^n:=Subtype.ext (by
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow,
    h1,h2];rfl)
  rw[hmon,map_mul,map_pow,hev_P a,hev_t,Polynomial.map_monomial,Polynomial.eval_monomial];rfl
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K] in
private lemma laN{S₁ S₂:k6J C K}
  {P₁:S₁.toProjModel.k6E}{P₂:S₂.toProjModel.k6E}(hP:P₁.1=P₂.1)
  {D₁ E₁:S₁.toProjModel.gfg}{D₂ E₂:S₂.toProjModel.gfg}
  (hD:D₁.1=D₂.1)(hE:E₁.1=E₂.1):
  laJ S₁ P₁ D₁ E₁=laJ S₂ P₂ D₂ E₂:=by
 have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂]
   (hR:R₁=R₂)(I₁ J₁:Ideal R₁)(I₂ J₂:Ideal R₂)(u₁ v₁:R₁)(u₂ v₂:R₂),
   (∀x:K,(hx₁:x∈R₁)→(hx₂:x∈R₂)→(⟨x,hx₁⟩∈I₁↔⟨x,hx₂⟩∈I₂)) →
   (∀x:K,(hx₁:x∈R₁)→(hx₂:x∈R₂)→(⟨x,hx₁⟩∈J₁↔⟨x,hx₂⟩∈J₂)) →
   I₁=Ideal.span ({u₁}:Set R₁)→I₂=Ideal.span ({u₂}:Set R₂) →
   J₁=Ideal.span ({v₁}:Set R₁)→J₂=Ideal.span ({v₂}:Set R₂) →
   k4t.k4H R₁ u₁ v₁=k4t.k4H R₂ u₂ v₂:=by
  rintro R _ _ _ rfl I₁ J₁ I₂ J₂ u₁ v₁ u₂ v₂ hI hJ hu₁ hu₂ hv₁ hv₂
  have hIeq:I₁=I₂:=Ideal.ext fun x=>hI x.1 x.2 x.2
  have hJeq:J₁=J₂:=Ideal.ext fun x=>hJ x.1 x.2 x.2
  have hass_u:Associated u₁ u₂:=Ideal.span_singleton_eq_span_singleton.mp (hu₁.symm.trans (hIeq.trans hu₂))
  have hass_v:Associated v₁ v₂:=Ideal.span_singleton_eq_span_singleton.mp (hv₁.symm.trans (hJeq.trans hv₂))
  rw[lww v₁ hass_u,k4t.k4I,
   lww u₂ hass_v,k4t.k4I]
 by_cases hPD1:P₁.k7O D₁
 · have hPD2:P₂.k7O D₂:=by change P₂.1≤D₂.1;rw[←hP, ←hD];exact hPD1
   by_cases hPE1:P₁.k7O E₁
   · have hPE2:P₂.k7O E₂:=by change P₂.1≤E₂.1;rw[←hP, ←hE];exact hPE1
     unfold laJ
     refine hgen P₁.1 P₂.1 hP
      ((maximalIdeal D₁.1).comap (Subalgebra.inclusion hPD1).toRingHom)
      ((maximalIdeal E₁.1).comap (Subalgebra.inclusion hPE1).toRingHom)
      ((maximalIdeal D₂.1).comap (Subalgebra.inclusion hPD2).toRingHom)
      ((maximalIdeal E₂.1).comap (Subalgebra.inclusion hPE2).toRingHom)
      (kZy S₁ P₁ D₁) (kZy S₁ P₁ E₁) (kZy S₂ P₂ D₂) (kZy S₂ P₂ E₂)
      ?_ ?_
      (k8z S₁ P₁ D₁ hPD1) (k8z S₂ P₂ D₂ hPD2)
      (k8z S₁ P₁ E₁ hPE1) (k8z S₂ P₂ E₂ hPE2)
     · intro x hx₁ hx₂
       by_cases hx0:x=0
       · subst hx0;exact⟨fun _=>Ideal.zero_mem _,fun _=>Ideal.zero_mem _⟩
       · constructor<;>intro hm
         · have hpos:0<S₁.k7P D₁ x:=(k67 D₁.1 hx0).mpr ⟨hPD1 hx₁,hm⟩
           rw[laW hD] at hpos
           exact((k67 D₂.1 hx0).mp hpos).2
         · have hpos:0<S₂.k7P D₂ x:=(k67 D₂.1 hx0).mpr ⟨hPD2 hx₂,hm⟩
           rw[laW hD.symm] at hpos
           exact((k67 D₁.1 hx0).mp hpos).2
     · intro x hx₁ hx₂
       by_cases hx0:x=0
       · subst hx0;exact⟨fun _=>Ideal.zero_mem _,fun _=>Ideal.zero_mem _⟩
       · constructor<;>intro hm
         · have hpos:0<S₁.k7P E₁ x:=(k67 E₁.1 hx0).mpr ⟨hPE1 hx₁,hm⟩
           rw[laW hE] at hpos
           exact((k67 E₂.1 hx0).mp hpos).2
         · have hpos:0<S₂.k7P E₂ x:=(k67 E₂.1 hx0).mpr ⟨hPE2 hx₂,hm⟩
           rw[laW hE.symm] at hpos
           exact((k67 E₁.1 hx0).mp hpos).2
   · have hPE2:¬ P₂.k7O E₂:=fun h=>hPE1 (by change P₁.1≤E₁.1;rw[hP,hE];exact h)
     rw[laQ S₁ P₁ D₁ hPE1,laQ S₂ P₂ D₂ hPE2]
 · have hPD2:¬ P₂.k7O D₂:=fun h=>hPD1 (by change P₁.1≤D₁.1;rw[hP,hD];exact h)
   rw[laP S₁ P₁ hPD1 E₁,laP S₂ P₂ hPD2 E₂]
lemma lwJ{S S0:k6J C K}
  (hdom0:k73 S0.toProjModel S.toProjModel)
  (hnoZ:lgd S (zk C K))(hnoZ0:lgd S0 (zk C K))
  {D_j C_i:S.toProjModel.gfg}
  (hDj_z0:S.k7P D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.k7P D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.k7P D_j (Xk C K)=0∧ ∀c:C,S.k7P D_j (Xk C K-algebraMap C K c)=0)
  {P:S.toProjModel.k6E}{P0:S0.toProjModel.k6E}
  (hP0_eq:P0.1=P.1)
  {z_i:C}{x0 u0 g0:P0.1}
  (hx0_form:(∃c:C,x0.1=Xk C K-algebraMap C K c)∨x0.1=(Xk C K)⁻¹)
  (hmax0:maximalIdeal P0.1=Ideal.span ({x0,u0}:Set P0.1))
  (hzk_eq:zk C K-algebraMap C K z_i=u0.1*g0.1)
  (hderZ_u0:lbB C K u0.1≠0)
  (hord_R:∀W:S.toProjModel.gfg,P.k7O W→ S.k7P W (lbB C K u0.1)⁻¹=gfB S W)
  {p:ℕ}(hp:p.Prime)[CharP C p]
  [Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra C[X] (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1)]
  [Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1)]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)⟩)
  (data:lv2 S0 (laa S0 S hdom0 D_j) (laa S0 S hdom0 C_i) P0 z_i x0 u0 g0)
  (hn_r_lt_p:data.n_r<p)
  (Q₀:(k89 data.lv6 data.lv5).toProjModel.k6E)
  (hQ₀_E:Q₀.k7O (k9n data.lv6 data.lv5))
  (hQ₀_D:Q₀.k7O (laa (k89 data.lv6 data.lv5) data.lv6
   (k9e data.lv6 data.lv5)
   (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j))))
  (hQ₀_uniq_D:∀Q:(k89 data.lv6 data.lv5).toProjModel.k6E,
   Q.k7O (k9n data.lv6 data.lv5) →
   Q.k7O (laa (k89 data.lv6 data.lv5) data.lv6
    (k9e data.lv6 data.lv5)
    (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j))) →
   Q=Q₀)
  (hQ₀_inter1:laJ (k89 data.lv6 data.lv5) Q₀
   (k9n data.lv6 data.lv5)
   (laa (k89 data.lv6 data.lv5) data.lv6
    (k9e data.lv6 data.lv5)
    (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j)))=1)
  {w₀:C}(hPQ₀:data.lv5.1≤Q₀.1)(htQ₀:data.lwA.1/data.lwB.1∈Q₀.1)
  (hmaxQ₀:maximalIdeal Q₀.1 =
   Ideal.span ({(⟨data.lwB.1,hPQ₀ data.lwB.2⟩:Q₀.1),
    ⟨data.lwA.1/data.lwB.1,htQ₀⟩-algebraMap C Q₀.1 w₀}:Set Q₀.1)):
  ∃W_S∈(lu9 S).support.erase D_j,
   laJ S P D_j C_i≤laJ S P W_S D_j:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let D0:=laa S0 S hdom0 D_j
 let C0:=laa S0 S hdom0 C_i
 let lv6:=data.lv6
 let lv5:=data.lv5
 let S_end:=k89 lv6 lv5
 let hdom_step:=k9e lv6 lv5
 let hdom_end0:k73 S_end.toProjModel S0.toProjModel:=hdom_step.trans data.lwn
 let hdom_endS:k73 S_end.toProjModel S.toProjModel:=hdom_end0.trans hdom0
 let E_end:=k9n lv6 lv5
 let D_prev:=laa lv6 S0 data.lwn D0
 let D_end:=laa S_end lv6 hdom_step D_prev
 have hDend_trS:D_end=laa S_end S hdom_endS D_j:=by
  apply Subtype.ext
  rw[lad S_end lv6 hdom_step,lad lv6 S0 data.lwn,
   lad S0 S hdom0,lad S_end S hdom_endS]
 let B:=k84 lv5 data.lwB data.lwA
 let xB:B:=⟨data.lwB.1,k9z lv5 data.lwB data.lwA data.lwB.2⟩
 let wB:B:=⟨data.lwA.1/data.lwB.1,k9i lv5 data.lwB data.lwA⟩
 let φ:C[X]:=k8Y lv6 lv5 data.lwr data.Φ_r
 obtain⟨hB_le_Q₀,hQ₀_ev⟩:=lwE data.lwr Q₀ w₀ hPQ₀ htQ₀ hmaxQ₀
 have hw₀_ne0:w₀≠0:=by
  intro hw0
  subst hw0
  obtain⟨hQ_end,hPend_loc⟩:=data.lwg
  have hPend_le_Q₀:data.lv4.1≤Q₀.1:=by
   rw[hPend_loc]
   rintro y ⟨a,s,hs,rfl⟩
   have hs_not_mQ:(⟨s.1,hB_le_Q₀ s.2⟩:Q₀.1)∉maximalIdeal Q₀.1:=fun hsm=>by
    apply hs
    have hq0:(k8Y lv6 lv5 data.lwr s).eval 0=0:=by
     rw[←hQ₀_ev s];exact(ProjModel.k6E.k7c Q₀ _).mpr hsm
    have hdvdX:Polynomial.X∣k8Y lv6 lv5 data.lwr s:=by
     rw[←sub_zero Polynomial.X, ←Polynomial.C_0,Polynomial.dvd_iff_isRoot];exact hq0
    obtain⟨q,hq⟩:=hdvdX
    obtain⟨b,hb⟩:=k82 lv6 lv5 data.lwr q
    have hker:s-wB*b∈RingHom.ker (k8Y lv6 lv5 data.lwr):=by
     rw[RingHom.mem_ker,map_sub,map_mul,k83 lv6 lv5 data.lwr,hb,hq,sub_self]
    rw[k80 lv6 lv5 data.lwr,Ideal.mem_span_singleton] at hker
    obtain⟨c,hc⟩:=hker
    have hs_rew:s=xB*c+wB*b:=eq_add_of_sub_eq hc
    rw[hs_rew]
    exact(Ideal.span ({xB,wB}:Set B)).add_mem
     ((Ideal.span _).mul_mem_right c (Ideal.subset_span (Set.mem_insert _ _)))
     ((Ideal.span _).mul_mem_right b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
   rw[div_eq_mul_inv]
   exact Q₀.1.mul_mem (hB_le_Q₀ a.2)
    (lve (x:=(⟨s.1,hB_le_Q₀ s.2⟩:Q₀.1)) hs_not_mQ)
  have hEq:data.lv4=Q₀:=k8E hPend_le_Q₀ le_rfl
  exact data.lwh (hEq ▸ hQ₀_D)
 have hx_prev0:data.lwB≠0:=
  (k4s.k4P data.lwr).1
 have hx01:x0.1≠0:=fun h=>hx_prev0 (Subtype.ext (data.lwv.trans h))
 let xQ₀:Q₀.1:=⟨data.lwB.1,hPQ₀ data.lwB.2⟩
 have hxQ₀_ne0:xQ₀≠0:=fun h=>hx01 (data.lwv.symm.trans (congr_arg Subtype.val h))
 have hE_eq_Q₀:(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom =
   Ideal.span ({xQ₀}:Set Q₀.1):=by
  have hht:=k8H S_end Q₀ E_end hQ₀_E
  have hx_in:xQ₀∈(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom:=by
   have hord:0<S_end.k7P E_end data.lwB.1:=by
    rw[k9O lv6 lv5 hx_prev0,(ldO data.lwr).2];omega
   exact((k67 E_end.1 (data.lwv.symm ▸ hx01)).mp hord).2
  have hle:Ideal.span ({xQ₀}:Set Q₀.1)≤(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₀_E).toRingHom:=
   (Ideal.span_singleton_le_iff_mem _).mpr hx_in
  have hprime:Prime xQ₀:=(k4s.k4P hmaxQ₀).2.1
  have hsp_prime:(Ideal.span ({xQ₀}:Set Q₀.1)).IsPrime:=(Ideal.span_singleton_prime hxQ₀_ne0).mpr hprime
  have hsp_ne_bot:Ideal.span ({xQ₀}:Set Q₀.1)≠ ⊥ := by
   rw[ne_eq,Ideal.span_singleton_eq_bot];exact hxQ₀_ne0
  have:=hht.1
  exact(k4t.k4s.k4v hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hht.1.ne_top) hht.2.2.1) hle).symm
 have hlen_xQ₀:k4t.k4H Q₀.1 xQ₀ (kZy S_end Q₀ D_end)=1:=by
  have hassE:Associated (kZy S_end Q₀ E_end) xQ₀:=
   Ideal.span_singleton_eq_span_singleton.mp ((k8z S_end Q₀ E_end hQ₀_E).symm.trans hE_eq_Q₀)
  have h1:laJ S_end Q₀ E_end D_end=k4t.k4H Q₀.1 xQ₀ (kZy S_end Q₀ D_end):=by
   unfold laJ;exact lww _ hassE
  exact h1.symm.trans hQ₀_inter1
 have hmQ₀:k9H Q₀.1 (kZy S_end Q₀ D_end)=1:=by
  have hge1:1≤k9H Q₀.1 (kZy S_end Q₀ D_end):=
   (k9K (k8x S_end Q₀ D_end)).mpr
    (IsLocalRing.le_maximalIdeal
     (k8z S_end Q₀ D_end hQ₀_D ▸ (k8H S_end Q₀ D_end hQ₀_D).1).ne_top
     (Ideal.subset_span rfl))
  have hmultE:k9H Q₀.1 (kZy S_end Q₀ E_end)=1:=
   (lac S_end Q₀ hmaxQ₀ E_end hQ₀_E hE_eq_Q₀).1
  have hdrop:=ldX S_end Q₀
   (lbe lv6 lv5 D_prev).symm
  dsimp only[S_end,E_end,D_end,hdom_step,lv6,lv5,D_prev,D0] at hdrop hmultE hQ₀_inter1 hge1 ⊢
  rw[hmultE,one_mul] at hdrop;omega
 have hnoZ_end:lgd S_end (zk C K):=lwN hdom_end0 hnoZ0
 obtain⟨v₀,_,hv₀_ord⟩:=lwO hdom_endS D_j hnoZ_end Q₀
  (hDend_trS ▸ hQ₀_D) (by rwa[←hDend_trS])
 have hDend_val:D_end.1=D_j.1:=by rw[hDend_trS];exact lad S_end S hdom_endS D_j
 have hx0_ordD:S_end.k7P D_end xQ₀.1=0:=by
  rw[laW hDend_val]
  change S.k7P D_j data.lwB.1=0
  rw[data.lwv]
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · rw[hc];exact hDj_Xhoriz.2 c
  · rw[hinv,lcj S D_j lu2,hDj_Xhoriz.1,neg_zero]
 let ΦQ₀:Q₀.1:=⟨data.Φ_r.1,hB_le_Q₀ data.Φ_r.2⟩
 have hΦQ₀_ne0:ΦQ₀≠0:=fun h=>
  lvA z_i (by rw[data.hΦ_val,show data.Φ_r.1=0 from congr_arg Subtype.val h,mul_zero])
 have hΦQ₀_ordD:S_end.k7P D_end ΦQ₀.1=0:=by
  rw[laW hDend_val]
  have h1:=hDj_zhoriz z_i
  rw[data.hΦ_val,lco S D_j (pow_ne_zero data.n_r hx01) (fun h=>hΦQ₀_ne0 (Subtype.ext h)),
   lcr S D_j hx01] at h1
  have hxD:S.k7P D_j x0.1=0:=by
   have:=hx0_ordD;rw[laW hDend_val] at this;exact data.lwv ▸ this
  rw[hxD,mul_zero,zero_add] at h1;exact h1
 have hφ_w₀:φ.eval w₀=0:=by
  rw[←hQ₀_ev data.Φ_r,ProjModel.k6E.k7c]
  by_contra hnot_m
  have hΦ_unit:IsUnit ΦQ₀:=by by_contra hnu;exact hnot_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hlen_Φ0:k4t.k4H Q₀.1 ΦQ₀ (kZy S_end Q₀ D_end)=0:=
   k4t.k4L Q₀.1 hΦ_unit _
  have hloc_Dend:kZy S_end Q₀ (laa S_end S hdom_endS D_j)=kZy S_end Q₀ D_end:=by
   rw[hDend_trS]
  have hord_x:ge2.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩)=1:=by
   have h:=hv₀_ord xQ₀ hxQ₀_ne0 (by rwa[←hDend_trS])
   rw[hloc_Dend] at h;rw[h,hlen_xQ₀];rfl
  have hord_Φ:ge2.Place.ord C L v₀ (IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩)=0:=by
   have h:=hv₀_ord ΦQ₀ hΦQ₀_ne0 (by rwa[←hDend_trS])
   rw[hloc_Dend] at h;rw[h,hlen_Φ0];rfl
  have hres_x0:IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.k7P D_j xQ₀.1:=
    (k67 D_j.1 (data.lwv.symm ▸ hx01)).mpr ⟨_,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   rw[laW hDend_val] at hx0_ordD;omega
  have hres_Φ0:IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.k7P D_j ΦQ₀.1:=
    (k67 D_j.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mpr ⟨_,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   rw[laW hDend_val] at hΦQ₀_ordD;omega
  obtain⟨c₀,hc₀⟩:∃c₀:C,c₀^p=z_i:=by
   have hdeg:(Polynomial.X^p-Polynomial.C z_i:C[X]).degree≠0:=by
    rw[Polynomial.degree_X_pow_sub_C hp.pos z_i];exact Nat.cast_ne_zero.mpr hp.ne_zero
   obtain⟨r,hr⟩:=IsAlgClosed.exists_root _ hdeg
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,sub_eq_zero] at hr
   exact⟨r,hr⟩
  have:Fact p.Prime:=⟨hp⟩
  have:CharP L p:=charP_of_injective_algebraMap (algebraMap C L).injective p
  have hzk_in:zk C K∈D_j.1:=(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)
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
   change zk C K-algebraMap C K z_i=data.lwB.1^data.n_r*data.Φ_r.1
   rw[data.lwv];exact data.hΦ_val
  have hyc_ne0:y_z-algebraMap C L c₀≠0:=fun h0=>by
   have h1:(y_z-algebraMap C L c₀)^p=0:=by rw[h0,zero_pow hp.ne_zero]
   rw[←hres_z_pow,hres_z_prod] at h1
   exact mul_ne_zero (pow_ne_zero data.n_r hres_x0) hres_Φ0 h1
  have hord_pow:∀(a:L),a≠0→ ∀n:ℕ,
    ge2.Place.ord C L v₀ (a^n)=(n:ℤ)*ge2.Place.ord C L v₀ a:=fun a ha0 n=>by
   induction n with
   | zero=>simp[ge2.Place.ord_one]
   | succ n ih=>
    rw[pow_succ,ge2.Place.ord_mul C L v₀ (pow_ne_zero n ha0) ha0,ih,Nat.cast_succ];ring
  have hord_lhs:ge2.Place.ord C L v₀ ((y_z-algebraMap C L c₀)^p) =
    (p:ℤ)*ge2.Place.ord C L v₀ (y_z-algebraMap C L c₀):=
   hord_pow _ hyc_ne0 p
  have hord_rhs:ge2.Place.ord C L v₀ ((IsLocalRing.residue D_j.1 ⟨xQ₀.1,hDend_val ▸ hQ₀_D xQ₀.2⟩)^data.n_r *
    IsLocalRing.residue D_j.1 ⟨ΦQ₀.1,hDend_val ▸ hQ₀_D ΦQ₀.2⟩)=(data.n_r:ℤ):=by
   rw[ge2.Place.ord_mul C L v₀ (pow_ne_zero data.n_r hres_x0) hres_Φ0,
    hord_pow _ hres_x0 data.n_r,hord_x,hord_Φ,mul_one,add_zero]
  have heq_ord:(p:ℤ)*ge2.Place.ord C L v₀ (y_z-algebraMap C L c₀)=(data.n_r:ℤ):=by
   rw[←hord_lhs, ←hres_z_pow,hres_z_prod,hord_rhs]
  have hdvd:(p:ℤ)∣(data.n_r:ℤ):=⟨_,heq_ord.symm⟩
  have hdvd_nat:p∣data.n_r:=Int.ofNat_dvd.mp hdvd
  exact Nat.not_dvd_of_pos_of_lt data.lwt hn_r_lt_p hdvd_nat
 obtain⟨w₁,hφ_w₁_ne0,hφ'_w₁_eq0⟩:=
  lwy hp data.hφ_ne0 (data.hφ_deg.trans_lt hn_r_lt_p) hw₀_ne0 data.hφ_zero hφ_w₀
 obtain⟨hQ₁_max,Q₁,hQ₁_loc,hP_le_Q₁⟩:=k87 lv6 lv5 data.lwr w₁
 have hB_le_Q₁:B≤Q₁.1:=
  hQ₁_loc.symm ▸ @k7z C K _ _ _ B _ hQ₁_max.isPrime
 have hQ₁_E:Q₁.k7O E_end:=by
  change Q₁.1≤E_end.1
  rw[k9r lv6 lv5 data.lwr,hQ₁_loc]
  rintro y ⟨a,s,hs,rfl⟩
  refine⟨a,s,fun hmem=>hs ?_,rfl⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hmem
 have hmaxQ₁:maximalIdeal Q₁.1 =
   Ideal.span ({(⟨data.lwB.1,hP_le_Q₁ data.lwB.2⟩:Q₁.1),
    ⟨data.lwA.1/data.lwB.1,hB_le_Q₁ wB.2⟩-algebraMap C Q₁.1 w₁}:Set Q₁.1):=by
  have:(Ideal.span ({xB,wB-algebraMap C B w₁}:Set B)).IsPrime:=hQ₁_max.isPrime
  apply le_antisymm
  · intro f hf
    have hf_loc:f.1∈ @k7A C K _ _ _ B _ hQ₁_max.isPrime:=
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
    change c₁.1*data.lwB.1+c₂.1*(data.lwA.1/data.lwB.1-algebraMap C K w₁)=a.1 at hcoe
    change (c₁.1/s.1)*data.lwB.1+(c₂.1/s.1)*(data.lwA.1/data.lwB.1-algebraMap C K w₁)=f.1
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
 obtain⟨hB_le_Q₁',hQ₁_ev⟩:=lwE data.lwr Q₁ w₁ hP_le_Q₁ (hB_le_Q₁ wB.2) hmaxQ₁
 let ΦQ₁:Q₁.1:=⟨data.Φ_r.1,hB_le_Q₁' data.Φ_r.2⟩
 let ΨB:B:=⟨x0.1^data.r*(lbB C K u0.1)⁻¹/x0.1^data.n_r,data.hDw_Φ_mem⟩
 let ΨQ₁:Q₁.1:=⟨ΨB.1,hB_le_Q₁' ΨB.2⟩
 have hΦQ₁_not_m:ΦQ₁∉maximalIdeal Q₁.1:=fun hm=>
  hφ_w₁_ne0 ((hQ₁_ev data.Φ_r).symm.trans ((ProjModel.k6E.k7c Q₁ ΦQ₁).mpr hm))
 have hΨQ₁_m:ΨQ₁∈maximalIdeal Q₁.1:=
  (ProjModel.k6E.k7c Q₁ ΨQ₁).mp ((hQ₁_ev ΨB).trans (by rw[data.hDw_Φ_quot];exact hφ'_w₁_eq0))
 have hΨQ₁_ne0:ΨQ₁≠0:=fun h0=>by
  have h1:x0.1^data.r*(lbB C K u0.1)⁻¹/x0.1^data.n_r=0:=congr_arg Subtype.val h0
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
 have hΨ_ord_E:S_end.k7P E_end ΨQ₁.1=0:=by
  have hnn:0≤S_end.k7P E_end ΨQ₁.1:=
   (k64 E_end.1 (fun h=>hΨQ₁_ne0 (Subtype.ext h))).mpr (hQ₁_E ΨQ₁.2)
  by_contra hne0
  have hpos:0<S_end.k7P E_end ΨQ₁.1:=by omega
  have hΨ_mE:=((k67 E_end.1 (fun h=>hΨQ₁_ne0 (Subtype.ext h))).mp hpos).2
  have hΨ_in_span:ΨB∈Ideal.span ({xB}:Set B):=by
   by_contra hnot
   have hinv_E:ΨB.1⁻¹∈E_end.1:=by
    rw[k9r lv6 lv5 data.lwr]
    refine⟨1,ΨB,hnot,by simp[one_div]⟩
   have hu:IsUnit (⟨ΨQ₁.1,hQ₁_E ΨQ₁.2⟩:E_end.1):=
    isUnit_iff_exists_inv.mpr ⟨⟨ΨB.1⁻¹,hinv_E⟩,Subtype.ext (mul_inv_cancel₀ fun h=>hΨQ₁_ne0 (Subtype.ext h))⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hΨ_mE hu
  have h0:k8Y lv6 lv5 data.lwr ΨB=0:=
   RingHom.mem_ker.mp ((k80 lv6 lv5 data.lwr).symm ▸ hΨ_in_span)
  rw[data.hDw_Φ_quot] at h0;exact hφ_der_ne0 h0
 obtain⟨uΨ,huΨ⟩:=k8j S_end Q₁ hΨQ₁_ne0
 have hex_W:∃W:S_end.toProjModel.gfg,Q₁.k7O W∧1≤S_end.k7P W ΨQ₁.1:=by
  by_contra hnone;push Not at hnone
  rw[show(∏D∈_,kZy S_end Q₁ D^(S_end.k7P D ΨQ₁.1).toNat)=1 from
   Finset.prod_eq_one fun W hW=>by
    have hQW:=(Finset.mem_filter.mp hW).2
    have hle0:=hnone W hQW
    have htoNat0:(S_end.k7P W ΨQ₁.1).toNat=0:=by omega
    rw[htoNat0,pow_zero],mul_one] at huΨ
  exact(IsLocalRing.mem_maximalIdeal _).mp hΨQ₁_m (huΨ ▸ uΨ.isUnit)
 obtain⟨W,hQ₁W,hW_Ψ_pos⟩:=hex_W
 have hW_ne_E:W≠E_end:=fun hEq=>by subst hEq;omega
 let xQ₁:Q₁.1:=⟨data.lwB.1,hP_le_Q₁ data.lwB.2⟩
 have hxQ₁_ne0:xQ₁≠0:=fun h=>hx01 (data.lwv.symm.trans (congr_arg Subtype.val h))
 have hW_x0:S_end.k7P W x0.1=0:=by
  rw[←data.lwv]
  have hnn:0≤S_end.k7P W xQ₁.1:=(k64 W.1 (data.lwv.symm ▸ hx01)).mpr (hQ₁W xQ₁.2)
  by_contra hne0
  have hpos:0<S_end.k7P W xQ₁.1:=by dsimp only[xQ₁] at hnn ⊢;omega
  have hx_in_W:xQ₁∈(maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom:=
   ((k67 W.1 (data.lwv.symm ▸ hx01)).mp hpos).2
  have hhtW:=k8H S_end Q₁ W hQ₁W
  have hhtE:=k8H S_end Q₁ E_end hQ₁_E
  have hprime:Prime xQ₁:=(k4s.k4P hmaxQ₁).2.1
  have hsp_prime:(Ideal.span ({xQ₁}:Set Q₁.1)).IsPrime:=(Ideal.span_singleton_prime hxQ₁_ne0).mpr hprime
  have hsp_ne_bot:Ideal.span ({xQ₁}:Set Q₁.1)≠ ⊥ := by rw[ne_eq,Ideal.span_singleton_eq_bot];exact hxQ₁_ne0
  have:=hhtW.1;have:=hhtE.1
  have hW_eq:=k4t.k4s.k4v hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtW.1.ne_top) hhtW.2.2.1)
   ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_W)
  have hx_in_E:xQ₁∈(maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom:=by
   have hord:0<S_end.k7P E_end data.lwB.1:=by
    rw[k9O lv6 lv5 hx_prev0,(ldO data.lwr).2];omega
   exact((k67 E_end.1 (data.lwv.symm ▸ hx01)).mp hord).2
  have hE_eq:=k4t.k4s.k4v hsp_ne_bot
   (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hhtE.1.ne_top) hhtE.2.2.1)
   ((Ideal.span_singleton_le_iff_mem _).mpr hx_in_E)
  have hq_eq:(maximalIdeal W.1).comap (Subalgebra.inclusion hQ₁W).toRingHom =
    (maximalIdeal E_end.1).comap (Subalgebra.inclusion hQ₁_E).toRingHom:=hW_eq.symm.trans hE_eq
  have hWE_val:W.1=E_end.1:=by rw[hhtW.2.2.2,hhtE.2.2.2];congr 1
  exact hW_ne_E (Subtype.ext hWE_val)
 have hQ₁_map0:k8B hdom_end0 Q₁=P0:=by
  rw[lwx hdom_step data.lwn Q₁,
   k9B lv6 lv5 Q₁ hQ₁_E,data.lwl]
 have hP0_le_W:P0.1≤W.1:=(hQ₁_map0 ▸ k8D hdom_end0 Q₁).trans hQ₁W
 have hP_le_W:P.1≤W.1:=hP0_eq ▸ hP0_le_W
 have hx0_mP0:x0∈maximalIdeal P0.1:=hmax0.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
 have hx0_not_mW:(⟨x0.1,hP0_le_W x0.2⟩:W.1)∉maximalIdeal W.1:=fun hm=>by
  have hpos:0<S_end.k7P W x0.1:=(k67 W.1 hx01).mpr ⟨hP0_le_W x0.2,hm⟩
  omega
 obtain⟨W0,hW0_val⟩:=lwG S0 P0 W.1 hP0_le_W hx0_mP0 hx0_not_mW
 have hP_x_m:(⟨x0.1,hP0_eq ▸ x0.2⟩:P.1)∈maximalIdeal P.1:=by
  have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq:R₁=R₂)
    (a:K)(ha1:a∈R₁)(ha2:a∈R₂),(⟨a,ha1⟩:R₁)∈maximalIdeal R₁ →
    (⟨a,ha2⟩:R₂)∈maximalIdeal R₂:=by rintro R _ _ _ rfl _ _ _ h;exact h
  exact hgen P0.1 P.1 hP0_eq x0.1 x0.2 (hP0_eq ▸ x0.2) hx0_mP0
 obtain⟨W_S,hWS_val⟩:=lwG S P W.1 hP_le_W hP_x_m hx0_not_mW
 have hP_WS:P.k7O W_S:=by change P.1≤W_S.1;rw[hWS_val];exact hP_le_W
 have hQ₁_ne_Q₀:Q₁≠Q₀:=fun hEq=>by
  have hΦQ₀_m:ΦQ₀∈maximalIdeal Q₀.1:=(ProjModel.k6E.k7c Q₀ ΦQ₀).mp ((hQ₀_ev data.Φ_r).trans hφ_w₀)
  have hgen:∀(R₁ R₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] (hEq:R₁=R₂)
    (a:K)(ha1:a∈R₁)(ha2:a∈R₂),(⟨a,ha1⟩:R₁)∈maximalIdeal R₁ →
    (⟨a,ha2⟩:R₂)∈maximalIdeal R₂:=by rintro R _ _ _ rfl _ _ _ h;exact h
  exact hΦQ₁_not_m (hgen Q₀.1 Q₁.1 (congr_arg Subtype.val hEq.symm) data.Φ_r.1 ΦQ₀.2 ΦQ₁.2 hΦQ₀_m)
 have hWS_ne_Dj:W_S≠D_j:=fun hEq=>by
  have hQ₁_D:Q₁.k7O D_end:=by
   change Q₁.1≤D_end.1;rw[hDend_val, ←hEq,hWS_val];exact hQ₁W
  exact hQ₁_ne_Q₀ (hQ₀_uniq_D Q₁ hQ₁_E hQ₁_D)
 have hWS_R_pos:1≤gfB S W_S:=by
  rw[←hord_R W_S hP_WS,laW hWS_val]
  have h1:=hW_Ψ_pos
  change 1≤S_end.k7P W (x0.1^data.r*(lbB C K u0.1)⁻¹/x0.1^data.n_r) at h1
  rw[lci S_end W (mul_ne_zero (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0)) (pow_ne_zero data.n_r hx01),
   lco S_end W (pow_ne_zero data.r hx01) (inv_ne_zero hderZ_u0),
   lcr S_end W hx01,lcr S_end W hx01,hW_x0] at h1
  omega
 have hWS_z_zi:S.k7P W_S (zk C K-algebraMap C K z_i)=0:=by
  rw[laW hWS_val,data.hΦ_val,
   lco S_end W (pow_ne_zero data.n_r hx01) (fun h=>hΦQ₀_ne0 (Subtype.ext h)),
   lcr S_end W hx01,hW_x0,mul_zero,zero_add]
  have hΦQ₁_unit:IsUnit ΦQ₁:=by by_contra hnu;exact hΦQ₁_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hW_unit:IsUnit (⟨ΦQ₁.1,hQ₁W ΦQ₁.2⟩:W.1):=hΦQ₁_unit.map (Subalgebra.inclusion hQ₁W).toRingHom
  have hnn:0≤S_end.k7P W ΦQ₁.1:=(k64 W.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mpr (hQ₁W ΦQ₁.2)
  by_contra hne0
  have hpos:0<S_end.k7P W ΦQ₁.1:=by dsimp only[ΦQ₁,ΦQ₀] at hnn hne0 ⊢;omega
  exact(IsLocalRing.mem_maximalIdeal _).mp ((k67 W.1 (fun h=>hΦQ₀_ne0 (Subtype.ext h))).mp hpos).2 hW_unit
 have hWS_B_pos:0< inter S (gf1 S) (Finsupp.single W_S 1):=by
  have hnn:0≤ inter S (gf1 S) (Finsupp.single W_S 1):=by
   rw[←lg1 S];exact lgP S geV.ljw W_S
  by_contra hle;push Not at hle
  have hB0:inter S (lgV S (zk C K)) (Finsupp.single W_S 1)=0:=by rw[lg1 S];omega
  have hzk_mP0:(⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1)∈maximalIdeal P0.1:=by
   have hu_m:u0∈maximalIdeal P0.1:=hmax0.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
   have heq:(⟨zk C K-algebraMap C K z_i,hzk_eq ▸ P0.1.mul_mem u0.2 g0.2⟩:P0.1)=u0*g0:=Subtype.ext hzk_eq
   rw[heq];exact(maximalIdeal P0.1).mul_mem_right g0 hu_m
  rcases (lvy S geV.ljw hnoZ W_S).mpr hB0 with hneg | ⟨c,hc_pos⟩
  ·
   have hzk_in:zk C K∈W_S.1:=by
    have h1:zk C K=(zk C K-algebraMap C K z_i)+algebraMap C K z_i:=by ring
    rw[h1];exact W_S.1.add_mem (hWS_val.symm ▸ hP0_le_W (hzk_eq ▸ P0.1.mul_mem u0.2 g0.2)) (W_S.1.algebraMap_mem z_i)
   have hzk_nn:0≤S.k7P W_S (zk C K):=(k64 W_S.1 lvz).mpr hzk_in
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
      ((k67 W_S.1 (lvA c)).mp hc_pos).2 huWS
 have hWS_mem:W_S∈(lu9 S).support.erase D_j:=
  Finset.mem_erase.mpr ⟨hWS_ne_Dj,Finsupp.mem_support_iff.mpr (by
   rw[lva,ite_eq_left hWS_B_pos];omega)⟩
 have hW0_ne_D0:W0≠D0:=fun hEq=>hWS_ne_Dj (Subtype.ext (by
  rw[hWS_val, ←hW0_val,hEq];exact lad S0 S hdom0 D_j))
 have hW_tr:laa S_end S0 hdom_end0 W0=W:=
  Subtype.ext ((lad S_end S0 hdom_end0 W0).trans hW0_val)
 have hge:=data.lwm W0 hW0_ne_D0 ⟨Q₁,hQ₁_E,hW_tr.symm ▸ hQ₁W⟩
 refine⟨W_S,hWS_mem, ?_⟩
 have hL:laJ S0 P0 D0 C0=laJ S P D_j C_i:=
  laN hP0_eq (lad S0 S hdom0 D_j) (lad S0 S hdom0 C_i)
 have hR:laJ S0 P0 W0 D0=laJ S P W_S D_j:=
  laN hP0_eq (hW0_val.trans hWS_val.symm) (lad S0 S hdom0 D_j)
 dsimp only[D0,C0] at hL hR;omega
lemma lwI{S S0:k6J C K}
  (hdom0:k73 S0.toProjModel S.toProjModel)
  (hnoZ0:lgd S0 (zk C K))
  {D_j C_i:S.toProjModel.gfg}
  (hDj_Xhoriz:S.k7P D_j (Xk C K)=0∧ ∀c:C,S.k7P D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(k64 D_j.1 lu2).mp (by
   have:=hDj_Xhoriz.1;unfold k6J.k7P at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (lgc hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (lgc hXbar_nc))
  {P:S.toProjModel.k6E}{P0:S0.toProjModel.k6E}
  (hP0_map:k8B hdom0 P0=P)
  {z_i:C}{x0 u0 g0:P0.1}
  (hx0_form:(∃c:C,x0.1=Xk C K-algebraMap C K c)∨x0.1=(Xk C K)⁻¹)
  (data:lv2 S0 (laa S0 S hdom0 D_j) (laa S0 S hdom0 C_i) P0 z_i x0 u0 g0)
  (hm1:k9H data.lv5.1 (kZy data.lv6 data.lv5
   (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j)))=1)
  (Q₀:(k89 data.lv6 data.lv5).toProjModel.k6E)
  (hQ₀_E:Q₀.k7O (k9n data.lv6 data.lv5))
  (hQ₀_D:Q₀.k7O (laa (k89 data.lv6 data.lv5) data.lv6
   (k9e data.lv6 data.lv5)
   (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j))))
  (hQ₀_uniq_D:∀Q:(k89 data.lv6 data.lv5).toProjModel.k6E,
   Q.k7O (k9n data.lv6 data.lv5) →
   Q.k7O (laa (k89 data.lv6 data.lv5) data.lv6
    (k9e data.lv6 data.lv5)
    (laa data.lv6 S0 data.lwn (laa S0 S hdom0 D_j))) →
   Q=Q₀)
  (hPQ₀:data.lv5.1≤Q₀.1)(htQ₀:data.lwB.1/data.lwA.1∈Q₀.1)
  (hmaxQ₀:maximalIdeal Q₀.1 =
   Ideal.span ({(⟨data.lwA.1,hPQ₀ data.lwA.2⟩:Q₀.1),
    ⟨data.lwB.1/data.lwA.1,htQ₀⟩}:Set Q₀.1)):
  let D0:=laa S0 S hdom0 D_j
  let D_prev:=laa data.lv6 S0 data.lwn D0
  letI:Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1):=(lg4 hXbar_nc).toRingHom.toAlgebra
  letI:IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun c=>((lg4 hXbar_nc).commutes c).symm
  letI:Algebra C[X] (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  letI:IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
   rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
  letI:IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
   rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C),
    ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin_X
  letI:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep_X
  2≤k4t.k4H data.lv5.1 data.lwB (kZy data.lv6 data.lv5 D_prev) ∧
  ∃(hPD:P.k7O D_j) (v:ge2.Place C (IsLocalRing.ResidueField D_j.1)),
   lwD D_j P hPD v ∧
   1≤ge2.gfz C (IsLocalRing.ResidueField D_j.1) v:=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(lg4 hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((lg4 hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 let D0:=laa S0 S hdom0 D_j
 let lv6:=data.lv6
 let lv5:=data.lv5
 let S_end:=k89 lv6 lv5
 let hdom_step:=k9e lv6 lv5
 let hdom_prevS:k73 lv6.toProjModel S.toProjModel:=data.lwn.trans hdom0
 let D_prev:=laa lv6 S0 data.lwn D0
 let D_end:=laa S_end lv6 hdom_step D_prev
 let E_end:=k9n lv6 lv5
 have hDprev_trS:D_prev=laa lv6 S hdom_prevS D_j:=
  lwz lv6 S0 S data.lwn hdom0 D_j
 have hDprev_val:D_prev.1=D_j.1:=(lad lv6 S0 data.lwn D0).trans (lad S0 S hdom0 D_j)
 have hx_ne0:data.lwB≠0:=(k4s.k4P data.lwr).1
 have hx1:data.lwB.1≠0:=fun h=>hx_ne0 (Subtype.ext h)
 have hu_ne0:data.lwA≠0:=
  (k4s.k4P (by rw[data.lwr,Set.pair_comm])).1
 have hu1:data.lwA.1≠0:=fun h=>hu_ne0 (Subtype.ext h)
 have hx_ordD:lv6.k7P D_prev data.lwB.1=0:=by
  rw[laW hDprev_val,data.lwv]
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · rw[hc];exact hDj_Xhoriz.2 c
  · rw[hinv,lcj S D_j lu2,hDj_Xhoriz.1,neg_zero]
 have htang:2≤k4t.k4H lv5.1 data.lwB (kZy lv6 lv5 D_prev):=by
  have hblow:=lvM lv6 lv5 D_prev data.lwk hx_ne0 hx_ordD
  dsimp only at hblow
  let overD:=(lap S_end (lbe lv6 lv5 D_prev)).toFinset
  have hQ₀_mem:Q₀∈overD:=
   (lap S_end (lbe lv6 lv5 D_prev)).mem_toFinset.mpr ⟨hQ₀_D,hQ₀_E⟩
  have hsum_one: ∑Q∈overD.attach,
    (k4t.k4H Q.1.1
     ⟨data.lwB.1,(k9B lv6 lv5 Q.1
      ((lap S_end (lbe lv6 lv5 D_prev)).mem_toFinset.mp Q.2).2 ▸
       k8D hdom_step Q.1) data.lwB.2⟩
     (kZy S_end Q.1 D_end):ℤ) =
    (k4t.k4H Q₀.1 ⟨data.lwB.1,hPQ₀ data.lwB.2⟩
     (kZy S_end Q₀ D_end):ℤ):=by
   rw[Finset.sum_eq_single ⟨Q₀,hQ₀_mem⟩]
   · intro Q _ hQne
     exfalso;apply hQne;apply Subtype.ext
     have hmem:=(lap S_end (lbe lv6 lv5 D_prev)).mem_toFinset.mp Q.2
     exact hQ₀_uniq_D Q.1 hmem.2 hmem.1
   · intro hnot;exact absurd (Finset.mem_attach overD ⟨Q₀,hQ₀_mem⟩) hnot
  rw[hsum_one] at hblow
  let uQ₀:Q₀.1:=⟨data.lwA.1,hPQ₀ data.lwA.2⟩
  let tQ₀:Q₀.1:=⟨data.lwB.1/data.lwA.1,htQ₀⟩
  have hmul:(⟨data.lwB.1,hPQ₀ data.lwB.2⟩:Q₀.1)=uQ₀*tQ₀:=
   Subtype.ext (by change data.lwB.1=data.lwA.1*(data.lwB.1/data.lwA.1);rw[mul_div_cancel₀ _ hu1])
  have huQ₀_ne0:uQ₀≠0:=fun h=>hu1 (congr_arg Subtype.val h)
  have htQ₀_ne0:tQ₀≠0:=fun h=>div_ne_zero hx1 hu1 (congr_arg Subtype.val h)
  have hord_x_end:S_end.k7P D_end data.lwB.1=0:=by
   rw[laW (lad S_end lv6 hdom_step D_prev)];exact hx_ordD
  have hord_sum:S_end.k7P D_end uQ₀.1+S_end.k7P D_end tQ₀.1=0:=by
   rw[←lco S_end D_end hu1 (div_ne_zero hx1 hu1),mul_div_cancel₀ _ hu1];exact hord_x_end
  have hord_u_nn:0≤S_end.k7P D_end uQ₀.1:=(k64 D_end.1 hu1).mpr (hQ₀_D uQ₀.2)
  have hord_t_nn:0≤S_end.k7P D_end tQ₀.1:=(k64 D_end.1 (div_ne_zero hx1 hu1)).mpr (hQ₀_D tQ₀.2)
  have hord_u0:S_end.k7P D_end uQ₀.1=0:=by omega
  have hord_t0:S_end.k7P D_end tQ₀.1=0:=by omega
  have hcop_u:=lsp S_end D_end hQ₀_D huQ₀_ne0 hord_u0
  have hcop_t:=lsp S_end D_end hQ₀_D htQ₀_ne0 hord_t0
  have hlen_pos:∀a:Q₀.1,a≠0→a∈maximalIdeal Q₀.1→ S_end.k7P D_end a.1=0 →
    1≤k4t.k4H Q₀.1 a (kZy S_end Q₀ D_end):=fun a ha0 ham haord=>by
   have hcop:=lsp S_end D_end hQ₀_D ha0 haord
   have hI_le:Ideal.span ({a,kZy S_end Q₀ D_end}:Set Q₀.1)≤ maximalIdeal Q₀.1:=by
    rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact⟨ham,IsLocalRing.le_maximalIdeal
     (k8z S_end Q₀ D_end hQ₀_D ▸ (k8H S_end Q₀ D_end hQ₀_D).1).ne_top
     (Ideal.subset_span rfl)⟩
   have hne_top:Ideal.span ({a,kZy S_end Q₀ D_end}:Set Q₀.1)≠ ⊤ := fun htop=>
    (IsLocalRing.maximalIdeal.isMaximal Q₀.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
   have hlen_ne:=k4t.k4G ha0 hcop
   have hne0:Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a,kZy S_end Q₀ D_end}:Set Q₀.1))≠0:=
    ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
   have htoNat:(Module.length Q₀.1 (Q₀.1 ⧸ Ideal.span ({a,kZy S_end Q₀ D_end}:Set Q₀.1))).toNat≠0:=
    fun h0=>hne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hlen_ne)
   unfold k4t.k4H;omega
  have hu_pos:=hlen_pos uQ₀ huQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) hord_u0
  have ht_pos:=hlen_pos tQ₀ htQ₀_ne0 (hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hord_t0
  have hmul_len:k4t.k4H Q₀.1 ⟨data.lwB.1,hPQ₀ data.lwB.2⟩ (kZy S_end Q₀ D_end) =
    k4t.k4H Q₀.1 uQ₀ (kZy S_end Q₀ D_end) +
    k4t.k4H Q₀.1 tQ₀ (kZy S_end Q₀ D_end):=by
   rw[hmul]
   exact k4t.k4J huQ₀_ne0 htQ₀_ne0 (k8x S_end Q₀ D_end) hcop_u hcop_t
  rw[hmul_len] at hblow;omega
 have hnoZ_prev:lgd lv6 (zk C K):=lwN data.lwn hnoZ0
 obtain⟨v,hv_dom,hv_ord⟩:=lwO hdom_prevS D_j hnoZ_prev lv5
  (hDprev_trS ▸ data.lwk) (by rwa[←hDprev_trS])
 have hmapP:k8B hdom_prevS lv5=P:=by
  rw[lwx data.lwn hdom0 lv5,data.lwl,hP0_map]
 have hPD:P.k7O D_j:=hmapP ▸ ((k8D hdom_prevS lv5).trans (hDprev_val ▸ data.lwk))
 have hv_dom_P:lwD D_j P hPD v:=by cases hmapP;exact hv_dom
 have hord_x_ge2:(2:ℤ)≤ge2.Place.ord C L v
   (IsLocalRing.residue D_j.1 ⟨data.lwB.1,hDprev_val ▸ data.lwk data.lwB.2⟩):=by
  have hloc_Dprev:kZy lv6 lv5 (laa lv6 S hdom_prevS D_j)=kZy lv6 lv5 D_prev:=by
   rw[hDprev_trS]
  have h:=hv_ord data.lwB hx_ne0 (by rwa[←hDprev_trS])
  rw[hloc_Dprev] at h;rw[h];exact_mod_cast htang
 have hX_in:Xk C K∈D_j.1:=(k64 D_j.1 lu2).mp (by
  have:=hDj_Xhoriz.1;unfold k6J.k7P at this;omega)
 have hdiff_ge1:1≤ge2.gfz C L v:=by
  rcases hx0_form with ⟨c,hc⟩ | hinv
  · have hres_eq:IsLocalRing.residue D_j.1 ⟨data.lwB.1,hDprev_val ▸ data.lwk data.lwB.2⟩ =
      algebraMap (RatFunc C) L RatFunc.X-algebraMap C L c:=by
     have h1:algebraMap (RatFunc C) L RatFunc.X=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩:=
      lg5 hXbar_nc
     rw[h1]
     change IsLocalRing.residue D_j.1 ⟨data.lwB.1,_⟩=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩ -
      IsLocalRing.residue D_j.1 (algebraMap C D_j.1 c)
     rw[←map_sub];congr 1;apply Subtype.ext;exact data.lwv.trans hc
    rw[hres_eq] at hord_x_ge2
    have h1:=(lvE (C:=C) (L:=L) v).1 c (by omega)
    omega
  · have hres_eq:IsLocalRing.residue D_j.1 ⟨data.lwB.1,hDprev_val ▸ data.lwk data.lwB.2⟩ =
      algebraMap (RatFunc C) L RatFunc.X⁻¹:=by
     rw[map_inv₀]
     have h1:algebraMap (RatFunc C) L RatFunc.X=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩:=
      lg5 hXbar_nc
     rw[h1]
     apply eq_inv_of_mul_eq_one_left
     rw[←map_mul];trans IsLocalRing.residue D_j.1 1
     · congr 1;apply Subtype.ext;change data.lwB.1*Xk C K=1
       rw[data.lwv,hinv,inv_mul_cancel₀ lu2]
     · exact map_one _
    rw[hres_eq] at hord_x_ge2
    have h1:=(lvE (C:=C) (L:=L) v).2 (by omega)
    omega
 exact⟨htang,hPD,v,hv_dom_P,hdiff_ge1⟩
private lemma lwK{S S0:k6J C K}
  (hdom0:k73 S0.toProjModel S.toProjModel)
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (hnoZ0:lgd S0 (zk C K))
  {D_j:S.toProjModel.gfg}
  (hDj_z0:S.k7P D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.k7P D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.k7P D_j (Xk C K)=0∧ ∀c:C,S.k7P D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(k64 D_j.1 lu2).mp (by
   have:=hDj_Xhoriz.1;unfold k6J.k7P at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (lgc hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (lgc hXbar_nc))
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)⟩)
  {z_i:C}{C_i:S.toProjModel.gfg}(hDC:D_j≠C_i)
  (hG:ge7 S z_i C_i)(hunr:lu1 S z_i)
  (hnonexc:inter S (lvo S) (Finsupp.single C_i 1) +
   inter S (gfB S) (Finsupp.single C_i 1)<(p:ℤ))
  (hDj_supp:D_j∈(lu9 S).support)
  {P:S.toProjModel.k6E}(hPD:P.k7O D_j)(hPC:P.k7O C_i)
  {P0:S0.toProjModel.k6E}(hP0_eq:P0.1=P.1)(hP0_map:k8B hdom0 P0=P):
  letI:Algebra (RatFunc C) (IsLocalRing.ResidueField D_j.1):=(lg4 hXbar_nc).toRingHom.toAlgebra
  letI:IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun c=>((lg4 hXbar_nc).commutes c).symm
  letI:Algebra C[X] (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap C[X] (RatFunc C))).toAlgebra
  letI:IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C C[X] (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
   rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:Algebra (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=
   ((algebraMap (RatFunc C) (IsLocalRing.ResidueField D_j.1)).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
  letI:IsScalarTower (ge2.k1y C) (RatFunc C) (IsLocalRing.ResidueField D_j.1):=
   IsScalarTower.of_algebraMap_eq fun _=>rfl
  letI:IsScalarTower C (ge2.k1y C) (IsLocalRing.ResidueField D_j.1):=IsScalarTower.of_algebraMap_eq fun c=>by
   change algebraMap C _ c=algebraMap (RatFunc C) _ (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
   rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C),
    ←IsScalarTower.algebraMap_apply C (RatFunc C) _]
  letI:FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hfin_X
  letI:Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField D_j.1):=hsep_X
  ∃(S1:k6J C K) (hdom10:k73 S1.toProjModel S0.toProjModel),
   let D0:=laa S0 S hdom0 D_j
   let D1:=laa S1 S0 hdom10 D0
   (∀Q:S0.toProjModel.k6E,Q≠P0 →
    ∃Q1:S1.toProjModel.k6E,Q1.1=Q.1∧k8B hdom10 Q1=Q) ∧
   (inter S1 (k1G S1+Finsupp.single D1 1) (Finsupp.single D1 1) ≤
    inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1)) ∧
   (((laJ S P D_j C_i:ℤ) ≤
     inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
     inter S1 (k1G S1+Finsupp.single D1 1) (Finsupp.single D1 1) +
     ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ)) ∨
    ∃v:ge2.Place C (IsLocalRing.ResidueField D_j.1),
     lwD D_j P hPD v ∧
     (laJ S P D_j C_i:ℤ) ≤
      inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1) -
      inter S1 (k1G S1+Finsupp.single D1 1) (Finsupp.single D1 1) +
      ge2.gfz C (IsLocalRing.ResidueField D_j.1) v):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(lg4 hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((lg4 hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 let D0:=laa S0 S hdom0 D_j
 let C0:=laa S0 S hdom0 C_i
 have hDC0:D0≠C0:=fun h=>hDC (lab S0 S hdom0 h)
 have hP0D:P0.k7O D0:=by change P0.1≤D0.1;rw[hP0_eq,lad S0 S hdom0 D_j];exact hPD
 have hP0C:P0.k7O C0:=by change P0.1≤C0.1;rw[hP0_eq,lad S0 S hdom0 C_i];exact hPC
 obtain⟨xS,hxS_form,hmaxS⟩:=lvm hnoX hG P hPC
 have hRC0:gfB S C_i=0:=lvf hG hunr
 obtain⟨_,hderZ_u_ne0,_,hord_R,gS,hzkS,_,_,hlen_g_le⟩:=
  lvn hnoZ hG hRC0 P hPC hxS_form hmaxS
 let uS:P.1:=kZy S P C_i
 have hderZ_x:lbB C K xS.1=0:=by
  rcases hxS_form with ⟨c,hc⟩ | hinv
  · rw[hc,map_sub,lbF,Derivation.map_algebraMap,sub_self]
  · rw[hinv,Derivation.leibniz_inv,lbF,smul_zero]
 have hjac_S:=lcd S P hmaxS
 have hderX_x_ne0:lbv C K xS.1≠0:=fun h0=>by
  have h1:jac (C:=C) uS.1 xS.1=0:=by unfold jac;rw[hderZ_x,h0];ring
  exact hjac_S.1 h1
 have hDuS_mem:∀a:P.1,lbB C K a.1/lbB C K uS.1∈P.1:=fun a=>by
  have heq:lbB C K a.1/lbB C K uS.1=jac (C:=C) a.1 xS.1/jac (C:=C) uS.1 xS.1:=by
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
  have h1:=k8z S P C_i hPC
  have hgen:∀(R₁ R₂ D₁ D₂:Subalgebra C K) [IsLocalRing R₁] [IsLocalRing R₂] [IsLocalRing D₁] [IsLocalRing D₂]
    (hR:R₁=R₂)(hD:D₁=D₂)(h1:R₁≤D₁)(h2:R₂≤D₂)(u:K)(hu1:u∈R₁)(hu2:u∈R₂),
    (maximalIdeal D₁).comap (Subalgebra.inclusion h1).toRingHom=Ideal.span ({(⟨u,hu1⟩:R₁)}:Set R₁) →
    (maximalIdeal D₂).comap (Subalgebra.inclusion h2).toRingHom=Ideal.span ({(⟨u,hu2⟩:R₂)}:Set R₂):=by
   rintro R _ D _ _ _ _ _ rfl rfl _ _ _ _ _ h;exact h
  exact hgen P.1 P0.1 C_i.1 C0.1 hP0_eq.symm (lad S0 S hdom0 C_i).symm hPC hP0C uS.1 uS.2 u0.2 h1
 have hg0_ord:S0.k7P C0 g0.1=0:=by
  rw[laW (lad S0 S hdom0 C_i)]
  have hord_z1:S.k7P C_i (zk C K-algebraMap C K z_i)=1:=
   (lvn hnoZ hG hRC0 P hPC hxS_form hmaxS).1
  have hord_u1:S.k7P C_i uS.1=1:=k8G S P C_i hPC
  have hu1:uS.1≠0:=fun h=>k8x S P C_i (Subtype.ext h)
  have hg1:gS.1≠0:=fun h=>lvA z_i (by rw[hzkS,h,mul_zero])
  have hmul:=lco S C_i hu1 hg1
  rw[←hzkS,hord_z1,hord_u1] at hmul;change S.k7P C_i gS.1=0;omega
 have hDu0_mem:∀a:P0.1,lbB C K a.1/lbB C K u0.1∈P0.1:=fun a=>
  (Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) _).mpr
   (hDuS_mem ⟨a.1,(Set.ext_iff.mp (congr_arg SetLike.coe hP0_eq) a.1).mp a.2⟩)
 obtain⟨data⟩:=lwc S0 hDC0 P0 hP0D hP0C hmax0 hC0_eq hzkS hg0_ord
  hderZ_x hderZ_u_ne0 hDu0_mem
 let lv6:=data.lv6
 let lv5:=data.lv5
 let S_end:=k89 lv6 lv5
 let hdom_step:=k9e lv6 lv5
 let hdom_end0:k73 S_end.toProjModel S0.toProjModel:=hdom_step.trans data.lwn
 let D_prev:=laa lv6 S0 data.lwn D0
 let D_end:=laa S_end lv6 hdom_step D_prev
 let E_end:=k9n lv6 lv5
 have hDend_tr0:D_end=laa S_end S0 hdom_end0 D0:=
  lwz S_end lv6 S0 hdom_step data.lwn D0
 have hloc_P_eq:laJ S0 P0 D0 C0=laJ S P D_j C_i:=
  laN hP0_eq (lad S0 S hdom0 D_j) (lad S0 S hdom0 C_i)
 have hn_r_lt_p:data.n_r<p:=by
  have hlen_g0:k4t.k4H P0.1 g0 u0=k4t.k4H P.1 gS uS:=by
   have hgen:∀(R₁ R₂:Subalgebra C K) (hEq:R₁=R₂) (a b:K) (ha1:a∈R₁) (hb1:b∈R₁)
     (ha2:a∈R₂)(hb2:b∈R₂),
     k4t.k4H R₁ ⟨a,ha1⟩ ⟨b,hb1⟩ =
     k4t.k4H R₂ ⟨a,ha2⟩ ⟨b,hb2⟩:=by rintro R _ rfl _ _ _ _ _ _;rfl
   exact hgen P0.1 P.1 hP0_eq gS.1 uS.1 g0.2 u0.2 gS.2 uS.2
  have hDC_le_D:(laJ S P D_j C_i:ℤ)≤ inter S (lvo S) (Finsupp.single C_i 1):=by
   have hloc_le:(laJ S P D_j C_i:ℤ)≤ inter S (Finsupp.single D_j 1) (Finsupp.single C_i 1):=by
    rw[laE,one_mul,one_mul,la8 S hDC]
    unfold la1;rw[dite_eq_right hDC,Nat.cast_sum]
    exact_mod_cast Finset.single_le_sum (f:=fun Q=>laJ S Q D_j C_i)
     (fun _ _=>Nat.zero_le _) ((lap S hDC).mem_toFinset.mpr ⟨hPD,hPC⟩)
   have hrem_nn:0≤lvo S-Finsupp.single D_j 1:=fun W=>by
    rw[Finsupp.zero_apply,Finsupp.sub_apply,lvp]
    by_cases hW:W=D_j
    · subst hW;rw[ite_eq_left hDj_supp,Finsupp.single_eq_same];omega
    · rw[Finsupp.single_eq_of_ne hW];split_ifs<;>omega
   have hdisj:Disjoint (lvo S-Finsupp.single D_j 1).support (Finsupp.single C_i (1:ℤ)).support:=by
    rw[Finset.disjoint_right];intro W hW hmem
    have hW_eq:W=C_i:=Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
    subst hW_eq
    have hne:=Finsupp.mem_support_iff.mp hmem
    rw[Finsupp.sub_apply,Finsupp.single_eq_of_ne hDC.symm,sub_zero,lvp,
     ite_eq_right] at hne
    · exact hne rfl
    · intro hC_supp
      have hneC:=Finsupp.mem_support_iff.mp hC_supp
      rw[lva,lvk hnoZ hG,ite_eq_right (by omega)] at hneC
      exact hneC rfl
   have hrem_inter:=lvc hrem_nn (Finsupp.single_nonneg.mpr (by omega)) hdisj
   rw[map_sub,LinearMap.sub_apply] at hrem_inter;omega
  have hnr_le:=data.lws
  dsimp only[uS] at hlen_g0
  omega
 let m_prev:=k9H lv5.1 (kZy lv6 lv5 D_prev)
 have hm_pos:1≤ m_prev:=
  (k9K (k8x lv6 lv5 D_prev)).mpr
   (IsLocalRing.le_maximalIdeal
    (k8z lv6 lv5 D_prev data.lwk ▸
     (k8H lv6 lv5 D_prev data.lwk).1).ne_top
    (Ideal.subset_span rfl))
 by_cases hm2:2≤ m_prev
 ·
  have hdrop:=data.lwo hm2
  have hsum_nn:(0:ℤ)≤ ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ):=
   Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
  refine⟨S_end,hdom_end0,data.lwq, ?_,Or.inl ?_⟩
  · rw[←hDend_tr0];dsimp only[D0,D_prev,D_end,S_end,lv6,lv5,hdom_step] at hdrop ⊢;omega
  · rw[←hDend_tr0];dsimp only[D0,D_prev,D_end,S_end,lv6,lv5,hdom_step] at hdrop hloc_P_eq ⊢;omega
 ·
  have hm1:m_prev=1:=by omega
  have hED_inter:inter S_end (Finsupp.single E_end 1) (Finsupp.single D_end 1)=1:=by
   have hpb:=k9g lv6 lv5 D_prev
   have hDeq:Finsupp.single D_end 1=k8J S_end lv6 (Finsupp.single D_prev 1) -
     (m_prev:ℤ)•Finsupp.single E_end 1:=by rw[hpb];abel
   rw[hDeq,map_sub,map_smul,inter_comm S_end (Finsupp.single E_end 1),
    laC lv6 lv5,lav lv6 lv5,hm1]
   simp
  have hED_ne:E_end≠D_end:=(lbe lv6 lv5 D_prev).symm
  let comm:=(lap S_end hED_ne).toFinset
  have hsum_comm:(∑Q∈comm,laJ S_end Q E_end D_end:ℤ)=1:=by
   have h1:=hED_inter
   rw[laE,one_mul,one_mul,la8 S_end hED_ne] at h1
   unfold la1 at h1;rw[dite_eq_right hED_ne,Nat.cast_sum] at h1;exact h1
  have hcomm_pos:∀Q∈comm,(1:ℤ)≤(laJ S_end Q E_end D_end:ℤ):=fun Q hQ=>by
   have h:=(laR S_end Q hED_ne).mpr ((lap S_end hED_ne).mem_toFinset.mp hQ)
   omega
  have hcomm_card:comm.card=1:=by
   have hle:(comm.card:ℤ)≤1:=by
    calc (comm.card:ℤ)= ∑_∈comm,(1:ℤ):=by simp
     _≤ ∑Q∈comm,(laJ S_end Q E_end D_end:ℤ):=Finset.sum_le_sum hcomm_pos
     _=1:=hsum_comm
   have hne:comm.Nonempty:=by
    by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.sum_empty] at hsum_comm
    exact zero_ne_one hsum_comm
   have hge:=Finset.one_le_card.mpr hne;omega
  obtain⟨Q₀,hcomm_eq⟩:=Finset.card_eq_one.mp hcomm_card
  have hQ₀_mem:Q₀∈comm:=hcomm_eq.symm ▸ Finset.mem_singleton_self Q₀
  obtain⟨hQ₀_E,hQ₀_D⟩:=(lap S_end hED_ne).mem_toFinset.mp hQ₀_mem
  have hQ₀_uniq:∀Q:S_end.toProjModel.k6E,Q.k7O E_end→Q.k7O D_end→Q=Q₀:=fun Q hQE hQD=>
   Finset.mem_singleton.mp (hcomm_eq ▸ (lap S_end hED_ne).mem_toFinset.mpr ⟨hQE,hQD⟩)
  have hQ₀_inter1:laJ S_end Q₀ E_end D_end=1:=by
   rw[hcomm_eq,Finset.sum_singleton] at hsum_comm;omega
  have hQ₀_map:k8B hdom_step Q₀=lv5:=k9B lv6 lv5 Q₀ hQ₀_E
  rcases k9d lv6 lv5 data.lwr Q₀ hQ₀_map with
   ⟨w₀,hPQ₀,htQ₀,hmaxQ₀⟩ | ⟨c,hPQ₀,htQ₀,hmaxQ₀⟩
  ·
   obtain⟨W_S,hWS_mem,hWS_ge⟩:=
    lwJ hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
     hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
     hPQ₀ htQ₀ hmaxQ₀
   have hdom_r:=k73.refl S0.toProjModel
   have hD0_st:laa S0 S0 hdom_r D0=D0:=Subtype.ext (lad S0 S0 hdom_r D0)
   refine⟨S0,hdom_r,fun Q _=>⟨Q,rfl,k8E (k8D hdom_r Q) le_rfl⟩,
    by rw[hD0_st],Or.inl ?_⟩
   rw[hD0_st,sub_self,zero_add]
   have hle_sum:(laJ S P W_S D_j:ℤ) ≤
     ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ):=
    Finset.single_le_sum (f:=fun W=>(laJ S P W D_j:ℤ)) (fun _ _=>Nat.cast_nonneg _) hWS_mem
   omega
  ·
   by_cases hc0:c=0
   ·
    subst hc0
    rw[map_zero,sub_zero] at hmaxQ₀
    obtain⟨htang,_,v,hv_dom,hdiff_ge1⟩:=
     lwI hdom0 hnoZ0 hDj_Xhoriz hXbar_nc hfin_X hsep_X hP0_map hxS_form
      data hm1 Q₀ hQ₀_E hQ₀_D hQ₀_uniq hPQ₀ htQ₀ hmaxQ₀
    have hdrop:=data.lwp hm1 htang
    have hadj_le:inter S_end (k1G S_end+Finsupp.single D_end 1) (Finsupp.single D_end 1) ≤
      inter S0 (k1G S0+Finsupp.single D0 1) (Finsupp.single D0 1):=by
     have h1:1≤laJ S0 P0 D0 C0:=(laR S0 P0 hDC0).mpr ⟨hP0D,hP0C⟩
     dsimp only[D0,C0,D_prev,D_end,S_end,lv6,lv5,hdom_step] at hdrop h1 ⊢;omega
    refine⟨S_end,hdom_end0,data.lwq,by rwa[←hDend_tr0],Or.inr ⟨v,hv_dom, ?_⟩⟩
    rw[←hDend_tr0]
    dsimp only[D0,C0,D_prev,D_end,S_end,lv6,lv5,hdom_step] at hdrop hloc_P_eq ⊢
    omega
   ·
    let uQ:Q₀.1:=⟨data.lwA.1,hPQ₀ data.lwA.2⟩
    let sQ:Q₀.1:=⟨data.lwB.1/data.lwA.1,htQ₀⟩
    have hsQ_not_m:sQ∉maximalIdeal Q₀.1:=fun hm=>by
     have hsub:sQ-algebraMap C Q₀.1 c∈maximalIdeal Q₀.1:=
      hmaxQ₀.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
     have hc_m:algebraMap C Q₀.1 c∈maximalIdeal Q₀.1:=by
      have:=(maximalIdeal Q₀.1).sub_mem hm hsub;rwa[sub_sub_cancel] at this
     exact(IsLocalRing.mem_maximalIdeal _).mp hc_m ((IsUnit.mk0 c hc0).map _)
    have hw_mem:data.lwA.1/data.lwB.1∈Q₀.1:=by
     have hinv:=lve (x:=sQ) hsQ_not_m
     rwa[inv_div] at hinv
    let xQ:Q₀.1:=⟨data.lwB.1,hPQ₀ data.lwB.2⟩
    let wQ:Q₀.1:=⟨data.lwA.1/data.lwB.1,hw_mem⟩
    have hx1:data.lwB.1≠0:=fun h=>
     (k4s.k4P data.lwr).1 (Subtype.ext h)
    have hu1:data.lwA.1≠0:=fun h=>
     (k4s.k4P (by rw[data.lwr,Set.pair_comm])).1 (Subtype.ext h)
    have hmaxQ₀':maximalIdeal Q₀.1=Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1):=by
     rw[hmaxQ₀];apply le_antisymm
     · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       refine⟨?_, ?_⟩
       · have heq:uQ=wQ*xQ:=Subtype.ext (by
          change data.lwA.1=(data.lwA.1/data.lwB.1)*data.lwB.1;rw[div_mul_cancel₀ _ hx1])
         change uQ∈Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left wQ (Ideal.subset_span (Set.mem_insert _ _))
       · have heq:sQ-algebraMap C Q₀.1 c=(- algebraMap C Q₀.1 c*sQ)*(wQ-algebraMap C Q₀.1 c⁻¹):=
          Subtype.ext (by
           change data.lwB.1/data.lwA.1-algebraMap C K c =
            (-(algebraMap C K c)*(data.lwB.1/data.lwA.1)) *
            (data.lwA.1/data.lwB.1-algebraMap C K c⁻¹)
           rw[map_inv₀];field_simp [hx1,hu1,(map_ne_zero (algebraMap C K)).mpr hc0];ring)
         change sQ-algebraMap C Q₀.1 c∈Ideal.span ({xQ,wQ-algebraMap C Q₀.1 c⁻¹}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
     · rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
       refine⟨?_, ?_⟩
       · have heq:xQ=sQ*uQ:=Subtype.ext (by
          change data.lwB.1=(data.lwB.1/data.lwA.1)*data.lwA.1;rw[div_mul_cancel₀ _ hu1])
         change xQ∈Ideal.span ({uQ,sQ-algebraMap C Q₀.1 c}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left sQ (Ideal.subset_span (Set.mem_insert _ _))
       · have heq:wQ-algebraMap C Q₀.1 c⁻¹=(- algebraMap C Q₀.1 c⁻¹*wQ)*(sQ-algebraMap C Q₀.1 c):=
          Subtype.ext (by
           change data.lwA.1/data.lwB.1-algebraMap C K c⁻¹ =
            (-(algebraMap C K c⁻¹)*(data.lwA.1/data.lwB.1)) *
            (data.lwB.1/data.lwA.1-algebraMap C K c)
           rw[map_inv₀];field_simp [hx1,hu1,(map_ne_zero (algebraMap C K)).mpr hc0];ring)
         change wQ-algebraMap C Q₀.1 c⁻¹∈Ideal.span ({uQ,sQ-algebraMap C Q₀.1 c}:Set Q₀.1)
         rw[heq];exact(Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    obtain⟨W_S,hWS_mem,hWS_ge⟩:=
     lwJ hdom0 hnoZ hnoZ0 hDj_z0 hDj_zhoriz hDj_Xhoriz hP0_eq hxS_form
      hmax0 hzkS hderZ_u_ne0 hord_R hp hy_z data hn_r_lt_p Q₀ hQ₀_E hQ₀_D hQ₀_uniq hQ₀_inter1
      hPQ₀ hw_mem hmaxQ₀'
    have hdom_r:=k73.refl S0.toProjModel
    have hD0_st:laa S0 S0 hdom_r D0=D0:=Subtype.ext (lad S0 S0 hdom_r D0)
    refine⟨S0,hdom_r,fun Q _=>⟨Q,rfl,k8E (k8D hdom_r Q) le_rfl⟩,
     by rw[hD0_st],Or.inl ?_⟩
    rw[hD0_st,sub_self,zero_add]
    have hle_sum:(laJ S P W_S D_j:ℤ) ≤
      ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ):=
     Finset.single_le_sum (f:=fun W=>(laJ S P W D_j:ℤ)) (fun _ _=>Nat.cast_nonneg _) hWS_mem
    omega
end InsepCases
section UnifiedBound
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
theorem lwL{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  {D_j:S.toProjModel.gfg}(hDj_supp:D_j∈(lu9 S).support)
  (hDj_z0:S.k7P D_j (zk C K)=0)
  (hDj_zhoriz:∀c:C,S.k7P D_j (zk C K-algebraMap C K c)=0)
  (hDj_Xhoriz:S.k7P D_j (Xk C K)=0∧ ∀c:C,S.k7P D_j (Xk C K-algebraMap C K c)=0)
  (hXbar_nc:IsLocalRing.residue D_j.1 ⟨Xk C K,(k64 D_j.1 lu2).mp (by
   have:=hDj_Xhoriz.1;unfold k6J.k7P at this;omega)⟩ ∉
   Set.range (algebraMap C (IsLocalRing.ResidueField D_j.1)))
  (hfin_X:FiniteDimensional (RatFunc C) (lgc hXbar_nc))
  (hsep_X:Algebra.IsSeparable (RatFunc C) (lgc hXbar_nc))
  {p:ℕ}(hp:p.Prime)[CharP C p]
  {y_z:IsLocalRing.ResidueField D_j.1}
  (hy_z:y_z^p=IsLocalRing.residue D_j.1
   ⟨zk C K,(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)⟩)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hunr:∀i∈I,lu1 S (z i))
  (hnonexc:∀i∈I,
   inter S (lvo S) (Finsupp.single (C_i i) 1) +
   inter S (gfB S) (Finsupp.single (C_i i) 1)<(p:ℤ)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (gfB S+lvo S):=by
 let L:=IsLocalRing.ResidueField D_j.1
 let:Algebra (RatFunc C) L:=(lg4 hXbar_nc).toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>((lg4 hXbar_nc).commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (ge2.k1y C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (ge2.k1y C) (RatFunc C))).toAlgebra
 have:IsScalarTower (ge2.k1y C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (ge2.k1y C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap (ge2.k1y C) (RatFunc C) (algebraMap C _ c))
  rw[←IsScalarTower.algebraMap_apply C (ge2.k1y C) (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 have:FiniteDimensional (RatFunc C) L:=hfin_X
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_X
 have hDj_ne_C:∀i∈I,D_j≠C_i i:=fun i hi hEq=>by
  subst hEq
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[lva] at hne
  rw[lvk hnoZ (hG i hi),ite_eq_right (by omega)] at hne;exact hne rfl
 let ptsOf:{i // i∈I}→Finset S.toProjModel.k6E:=fun i=>
  (lap S (hDj_ne_C i.1 i.2)).toFinset
 have hdisj_pts:(I.attach:Set {i // i∈I}).PairwiseDisjoint ptsOf:=by
  intro i _ j _ hne
  rw[Function.onFun,Finset.disjoint_left];intro P hPi hPj
  have hPCi:=((lap S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi).2
  have hPCj:=((lap S (hDj_ne_C j.1 j.2)).mem_toFinset.mp hPj).2
  have hz_ne:z i.1≠z j.1:=fun h=>hne (Subtype.ext (hz_inj i.2 j.2 h))
  have hCi_pos:0<S.k7P (C_i i.1) (zk C K-algebraMap C K (z i.1)):=(hG i.1 i.2).1
  have hCj_pos:0<S.k7P (C_i j.1) (zk C K-algebraMap C K (z j.1)):=(hG j.1 j.2).1
  have hdisj:=lu5 geV.ljw hnoZ hz_ne hCi_pos hCj_pos
  exact hdisj.2.1 P ⟨hPCi,hPCj⟩
 let S_pts:Finset S.toProjModel.k6E:=I.attach.biUnion ptsOf
 have hS_pts_spec:∀P∈S_pts, ∃i∈I,P.k7O D_j∧P.k7O (C_i i):=fun P hP=>by
  obtain⟨i,_,hPi⟩:=Finset.mem_biUnion.mp hP
  obtain⟨hPD,hPC⟩:=(lap S (hDj_ne_C i.1 i.2)).mem_toFinset.mp hPi
  exact⟨i.1,i.2,hPD,hPC⟩
 let idx:S.toProjModel.k6E→Option ι:=fun P=>
  if h:P∈S_pts then some (hS_pts_spec P h).choose else none
 let lwM:S.toProjModel.k6E→ℤ:=fun P=>
  if h:P∈S_pts then (laJ S P D_j (C_i (hS_pts_spec P h).choose):ℤ) else 0
 have k5r:∀T:Finset S.toProjModel.k6E,T⊆S_pts →
   ∃(S_T:k6J C K) (hdom_T:k73 S_T.toProjModel S.toProjModel)
    (V_T:Finset (ge2.Place C L)),
    (∀Q∈S_pts \ T, ∃Q_T:S_T.toProjModel.k6E,Q_T.1=Q.1∧k8B hdom_T Q_T=Q) ∧
    (∀v∈V_T, ∃P∈T, ∃hPD:P.k7O D_j,lwD D_j P hPD v) ∧
    ∑P∈T,lwM P ≤
     (inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) -
      inter S_T (k1G S_T+Finsupp.single (laa S_T S hdom_T D_j) 1)
       (Finsupp.single (laa S_T S hdom_T D_j) 1)) +
     ∑v∈V_T,ge2.gfz C L v +
     ∑P∈T, ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ):=by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty=>
   intro _
   have hdom_r:=k73.refl S.toProjModel
   have hD_st:laa S S hdom_r D_j=D_j:=Subtype.ext (lad S S hdom_r D_j)
   refine⟨S,hdom_r, ∅,fun Q _=>⟨Q,rfl,k8E (k8D hdom_r Q) le_rfl⟩,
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
   have hPD:P.k7O D_j:=(hS_pts_spec P hP_S).choose_spec.2.1
   have hPC:P.k7O (C_i i):=(hS_pts_spec P hP_S).choose_spec.2.2
   have hnoZ_T:lgd S_T (zk C K):=lwN hdom_T hnoZ
   obtain⟨S_next,hdom_step,hiso_step,_,hstep_bound⟩:=
    lwK hdom_T hnoX hnoZ hnoZ_T hDj_z0 hDj_zhoriz hDj_Xhoriz hXbar_nc hfin_X hsep_X
     hp hy_z (hDj_ne_C i hi_mem) (hG i hi_mem) (hunr i hi_mem) (hnonexc i hi_mem) hDj_supp
     hPD hPC hPT_eq hPT_map
   let hdom_next:k73 S_next.toProjModel S.toProjModel:=hdom_step.trans hdom_T
   have hD_tr:laa S_next S_T hdom_step (laa S_T S hdom_T D_j) =
     laa S_next S hdom_next D_j:=
    lwz S_next S_T S hdom_step hdom_T D_j
   have hiso_next:∀Q∈S_pts \ insert P T,
     ∃Q_n:S_next.toProjModel.k6E,Q_n.1=Q.1∧k8B hdom_next Q_n=Q:=by
    intro Q hQ
    obtain⟨hQS,hQnot⟩:=Finset.mem_sdiff.mp hQ
    have hQneP:Q≠P:=fun h=>hQnot (h ▸ Finset.mem_insert_self P T)
    have hQnotT:Q∉T:=fun h=>hQnot (Finset.mem_insert_of_mem h)
    obtain⟨Q_T,hQT_eq,hQT_map⟩:=hiso_T Q (Finset.mem_sdiff.mpr ⟨hQS,hQnotT⟩)
    have hQT_ne:Q_T≠P_T:=fun h=>hQneP (hQT_map.symm.trans (h ▸ hPT_map))
    obtain⟨Q_n,hQn_eq,hQn_map⟩:=hiso_step Q_T hQT_ne
    exact⟨Q_n,hQn_eq.trans hQT_eq,(lwx hdom_step hdom_T Q_n).trans (by rw[hQn_map,hQT_map])⟩
   have hcost_P:lwM P=(laJ S P D_j (C_i i):ℤ):=by
    dsimp only[lwM];rw[dite_eq_left hP_S]
   rcases hstep_bound with hcase_other | ⟨v,hv_dom,hv_bound⟩
   · refine⟨S_next,hdom_next,V_T,hiso_next,
      fun v hv=>let⟨P',hP'T,hP'D,hdom⟩:=hVT_dom v hv;⟨P',Finset.mem_insert_of_mem hP'T,hP'D,hdom⟩, ?_⟩
     rw[Finset.sum_insert hPT,Finset.sum_insert hPT,hcost_P]
     rw[hD_tr] at hcase_other;linarith
   · have hv_not_VT:v∉V_T:=fun hv_in=>by
      obtain⟨P',hP'T,hP'D,hdom'⟩:=hVT_dom v hv_in
      exact hPT ((lwF D_j hv_dom hdom') ▸ hP'T)
     have hW_nn:(0:ℤ)≤ ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ):=
      Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
     refine⟨S_next,hdom_next,insert v V_T,hiso_next,fun w hw=> ?_, ?_⟩
     · rcases Finset.mem_insert.mp hw with rfl | hwT
       · exact⟨P,Finset.mem_insert_self P T,hPD,hv_dom⟩
       · obtain⟨P',hP'T,hP'D,hdom'⟩:=hVT_dom w hwT
         exact⟨P',Finset.mem_insert_of_mem hP'T,hP'D,hdom'⟩
     · rw[Finset.sum_insert hPT,Finset.sum_insert hv_not_VT,Finset.sum_insert hPT,hcost_P]
       rw[hD_tr] at hv_bound;linarith
 obtain⟨S_fin,hdom_fin,V_fin,_,_,hbound_fin⟩:=k5r S_pts (Finset.Subset.refl _)
 have hLHS: ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1)= ∑P∈S_pts,lwM P:=by
  rw[show S_pts=I.attach.biUnion ptsOf from rfl,Finset.sum_biUnion hdisj_pts, ←Finset.sum_attach I]
  refine Finset.sum_congr rfl fun i _=> ?_
  rw[laE,one_mul,one_mul,la8 S (hDj_ne_C i.1 i.2)]
  unfold la1;rw[dite_eq_right (hDj_ne_C i.1 i.2),Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP=> ?_
  have hPS:P∈S_pts:=Finset.mem_biUnion.mpr ⟨i,Finset.mem_attach I i,hP⟩
  dsimp only[lwM];rw[dite_eq_left hPS]
  have hi_eq:(hS_pts_spec P hPS).choose=i.1:=by
   by_contra hne
   let j:{x // x∈I}:=⟨(hS_pts_spec P hPS).choose,(hS_pts_spec P hPS).choose_spec.1⟩
   have hPj:P∈ptsOf j:=
    (lap S (hDj_ne_C j.1 j.2)).mem_toFinset.mpr (hS_pts_spec P hPS).choose_spec.2
   exact Finset.disjoint_left.mp (hdisj_pts (Finset.mem_attach I j) (Finset.mem_attach I i)
    (fun h=>hne (congr_arg Subtype.val h))) hPj hP
  rw[hi_eq]
 let D_fin:=laa S_fin S hdom_fin D_j
 have hDfin_val:D_fin.1=D_j.1:=lad S_fin S hdom_fin D_j
 let D_eq:S_fin.toProjModel.gfg:=⟨D_j.1,hDfin_val ▸ D_fin.2⟩
 have hDfin_eq:D_fin=D_eq:=Subtype.ext hDfin_val
 have hadj_fin_ge:2*(ge2.k2z C L:ℤ)-2 ≤
   inter S_fin (k1G S_fin+Finsupp.single D_fin 1) (Finsupp.single D_fin 1):=by
  rw[hDfin_eq]
  have hdef:=lvD S_fin D_eq
  unfold lvC at hdef
  have hge_eq:ge2.k2z C (IsLocalRing.ResidueField D_eq.1)=ge2.k2z C L:=rfl
  rw[hge_eq] at hdef
  omega
 have hAD_eq:inter S (gf0 S) (Finsupp.single D_j 1)=(Module.finrank (RatFunc C) L:ℤ):=by
  obtain⟨_,_,hdeg_x⟩:=lgO S (geV.liu (C:=C) (K:=K))
   hnoX hDj_Xhoriz.1 hDj_Xhoriz.2
  rwa[lgY S] at hdeg_x
 have hV_le_diff: ∑v∈V_fin,ge2.gfz C L v ≤
   2*(ge2.k2z C L:ℤ)-2+2*inter S (gf0 S) (Finsupp.single D_j 1):=by
  rw[hAD_eq, ←ge2.k3S C L]
  calc ∑v∈V_fin,ge2.gfz C L v
    ≤ ∑v∈V_fin ∪ (ge2.gfz C L).support,ge2.gfz C L v:=
     Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _=>ge2.gfA C L v)
   _=ge2.Divisor.deg C L (ge2.gfz C L):=by
     unfold ge2.Divisor.deg;rw[Finsupp.sum]
     rw[←Finset.sum_subset Finset.subset_union_right (fun v _ hnot=>by
      rw[Finsupp.notMem_support_iff.mp hnot])]
     refine Finset.sum_congr rfl fun v _=>by
      rw[ge2.Place.k1T C L v,Nat.cast_one,mul_one]
 have hW_sum_le: ∑P∈S_pts, ∑W∈(lu9 S).support.erase D_j,(laJ S P W D_j:ℤ) ≤
   inter S (Finsupp.single D_j 1) (lvo S-Finsupp.single D_j 1):=by
  rw[Finset.sum_comm]
  have hDsub_eq:lvo S-Finsupp.single D_j 1 =
    ∑W∈(lu9 S).support.erase D_j,Finsupp.single W (1:ℤ):=by
   ext W
   rw[Finsupp.sub_apply,lvp,lu7]
   by_cases hW:W=D_j
   · subst hW
     rw[ite_eq_left hDj_supp,Finsupp.single_eq_same,sub_self,
      Finset.sum_eq_zero fun U hU=>Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hU).symm]
   · rw[Finsupp.single_eq_of_ne hW,sub_zero]
     by_cases hWs:W∈(lu9 S).support
     · rw[ite_eq_left hWs,Finset.sum_eq_single W (fun _ _ hne=>Finsupp.single_eq_of_ne hne.symm)
        (fun hnot=>absurd (Finset.mem_erase.mpr ⟨hW,hWs⟩) hnot),Finsupp.single_eq_same]
     · rw[ite_eq_right hWs]
       symm
       exact Finset.sum_eq_zero fun U hU=>
        Finsupp.single_eq_of_ne (fun hWU:W=U=>hWs (hWU.symm ▸ Finset.mem_of_mem_erase hU))
  rw[hDsub_eq,map_sum]
  refine Finset.sum_le_sum fun W hW=> ?_
  have hWD:W≠D_j:=Finset.ne_of_mem_erase hW
  rw[inter_comm,laE,one_mul,one_mul,la8 S hWD]
  unfold la1;rw[dite_eq_right hWD,Nat.cast_sum]
  let commW:=(lap S hWD).toFinset
  calc ∑P∈S_pts,(laJ S P W D_j:ℤ)
    ≤ ∑P∈S_pts ∪ commW,(laJ S P W D_j:ℤ):=
     Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _=>Nat.cast_nonneg _)
   _= ∑P∈commW,(laJ S P W D_j:ℤ):=by
     rw[←Finset.sum_subset Finset.subset_union_right]
     intro P _ hnot
     have hnot_and:¬ (P.k7O W∧P.k7O D_j):=fun h=>
      hnot ((lap S hWD).mem_toFinset.mpr h)
     by_cases hPW:P.k7O W
     · rw[laQ S P W (fun hPD=>hnot_and ⟨hPW,hPD⟩)];rfl
     · rw[laP S P hPW D_j];rfl
 have hBD_nn:0≤ inter S (gf1 S) (Finsupp.single D_j 1):=by
  rw[←lg1 S];exact lgP S geV.ljw D_j
 have hRHS_eq:inter S (Finsupp.single D_j 1) (gfB S+lvo S) =
   inter S (k1G S+Finsupp.single D_j 1) (Finsupp.single D_j 1) +
   2*inter S (gf1 S) (Finsupp.single D_j 1) +
   2*inter S (gf0 S) (Finsupp.single D_j 1) +
   inter S (Finsupp.single D_j 1) (lvo S-Finsupp.single D_j 1):=by
  unfold gfB
  simp only[map_add,map_sub,map_zsmul,LinearMap.add_apply,smul_eq_mul,
   inter_comm S (Finsupp.single D_j 1) (k1G S),
   inter_comm S (Finsupp.single D_j 1) (gf0 S),
   inter_comm S (Finsupp.single D_j 1) (gf1 S)]
  ring
 rw[hLHS,hRHS_eq];linarith
theorem lwH{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  {D_j:S.toProjModel.gfg}(hDj_supp:D_j∈(lu9 S).support)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hunr:∀i∈I,lu1 S (z i))
  (hnonexc:∀i∈I,ringChar C=0 ∨
   inter S (lvo S) (Finsupp.single (C_i i) 1) +
   inter S (gfB S) (Finsupp.single (C_i i) 1)<(ringChar C:ℤ)):
  ∑i∈I,inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) ≤
   inter S (Finsupp.single D_j 1) (gfB S+lvo S):=by
 have hDj_B_pos:0< inter S (gf1 S) (Finsupp.single D_j 1):=by
  have hne:=Finsupp.mem_support_iff.mp hDj_supp;rw[lva] at hne
  by_contra hle;rw[ite_eq_right hle] at hne;exact hne rfl
 have hDj_z0:S.k7P D_j (zk C K)=0:=by
  have hnot_vert:=mt (lvy S geV.ljw hnoZ D_j).mp
   (by rw[lg1 S];omega)
  push Not at hnot_vert
  have hnn:0≤S.k7P D_j (zk C K):=hnot_vert.1
  have hle0:S.k7P D_j (zk C K)≤0:=by
   have h0:=hnot_vert.2 0;rwa[map_zero,sub_zero] at h0
  omega
 have hDj_zhoriz:∀c:C,S.k7P D_j (zk C K-algebraMap C K c)=0:=fun c=>by
  have hnot_vert:=mt (lvy S geV.ljw hnoZ D_j).mp
   (by rw[lg1 S];omega)
  push Not at hnot_vert
  have hzk_in:zk C K∈D_j.1:=(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)
  have hnn:0≤S.k7P D_j (zk C K-algebraMap C K c):=
   (k64 D_j.1 (lvA c)).mpr (D_j.1.sub_mem hzk_in (D_j.1.algebraMap_mem c))
  have hle0:=hnot_vert.2 c;omega
 have hz_in:zk C K∈D_j.1:=(k64 D_j.1 lvz).mp (by unfold k6J.k7P at hDj_z0;omega)
 let L:=IsLocalRing.ResidueField D_j.1
 let zbar:L:=IsLocalRing.residue D_j.1 ⟨zk C K,hz_in⟩
 have hzbar_nc:zbar∉Set.range (algebraMap C L):=by
  rintro ⟨c,hc⟩
  have hm:(⟨zk C K-algebraMap C K c,D_j.1.sub_mem hz_in (D_j.1.algebraMap_mem c)⟩:D_j.1)∈maximalIdeal D_j.1:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem];change zbar-algebraMap C L c=0;rw[hc,sub_self]
  have hpos:0<S.k7P D_j (zk C K-algebraMap C K c):=
   (k67 D_j.1 (lvA c)).mpr ⟨_,hm⟩
  have:=hDj_zhoriz c;omega
 obtain⟨ψ,hfin_ψ,hsep_ψ⟩:=lcD.lcK S D_j
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
 have:FiniteDimensional (RatFunc C) L:=hfin_ψ
 have:Algebra.IsSeparable (RatFunc C) L:=hsep_ψ
 by_cases hDz:lbU (L:=L) (lbt C) zbar=0
 ·
  obtain⟨⟨p,hp,hCharP,y_z,hy_z⟩,hX_horiz,hDx_ne0⟩:=
   lvZ hnoX hnoZ htame hDj_z0 hDj_zhoriz hDz
  have hX_in:Xk C K∈D_j.1:=(k64 D_j.1 lu2).mp (by
   have:=hX_horiz.1;unfold k6J.k7P at this;omega)
  let Xbar:L:=IsLocalRing.residue D_j.1 ⟨Xk C K,hX_in⟩
  have hXbar_nc:Xbar∉Set.range (algebraMap C L):=by
   rintro ⟨c,hc⟩
   have hm:(⟨Xk C K-algebraMap C K c,D_j.1.sub_mem hX_in (D_j.1.algebraMap_mem c)⟩:D_j.1)∈maximalIdeal D_j.1:=by
    rw[←Ideal.Quotient.eq_zero_iff_mem];change Xbar-algebraMap C L c=0;rw[hc,sub_self]
   have hpos:0<S.k7P D_j (Xk C K-algebraMap C K c):=
    (k67 D_j.1 (lu3 c)).mpr ⟨_,hm⟩
   have:=hX_horiz.2 c;omega
  obtain⟨hfin_X,hsep_X⟩:=lgm hXbar_nc (hDx_ne0 hX_in)
  have hringChar:ringChar C=p:=ringChar.eq C p
  have hnonexc_p:∀i∈I,
    inter S (lvo S) (Finsupp.single (C_i i) 1) +
    inter S (gfB S) (Finsupp.single (C_i i) 1)<(p:ℤ):=fun i hi=>by
   rcases hnonexc i hi with h0 | hlt
   · rw[hringChar] at h0;exact absurd h0 hp.ne_zero
   · rwa[hringChar] at hlt
  exact lwL hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hX_horiz hXbar_nc
   hfin_X hsep_X hp hy_z I z C_i hz_inj hG hunr hnonexc_p
 ·
  obtain⟨hfin_z,hsep_z⟩:=lgm hzbar_nc hDz
  exact lvL hnoX hnoZ hDj_supp hDj_z0 hDj_zhoriz hzbar_nc hfin_z hsep_z
   I z C_i hz_inj hG hunr
end UnifiedBound
end
end lwC

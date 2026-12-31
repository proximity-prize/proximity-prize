import ProximityPrize.SubmissionLower.LegacyPart050
import Mathlib.RingTheory.Artinian.Module
import ProximityPrize.SubmissionLower.LegacyPart040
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
namespace SurfaceAsympRR7000
noncomputable section
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceAtlas7000.ProjModel
open SurfaceBlowup7000 SurfaceInter7000 ProjNoetherP27000 P2CechCore7000 P2CechSerre7000
open scoped Classical
section CechHelpers
universe u v₁ v₂
variable{C:Type*} [Field C]
private def cokerRes{R S:Type*} [CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module C M₁][Module C M₂][Module C N₁][Module C N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  [Algebra C R][Algebra C S]
  [IsScalarTower C R M₁][IsScalarTower C R M₂][IsScalarTower C S N₁][IsScalarTower C S N₂]
  (r₁:M₁ →ₗ[C] N₁)(r₂:M₂ →ₗ[C] N₂)
  (fM:M₁ →ₗ[R] M₂)(fN:N₁ →ₗ[S] N₂)
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x)):
  (M₂ ⧸ LinearMap.range fM) →ₗ[C] (N₂ ⧸ LinearMap.range fN):=
 Submodule.liftQ ((LinearMap.range fM).restrictScalars C)
  (((LinearMap.range fN).mkQ.restrictScalars C).comp r₂) (by
   rintro _ ⟨x,rfl⟩
   rw[LinearMap.mem_ker,LinearMap.comp_apply]
   change Submodule.Quotient.mk (p:=LinearMap.range fN) (r₂ (fM x))=0
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨r₁ x,hcomm x⟩)
private lemma cokerRes_mk{R S:Type*} [CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module C M₁][Module C M₂][Module C N₁][Module C N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  [Algebra C R][Algebra C S]
  [IsScalarTower C R M₁][IsScalarTower C R M₂][IsScalarTower C S N₁][IsScalarTower C S N₂]
  (r₁:M₁ →ₗ[C] N₁)(r₂:M₂ →ₗ[C] N₂)
  (fM:M₁ →ₗ[R] M₂)(fN:N₁ →ₗ[S] N₂)
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x))(y:M₂):
  cokerRes r₁ r₂ fM fN hcomm (Submodule.Quotient.mk y)=Submodule.Quotient.mk (r₂ y):=
 rfl
private lemma coker_awayLoc{R S:Type*} [CommRing R][CommRing S]
  {M₁ M₂ N₁ N₂:Type*} [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup N₁][AddCommGroup N₂]
  [Module C M₁][Module C M₂][Module C N₁][Module C N₂]
  [Module R M₁][Module R M₂][Module S N₁][Module S N₂]
  [Algebra C R][Algebra C S]
  [IsScalarTower C R M₁][IsScalarTower C R M₂][IsScalarTower C S N₁][IsScalarTower C S N₂]
  {i:R →+* S}{s:R}
  {r₁:M₁ →ₗ[C] N₁}{r₂:M₂ →ₗ[C] N₂}
  (h1:IsAwayLoc i s r₁)(h2:IsAwayLoc i s r₂)
  {fM:M₁ →ₗ[R] M₂}{fN:N₁ →ₗ[S] N₂}
  (hcomm:∀x,fN (r₁ x)=r₂ (fM x)):
  IsAwayLoc i s (cokerRes r₁ r₂ fM fN hcomm):=by
 refine⟨fun a q=> ?_,fun q=> ?_,fun q hq=> ?_⟩
 · obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change cokerRes r₁ r₂ fM fN hcomm (Submodule.Quotient.mk (a•y)) =
    Submodule.Quotient.mk (i a•r₂ y)
   rw[cokerRes_mk,h2.map_smul]
 · obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   obtain⟨n,x,hx⟩:=h2.surj y
   refine⟨n,Submodule.Quotient.mk x, ?_⟩
   rw[cokerRes_mk,hx];rfl
 · obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   rw[cokerRes_mk,Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y₁,hy₁⟩:=hq
   obtain⟨n₁,x₁,hx₁⟩:=h1.surj y₁
   have hker2:r₂ (s^n₁•x-fM x₁)=0:=by
    rw[map_sub,h2.map_smul,map_pow, ←hy₁, ←hcomm,hx₁,map_smul,sub_self]
   obtain⟨n₂,hn₂⟩:=h2.ker (s^n₁•x-fM x₁) hker2
   refine⟨n₂+n₁, ?_⟩
   change Submodule.Quotient.mk (p:=LinearMap.range fM) (s^(n₂+n₁)•x)=0
   rw[Submodule.Quotient.mk_eq_zero]
   refine⟨s^n₂•x₁, ?_⟩
   rw[map_smul,pow_add,mul_smul]
   rw[smul_sub,sub_eq_zero] at hn₂
   exact hn₂.symm
def cokerCoh{C:Type u} [Field C]{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (φ:P2Coh.Hom F G):P2Coh.{u,v₂} C where
 M0:=G.M0 ⧸ LinearMap.range φ.f0
 M1:=G.M1 ⧸ LinearMap.range φ.f1
 M2:=G.M2 ⧸ LinearMap.range φ.f2
 M01:=G.M01 ⧸ LinearMap.range φ.f01
 M02:=G.M02 ⧸ LinearMap.range φ.f02
 M12:=G.M12 ⧸ LinearMap.range φ.f12
 M012:=G.M012 ⧸ LinearMap.range φ.f012
 fin0:=Module.Finite.of_surjective (LinearMap.range φ.f0).mkQ (Submodule.mkQ_surjective _)
 fin1:=Module.Finite.of_surjective (LinearMap.range φ.f1).mkQ (Submodule.mkQ_surjective _)
 fin2:=Module.Finite.of_surjective (LinearMap.range φ.f2).mkQ (Submodule.mkQ_surjective _)
 r0_01:=cokerRes F.r0_01 G.r0_01 φ.f0 φ.f01 φ.comm0_01
 r1_01:=cokerRes F.r1_01 G.r1_01 φ.f1 φ.f01 φ.comm1_01
 r0_02:=cokerRes F.r0_02 G.r0_02 φ.f0 φ.f02 φ.comm0_02
 r2_02:=cokerRes F.r2_02 G.r2_02 φ.f2 φ.f02 φ.comm2_02
 r1_12:=cokerRes F.r1_12 G.r1_12 φ.f1 φ.f12 φ.comm1_12
 r2_12:=cokerRes F.r2_12 G.r2_12 φ.f2 φ.f12 φ.comm2_12
 r01_012:=cokerRes F.r01_012 G.r01_012 φ.f01 φ.f012 φ.comm01_012
 r02_012:=cokerRes F.r02_012 G.r02_012 φ.f02 φ.f012 φ.comm02_012
 r12_012:=cokerRes F.r12_012 G.r12_012 φ.f12 φ.f012 φ.comm12_012
 loc0_01:=coker_awayLoc F.loc0_01 G.loc0_01 φ.comm0_01
 loc1_01:=coker_awayLoc F.loc1_01 G.loc1_01 φ.comm1_01
 loc0_02:=coker_awayLoc F.loc0_02 G.loc0_02 φ.comm0_02
 loc2_02:=coker_awayLoc F.loc2_02 G.loc2_02 φ.comm2_02
 loc1_12:=coker_awayLoc F.loc1_12 G.loc1_12 φ.comm1_12
 loc2_12:=coker_awayLoc F.loc2_12 G.loc2_12 φ.comm2_12
 loc01_012:=coker_awayLoc F.loc01_012 G.loc01_012 φ.comm01_012
 loc02_012:=coker_awayLoc F.loc02_012 G.loc02_012 φ.comm02_012
 loc12_012:=coker_awayLoc F.loc12_012 G.loc12_012 φ.comm12_012
 comm0:=fun q=>by
  obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg Submodule.Quotient.mk (G.comm0 y)
 comm1:=fun q=>by
  obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg Submodule.Quotient.mk (G.comm1 y)
 comm2:=fun q=>by
  obtain⟨y,rfl⟩:=Submodule.Quotient.mk_surjective _ q
  exact congr_arg Submodule.Quotient.mk (G.comm2 y)
def cokerProj{C:Type u} [Field C]{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (φ:P2Coh.Hom F G):P2Coh.Hom G (cokerCoh φ) where
 f0:=(LinearMap.range φ.f0).mkQ
 f1:=(LinearMap.range φ.f1).mkQ
 f2:=(LinearMap.range φ.f2).mkQ
 f01:=(LinearMap.range φ.f01).mkQ
 f02:=(LinearMap.range φ.f02).mkQ
 f12:=(LinearMap.range φ.f12).mkQ
 f012:=(LinearMap.range φ.f012).mkQ
 comm0_01:=fun _=>rfl
 comm1_01:=fun _=>rfl
 comm0_02:=fun _=>rfl
 comm2_02:=fun _=>rfl
 comm1_12:=fun _=>rfl
 comm2_12:=fun _=>rfl
 comm01_012:=fun _=>rfl
 comm02_012:=fun _=>rfl
 comm12_012:=fun _=>rfl
def sesOfInj{C:Type u} [Field C]{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}(φ:P2Coh.Hom F G)
  (h0:Function.Injective φ.f0)(h1:Function.Injective φ.f1)(h2:Function.Injective φ.f2)
  (h01:Function.Injective φ.f01)(h02:Function.Injective φ.f02)(h12:Function.Injective φ.f12)
  (h012:Function.Injective φ.f012):
  P2Coh.SES F G (cokerCoh φ) where
 ι:=φ
 π:=cokerProj φ
 inj0:=h0
 inj1:=h1
 inj2:=h2
 inj01:=h01
 inj02:=h02
 inj12:=h12
 inj012:=h012
 surj0:=Submodule.mkQ_surjective _
 surj1:=Submodule.mkQ_surjective _
 surj2:=Submodule.mkQ_surjective _
 surj01:=Submodule.mkQ_surjective _
 surj02:=Submodule.mkQ_surjective _
 surj12:=Submodule.mkQ_surjective _
 surj012:=Submodule.mkQ_surjective _
 exact0:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact1:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact2:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact01:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact02:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact12:=fun _=>Submodule.Quotient.mk_eq_zero _
 exact012:=fun _=>Submodule.Quotient.mk_eq_zero _
lemma chi_cokerCoh_of_inj{C:Type u} [Field C]{F:P2Coh.{u,v₁} C}{G:P2Coh.{u,v₂} C}
  (φ:P2Coh.Hom F G)
  (h0:Function.Injective φ.f0)(h1:Function.Injective φ.f1)(h2:Function.Injective φ.f2)
  (h01:Function.Injective φ.f01)(h02:Function.Injective φ.f02)(h12:Function.Injective φ.f12)
  (h012:Function.Injective φ.f012):
  P2Coh.chi G=P2Coh.chi F+P2Coh.chi (cokerCoh φ):=
 P2CechCore7000.chi_add_of_ses (sesOfInj φ h0 h1 h2 h01 h02 h12 h012)
lemma chi_eq_alt_finrank(F:P2Coh C)
  [FiniteDimensional C F.M0][FiniteDimensional C F.M1][FiniteDimensional C F.M2]
  [FiniteDimensional C F.M01][FiniteDimensional C F.M02][FiniteDimensional C F.M12]
  [FiniteDimensional C F.M012]:
  P2Coh.chi F =
   ((Module.finrank C F.M0:ℤ)+Module.finrank C F.M1+Module.finrank C F.M2) -
   ((Module.finrank C F.M01:ℤ)+Module.finrank C F.M02+Module.finrank C F.M12) +
   (Module.finrank C F.M012:ℤ):=by
 have:FiniteDimensional C F.C0:=inferInstanceAs (FiniteDimensional C (F.M0×F.M1×F.M2))
 have:FiniteDimensional C F.C1:=inferInstanceAs (FiniteDimensional C (F.M01×F.M02×F.M12))
 have:FiniteDimensional C F.C2:=inferInstanceAs (FiniteDimensional C F.M012)
 have hC0:Module.finrank C F.C0 =
   Module.finrank C F.M0+Module.finrank C F.M1+Module.finrank C F.M2:=by
  change Module.finrank C (F.M0×F.M1×F.M2)=_
  rw[Module.finrank_prod,Module.finrank_prod];omega
 have hC1:Module.finrank C F.C1 =
   Module.finrank C F.M01+Module.finrank C F.M02+Module.finrank C F.M12:=by
  change Module.finrank C (F.M01×F.M02×F.M12)=_
  rw[Module.finrank_prod,Module.finrank_prod];omega
 have hC2:Module.finrank C F.C2=Module.finrank C F.M012:=rfl
 have hrk0:Module.finrank C (LinearMap.range F.d0)+Module.finrank C F.H0=Module.finrank C F.C0:=
  LinearMap.finrank_range_add_finrank_ker F.d0
 have hrk1:Module.finrank C (LinearMap.range F.d1)+Module.finrank C (LinearMap.ker F.d1)=Module.finrank C F.C1:=
  LinearMap.finrank_range_add_finrank_ker F.d1
 have hH1:Module.finrank C F.H1+Module.finrank C (LinearMap.range F.d0)=Module.finrank C (LinearMap.ker F.d1):=by
  have hq:=Submodule.finrank_quotient_add_finrank ((LinearMap.range F.d0).comap (LinearMap.ker F.d1).subtype)
  have hle:LinearMap.range F.d0≤LinearMap.ker F.d1:=by
   rintro _ ⟨x,rfl⟩;exact LinearMap.mem_ker.mpr (F.d1_d0 x)
  have heq_rg:Module.finrank C ((LinearMap.range F.d0).comap (LinearMap.ker F.d1).subtype) =
    Module.finrank C (LinearMap.range F.d0):=by
   refine LinearEquiv.finrank_eq
    { toFun:=fun x=>⟨x.1.1,x.2⟩
      invFun:=fun y=>⟨⟨y.1,hle y.2⟩,y.2⟩
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  rw[heq_rg] at hq
  exact hq
 have hH2:Module.finrank C F.H2+Module.finrank C (LinearMap.range F.d1)=Module.finrank C F.C2:=
  Submodule.finrank_quotient_add_finrank (LinearMap.range F.d1)
 unfold P2Coh.chi
 omega
private lemma isAwayLoc_pi_equiv{A B: Type*} [CommRing A][CommRing B]
    {M N: Type*} [AddCommGroup M][AddCommGroup N][Module C M][Module C N]
    [Module A M][Module B N][Algebra C A][Algebra C B]
    [IsScalarTower C A M][IsScalarTower C B N]
    {i: A →+* B}{s: A}(hs_unit: IsUnit (i s)){r: M →ₗ[C] N}(hloc: IsAwayLoc i s r)
    {Z: Type*} [Fintype Z](L: Z→ Type*) [∀p, AddCommGroup (L p)] [∀p, Module C (L p)]
    (e: M ≃ₗ[C](p: Z)→ L p)
    (f:∀p: Z, L p →ₗ[C] L p)(he_s:∀(x: M)(p: Z), e (s • x) p= f p (e x p))
    (keep: Z→ Prop)[DecidablePred keep]
    (hbij:∀p, keep p→ Function.Bijective (f p))
    (hnil:∀p, ¬ keep p→ ∃k: ℕ, ∀v: L p, ((f p) ^ k) v= 0):
    ∃eN: N ≃ₗ[C] (p: {p: Z // keep p})→ L p.1,
      (∀(x: M)(p: {p: Z // keep p}), eN (r x) p= e x p.1) ∧
      (∀(n: ℕ)(y: N)(p: {p: Z // keep p}), eN ((i s) ^ n • y) p= ((f p.1) ^ n) (eN y p)):= by
  classical
  have he_spow:∀(k: ℕ) (x: M) (p: Z), e (s ^ k • x) p= ((f p) ^ k) (e x p):= by
    intro k;induction k with
    | zero=>intro x p;simp
    | succ k ih=>
      intro x p
      rw[pow_succ', mul_smul, he_s, ih, pow_succ', mul_apply_eq_comp]
  let fEquiv (p: {p: Z // keep p}): L p.1 ≃ₗ[C] L p.1:= LinearEquiv.ofBijective (f p.1) (hbij p.1 p.2)
  have hf_pow_equiv:∀(p: {p: Z // keep p}) (n: ℕ) (v: L p.1),
      ((f p.1) ^ n) (((fEquiv p).symm.toLinearMap ^ n) v)= v:= fun p n=>by
    induction n with
    | zero=>intro v;simp
    | succ n ih=>
      intro v
      rw[pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      exact(fEquiv p).apply_symm_apply v
  have hf_pow_inj:∀(p: {p: Z // keep p}) (n: ℕ), Function.Injective ((f p.1) ^ n):= fun p n=>by
    induction n with
    | zero=>intro _ _ h;simpa using h
    | succ n ih=>
      intro v₁ v₂ h
      rw[pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact ih ((hbij p.1 p.2).1 h)
  let toFun (y: N) (p: {p: Z // keep p}): L p.1:=
    let n:= (hloc.surj y).choose
    let x:= (hloc.surj y).choose_spec.choose
    ((fEquiv p).symm.toLinearMap ^ n) (e x p.1)
  have htoFun_eq:∀(y: N) (n: ℕ) (x: M), r x= (i s) ^ n • y →
      ∀p: {p: Z // keep p}, toFun y p= ((fEquiv p).symm.toLinearMap ^ n) (e x p.1):= by
    intro y n x hx p
    let n₀:= (hloc.surj y).choose
    let x₀:= (hloc.surj y).choose_spec.choose
    have hx₀: r x₀= (i s) ^ n₀ • y:= (hloc.surj y).choose_spec.choose_spec
    have hker: r (s ^ n • x₀ - s ^ n₀ • x)= 0:= by
      rw[map_sub, hloc.map_smul, hloc.map_smul, map_pow, map_pow, hx₀, hx, smul_smul, smul_smul,
        mul_comm ((i s) ^ n), sub_self]
    obtain⟨k, hk⟩:= hloc.ker _ hker
    have hk_eq: s ^ (k + n) • x₀= s ^ (k + n₀) • x:= by
      rw[smul_sub, sub_eq_zero, smul_smul, smul_smul, ←pow_add, ←pow_add] at hk;exact hk
    have hval:= congr_arg (fun m: M=>e m p.1) hk_eq
    rw[he_spow, he_spow] at hval
    apply hf_pow_inj p (k + n + n₀)
    have h1: ((f p.1) ^ (k + n + n₀)) (toFun y p)= ((f p.1) ^ (k + n)) (e x₀ p.1):= by
      rw[pow_add, mul_apply_eq_comp];exact congr_arg _ (hf_pow_equiv p n₀ (e x₀ p.1))
    have h2: ((f p.1) ^ (k + n + n₀)) (((fEquiv p).symm.toLinearMap ^ n) (e x p.1)) =
        ((f p.1) ^ (k + n₀)) (e x p.1):= by
      rw[show k + n + n₀= (k + n₀) + n by omega, pow_add, mul_apply_eq_comp]
      exact congr_arg _ (hf_pow_equiv p n (e x p.1))
    rw[h1, h2, hval]
  let φ: N →ₗ[C] (p: {p: Z // keep p})→ L p.1:=
    { toFun:= toFun
      map_add':= fun y₁ y₂=>funext fun p=>by
        obtain⟨n₁, x₁, hx₁⟩:= hloc.surj y₁
        obtain⟨n₂, x₂, hx₂⟩:= hloc.surj y₂
        have h12: r (s ^ n₂ • x₁ + s ^ n₁ • x₂)= (i s) ^ (n₁ + n₂) • (y₁ + y₂):= by
          rw[map_add, hloc.map_smul, hloc.map_smul, map_pow, map_pow, hx₁, hx₂, smul_smul, smul_smul,
            ←pow_add, ←pow_add, add_comm n₂ n₁, ←smul_add]
        change toFun (y₁ + y₂) p= toFun y₁ p + toFun y₂ p
        rw[htoFun_eq (y₁ + y₂) (n₁ + n₂) _ h12 p, htoFun_eq y₁ n₁ x₁ hx₁ p, htoFun_eq y₂ n₂ x₂ hx₂ p]
        apply hf_pow_inj p (n₁ + n₂)
        rw[hf_pow_equiv, map_add, map_add, Pi.add_apply, he_spow, he_spow]
        have ha: ((f p.1) ^ (n₁ + n₂)) (((fEquiv p).symm.toLinearMap ^ n₁) (e x₁ p.1)) =
            ((f p.1) ^ n₂) (e x₁ p.1):= by
          rw[add_comm n₁ n₂, pow_add, mul_apply_eq_comp];exact congr_arg _ (hf_pow_equiv p n₁ _)
        have hb: ((f p.1) ^ (n₁ + n₂)) (((fEquiv p).symm.toLinearMap ^ n₂) (e x₂ p.1)) =
            ((f p.1) ^ n₁) (e x₂ p.1):= by
          rw[pow_add, mul_apply_eq_comp];exact congr_arg _ (hf_pow_equiv p n₂ _)
        rw[ha, hb]
      map_smul':= fun c y=>funext fun p=>by
        obtain⟨n, x, hx⟩:= hloc.surj y
        have hcx: r (c • x)= (i s) ^ n • (c • y):= by
          rw[map_smul, hx, smul_comm]
        change toFun (c • y) p= c • toFun y p
        rw[htoFun_eq (c • y) n (c • x) hcx p, htoFun_eq y n x hx p, map_smul, Pi.smul_apply, map_smul] }
  have hφ_r:∀(x: M) (p: {p: Z // keep p}), φ (r x) p= e x p.1:= fun x p=>by
    have h0: r x= (i s) ^ 0 • r x:= by simp
    change toFun (r x) p= _
    rw[htoFun_eq (r x) 0 x h0 p];simp
  have hφ_surj: Function.Surjective φ:= fun v=>by
    let vFull: (p: Z)→ L p:= fun p=>if h: keep p then v ⟨p, h⟩ else 0
    refine⟨r (e.symm vFull), funext fun p=> ?_⟩
    rw[hφ_r, e.apply_symm_apply]
    simp[vFull, p.2]
  have hφ_inj: Function.Injective φ:= by
    rw[injective_iff_map_eq_zero]
    intro y hy
    obtain⟨n, x, hx⟩:= hloc.surj y
    have hzero_keep:∀p: Z, keep p→ e x p= 0:= fun p hp=>by
      have h0: toFun y ⟨p, hp⟩= 0:= congr_fun hy ⟨p, hp⟩
      rw[htoFun_eq y n x hx ⟨p, hp⟩] at h0
      have h1:= congr_arg ((f p) ^ n) h0
      rw[hf_pow_equiv ⟨p, hp⟩ n (e x p), map_zero] at h1
      exact h1
    let K: ℕ:= Finset.univ.sup fun p: Z=>if h: keep p then 0 else (hnil p h).choose
    have he_sK: e (s ^ K • x)= 0:= funext fun p=>by
      change e (s ^ K • x) p= 0
      rw[he_spow]
      by_cases hp: keep p
      · rw[hzero_keep p hp, map_zero]
      · let k:= (hnil p hp).choose
        have hk_le: k≤ K:= by
          have h1:= Finset.le_sup (f:= fun q: Z=>if h: keep q then 0 else (hnil q h).choose) (Finset.mem_univ p)
          simpa[hp, k] using h1
        rw[show K= (K - k) + k by omega, pow_add, mul_apply_eq_comp, (hnil p hp).choose_spec, map_zero]
    have hsK_x: s ^ K • x= 0:= e.injective (he_sK.trans (map_zero e).symm)
    have hsKn_y: (i s) ^ (K + n) • y= 0:= by
      rw[pow_add, mul_smul, ←hx, ←map_pow, ←hloc.map_smul, hsK_x, map_zero]
    obtain⟨u, hu⟩:= hs_unit
    have hu_pow: (u: B) ^ (K + n) • y= 0:= by rw[hu];exact hsKn_y
    calc y= ((u⁻¹: Bˣ) ^ (K + n): B) • ((u: B) ^ (K + n) • y):= by
          rw[smul_smul, ←mul_pow, Units.inv_mul, one_pow, one_smul]
      _= 0:= by rw[hu_pow, smul_zero]
  have hφ_spow:∀(n: ℕ) (y: N) (p: {p: Z // keep p}), φ ((i s) ^ n • y) p= ((f p.1) ^ n) (φ y p):= by
    intro n y p
    obtain⟨m, x, hx⟩:= hloc.surj y
    have h1: r (s ^ n • x)= (i s) ^ m • ((i s) ^ n • y):= by
      rw[hloc.map_smul, map_pow, hx, smul_smul, smul_smul, mul_comm ((i s) ^ m)]
    change toFun ((i s) ^ n • y) p= ((f p.1) ^ n) (toFun y p)
    rw[htoFun_eq ((i s) ^ n • y) m (s ^ n • x) h1 p, htoFun_eq y m x hx p, he_spow]
    apply hf_pow_inj p m
    rw[hf_pow_equiv]
    have hcomm_pow:∀(a b: ℕ) (v: L p.1), ((f p.1) ^ a) (((f p.1) ^ b) v)= ((f p.1) ^ b) (((f p.1) ^ a) v):= fun a b v=>by
      rw[←mul_apply_eq_comp, ←mul_apply_eq_comp, ←pow_add, ←pow_add, add_comm]
    rw[hcomm_pow, hf_pow_equiv]
  exact⟨LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ_r, hφ_spow⟩
end CechHelpers
section LocalLengthProps
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
private lemma simple_closedPt_module_props{S:SmoothProjSurface C K}(P:S.toProjModel.ClosedPt)
  (N:Type*)[AddCommGroup N][Module C N][Module P.1 N][IsScalarTower C P.1 N]
  [IsSimpleModule P.1 N]:
  FiniteDimensional C N∧Module.finrank C N=1 ∧
   ∀(w:P.1),w∈maximalIdeal P.1→ ∀(y:N),w•y=0:=by
 obtain⟨m,hm_max,⟨em⟩⟩:=isSimpleModule_iff_quot_maximal.mp (inferInstance:IsSimpleModule P.1 N)
 have hm_eq:m=maximalIdeal P.1:=IsLocalRing.eq_maximalIdeal hm_max
 subst hm_eq

 let eC:(P.1 ⧸ maximalIdeal P.1) ≃ₗ[C] C:=
  LinearEquiv.ofBijective
   (Submodule.liftQ ((maximalIdeal P.1).restrictScalars C) P.ev.toLinearMap (by
    intro x hx;rw[LinearMap.mem_ker];exact(ClosedPt.ev_eq_zero_iff P x).mpr hx))
   ⟨by
    rw[injective_iff_map_eq_zero];intro q hq
    obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
    exact(Submodule.Quotient.mk_eq_zero _).mpr ((ClosedPt.ev_eq_zero_iff P x).mp hq),
    fun c=>⟨Submodule.Quotient.mk (algebraMap C P.1 c),ClosedPt.ev_algebraMap P c⟩⟩
 let eNC:N ≃ₗ[C] C:=(em.restrictScalars C).trans eC
 have hfin:FiniteDimensional C N:=Module.Finite.of_surjective eNC.symm.toLinearMap eNC.symm.surjective
 have hrk:Module.finrank C N=1:=by rw[LinearEquiv.finrank_eq eNC,Module.finrank_self]
 refine⟨hfin,hrk,fun w hw y=> ?_⟩
 apply em.injective
 rw[map_smul,map_zero]
 obtain⟨x,hx⟩:=Ideal.Quotient.mk_surjective (em y)
 rw[←hx]
 change Ideal.Quotient.mk (maximalIdeal P.1) (w*x)=0
 rw[Ideal.Quotient.eq_zero_iff_mem]
 exact(maximalIdeal P.1).mul_mem_right x hw
private lemma finite_length_closedPt_props{S:SmoothProjSurface C K}(P:S.toProjModel.ClosedPt):
  ∀(n:ℕ) (M:Type*) [AddCommGroup M] [Module C M] [Module P.1 M] [IsScalarTower C P.1 M],
   Module.length P.1 M=(n:ℕ∞) →
   FiniteDimensional C M∧Module.finrank C M=n ∧
    ∀(w:Fin n→ P.1),(∀i,w i∈maximalIdeal P.1)→ ∀x:M,(∏i,w i)•x=0:=by
 intro n
 induction n with
 | zero=>
  intro M _ _ _ _ hlen
  have hsub:Subsingleton M:=Module.length_eq_zero_iff.mp (by simpa using hlen)
  exact⟨Module.Finite.of_surjective (0:(Fin 0→ C) →ₗ[C] M) (fun x=>⟨0,Subsingleton.elim _ _⟩),
   Module.finrank_zero_of_subsingleton,fun _ _ x=>Subsingleton.elim _ _⟩
 | succ n ih=>
  intro M _ _ _ _ hlen
  have hne_top:Module.length P.1 M≠ ⊤ := by rw[hlen];exact ENat.natCast_ne_top _
  have hne0:Module.length P.1 M≠0:=by rw[hlen];exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnt:Nontrivial M:=by
   by_contra h
   exact hne0 (Module.length_eq_zero_iff.mpr (not_nontrivial_iff_subsingleton.mp h))
  have hart:IsArtinian P.1 M:=(isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hne_top)).2
  have hnonempty:{N:Submodule P.1 M | N≠ ⊥}.Nonempty:=⟨⊤,top_ne_bot⟩
  obtain⟨N,hN_ne,hN_min⟩:=IsArtinian.set_has_minimal _ hnonempty
  have hN_simple:IsSimpleModule P.1 N:=by
   have hcov:(⊥ : Submodule P.1 M) ⋖ N:=
    ⟨bot_lt_iff_ne_bot.mpr hN_ne,fun K hK1 hK2=>hN_min K (ne_of_gt hK1) hK2⟩
   have:Nontrivial N:=by
    obtain⟨x,hxN,hx0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN_ne
    exact⟨⟨⟨x,hxN⟩,0,fun h=>hx0 (congr_arg Subtype.val h)⟩⟩
   rw[isSimpleModule_iff]
   refine IsSimpleOrder.mk fun K=> ?_
   let K':Submodule P.1 M:=K.map N.subtype
   have hK'_le:K'≤N:=by rintro _ ⟨y,_,rfl⟩;exact y.2
   by_cases hK'bot:K'= ⊥
   · left;rw[eq_bot_iff];intro y hy
     have:(y:M)∈K':=⟨y,hy,rfl⟩
     rw[hK'bot,Submodule.mem_bot] at this
     exact Subtype.ext this
   · right
     have hK'_eq:K'=N:=by
      by_contra hneK;exact hN_min K' hK'bot (lt_of_le_of_ne hK'_le hneK)
     rw[eq_top_iff];intro y _
     have:(y:M)∈K':=hK'_eq.symm ▸ y.2
     obtain⟨z,hzK,hzy⟩:=this
     have:y=z:=Subtype.ext hzy.symm
     rwa[this]
  have⟨hfinN,hrkN,hannN⟩:=simple_closedPt_module_props P N
  have hlenN:Module.length P.1 N=1:=Module.length_eq_one_iff.mpr hN_simple
  have hadd:=Module.length_eq_add_of_exact N.subtype N.mkQ
   (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
   (LinearMap.exact_subtype_mkQ N)
  rw[hlen,hlenN] at hadd
  have hlenQ:Module.length P.1 (M ⧸ N)=(n:ℕ∞):=by
   have hne_topQ:Module.length P.1 (M ⧸ N)≠ ⊤ := fun htop=>by
    rw[htop,add_top] at hadd;exact ENat.natCast_ne_top _ hadd
   obtain⟨q,hq⟩:=ENat.ne_top_iff_exists.mp hne_topQ
   rw[←hq] at hadd ⊢
   have hnat:n+1=1+q:=by exact_mod_cast hadd
   exact_mod_cast (show q=n by omega)
  have⟨hfinQ,hrkQ,hannQ⟩:=ih (M ⧸ N) hlenQ
  have hfinM:FiniteDimensional C M:=by
   have h1:Module.Finite C (N.restrictScalars C):=hfinN
   have h2:Module.Finite C (M ⧸ N.restrictScalars C):=hfinQ
   exact Module.Finite.of_submodule_quotient (N.restrictScalars C)
  have hrkM:Module.finrank C M=n+1:=by
   have hq:=Submodule.finrank_quotient_add_finrank (N.restrictScalars C)
   have h1:Module.finrank C (N.restrictScalars C)=1:=hrkN
   have h2:Module.finrank C (M ⧸ N.restrictScalars C)=n:=hrkQ
   omega
  refine⟨hfinM,hrkM,fun w hw x=> ?_⟩
  rw[Fin.prod_univ_succ,mul_smul]
  have htail_mem:(∏i:Fin n,w i.succ)•x∈N:=by
   have hq0:=hannQ (fun i=>w i.succ) (fun i=>hw i.succ) (Submodule.Quotient.mk x)
   exact(Submodule.Quotient.mk_eq_zero N).mp hq0
  have h0:=hannN (w 0) (hw 0) ⟨(∏i:Fin n,w i.succ)•x,htail_mem⟩
  exact congr_arg Subtype.val h0
private abbrev LocalQuot(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (D₁ D₂:S.toProjModel.PrimeDiv):=
 P.1 ⧸ Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)
private lemma localQuot_props(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  FiniteDimensional C (LocalQuot S P D₁ D₂) ∧
   Module.finrank C (LocalQuot S P D₁ D₂)=localInter S P D₁ D₂ ∧
   ∀(w:P.1),w∈maximalIdeal P.1 →
    w^(localInter S P D₁ D₂)∈Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1):=by
 have:IsSmoothLocal2D P.1:=S.smooth_at P
 have hne_top:Module.length P.1 (LocalQuot S P D₁ D₂)≠ ⊤ :=
  LocalSurface2D7000.length_quotient_span_pair_ne_top (localEq_ne_zero S P D₁)
   (localEq_coprime_of_ne S P hne)
 have hlen:Module.length P.1 (LocalQuot S P D₁ D₂)=(localInter S P D₁ D₂:ℕ∞):=by
  unfold localInter LocalSurface2D7000.localInterLength
  exact(ENat.natCast_toNat hne_top).symm
 obtain⟨hfin,hrk,hann⟩:=finite_length_closedPt_props P (localInter S P D₁ D₂) (LocalQuot S P D₁ D₂) hlen
 refine⟨hfin,hrk,fun w hw=> ?_⟩
 have h0:=hann (fun _=>w) (fun _=>hw) (Submodule.Quotient.mk 1)
 rw[Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h0
 change Ideal.Quotient.mk _ (w^localInter S P D₁ D₂*1)=0 at h0
 rw[mul_one,Ideal.Quotient.eq_zero_iff_mem] at h0
 exact h0
lemma locSubalgebra_B_eq_closedPt{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1):
  let m_P:Ideal (π.B a):=(maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
  m_P.IsMaximal∧P.1=locSubalgebra (π.B a) m_P:=by
 intro m_P
 let φ:π.B a →+* C:=P.ev.toRingHom.comp (Subalgebra.inclusion hBa).toRingHom
 have hφ_surj:Function.Surjective φ:=fun c=>
  ⟨algebraMap C (π.B a) c,by
   change P.ev ⟨(algebraMap C (π.B a) c).1,hBa (algebraMap C (π.B a) c).2⟩=c
   exact ClosedPt.ev_algebraMap P c⟩
 have hker:RingHom.ker φ=m_P:=by
  ext x;exact ClosedPt.ev_eq_zero_iff P ⟨x.1,hBa x.2⟩
 have hm_max:m_P.IsMaximal:=by
  rw[←hker];exact RingHom.ker_isMaximal_of_surjective φ hφ_surj
 obtain⟨P₀,hP₀⟩:=π.closedPt_of_maximal_B a m_P hm_max
 have hP₀_le:P₀.1≤P.1:=by
  rw[hP₀]
  rintro x ⟨r,s,hs,rfl⟩
  have hs_u:IsUnit (⟨s.1,hBa s.2⟩:P.1):=by
   by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu⟩:=hs_u
  have hsinv:s.1⁻¹∈P.1:=by
   have h1:s.1*(u⁻¹:(P.1)ˣ).1.1=1:=by
    have:=congr_arg Subtype.val u.mul_inv
    change u.1.1*(u⁻¹:(P.1)ˣ).1.1=1 at this
    have hu':u.1.1=s.1:=congr_arg Subtype.val hu
    rwa[←hu']
   rw[inv_eq_of_mul_eq_one_right h1];exact(u⁻¹:(P.1)ˣ).1.2
  rw[div_eq_mul_inv];exact P.1.mul_mem (hBa r.2) hsinv
 have hdom:IsDominatedBy P₀.1 P.1:=ClosedPt.isDominatedBy_of_closedPt P₀ P hP₀_le
 obtain⟨j₁,m₁,hm₁,hO₁⟩:=P₀.2
 obtain⟨j₂,m₂,hm₂,hO₂⟩:=P.2
 have:m₁.IsPrime:=hm₁.isPrime
 have:m₂.IsPrime:=hm₂.isPrime
 have hdom₁:letI:=locSubalgebra_isLocalRing (S.affineChart j₁) m₁
   IsDominatedBy (locSubalgebra (S.affineChart j₁) m₁) P.1:=by
  let:IsLocalRing (locSubalgebra (S.affineChart j₁) m₁):=locSubalgebra_isLocalRing _ m₁
  refine⟨hO₁ ▸ hP₀_le,fun x hx=> ?_⟩
  have hx':(⟨x.1,hO₁.symm ▸ x.2⟩:P₀.1)∈maximalIdeal P₀.1:=by
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
   intro hu;apply hx
   obtain⟨u,hu'⟩:=hu
   exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(P₀.1)ˣ).1.1,hO₁ ▸ (u⁻¹:(P₀.1)ˣ).1.2⟩,
    Subtype.ext (by
     have h1:=congr_arg Subtype.val u.mul_inv
     change u.1.1*(u⁻¹:(P₀.1)ˣ).1.1=1 at h1
     have h2:u.1.1=x.1:=congr_arg Subtype.val hu'
     change x.1*(u⁻¹:(P₀.1)ˣ).1.1=1
     rw[←h2];exact h1)⟩
  exact hdom.2 ⟨x.1,hO₁.symm ▸ x.2⟩ hx'
 have hdom₂:letI:=locSubalgebra_isLocalRing (S.affineChart j₂) m₂
   IsDominatedBy (locSubalgebra (S.affineChart j₂) m₂) P.1:=by
  let:IsLocalRing (locSubalgebra (S.affineChart j₂) m₂):=locSubalgebra_isLocalRing _ m₂
  refine⟨hO₂ ▸ le_rfl,fun x hx=> ?_⟩
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hx ⊢
  intro hu;apply hx
  obtain⟨u,hu'⟩:=hu
  exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(P.1)ˣ).1.1,hO₂ ▸ (u⁻¹:(P.1)ˣ).1.2⟩,
   Subtype.ext (by
    have h1:=congr_arg Subtype.val u.mul_inv
    change u.1.1*(u⁻¹:(P.1)ˣ).1.1=1 at h1
    have h2:u.1.1=x.1:=congr_arg Subtype.val hu'
    change x.1*(u⁻¹:(P.1)ˣ).1.1=1
    rw[←h2];exact h1)⟩
 have heq:=ProjModel.center_unique_of_dominated S.toProjModel P.1 j₁ j₂ m₁ m₂ hdom₁ hdom₂
 have hP_eq:P.1=P₀.1:=by rw[hO₂,hO₁,heq]
 exact⟨hm_max,hP_eq.trans hP₀⟩
omit [IsAlgClosed C] in
lemma ratio_y_isUnit_iff_B_le{S:SmoothProjSurface C K}(π:P2Projection S)(a b:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1):
  IsUnit (⟨π.y b/π.y a,hBa (π.P_le_B a (π.ratio_y_mem_P a b))⟩:P.1)↔π.B b≤P.1:=by
 constructor
 · intro hu
   obtain⟨u,hu'⟩:=hu
   have hinv_mem:π.y a/π.y b∈P.1:=by
    have h1:(π.y b/π.y a)*(u⁻¹:(P.1)ˣ).1.1=1:=by
     have:=congr_arg Subtype.val u.mul_inv
     change u.1.1*(u⁻¹:(P.1)ˣ).1.1=1 at this
     have h2:u.1.1=π.y b/π.y a:=congr_arg Subtype.val hu'
     rwa[←h2]
    have heq:π.y a/π.y b=(u⁻¹:(P.1)ˣ).1.1:=by
     apply mul_left_cancel₀ (div_ne_zero (π.y_ne0 b) (π.y_ne0 a))
     rw[h1];field_simp [π.y_ne0 a,π.y_ne0 b]
    exact heq ▸ (u⁻¹:(P.1)ˣ).1.2
   have hPb_le:π.P b≤P.1:=by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c,rfl⟩
    have heq:π.y c/π.y b=(π.y a/π.y b)*(π.y c/π.y a):=by
     field_simp [π.y_ne0 a,π.y_ne0 b]
    change π.y c/π.y b∈P.1
    rw[heq];exact P.1.mul_mem hinv_mem (hBa (π.P_le_B a (π.ratio_y_mem_P a c)))

   have:IsSmoothLocal2D P.1:=S.smooth_at P
   have:UniqueFactorizationMonoid P.1:=LocalSurface2D7000.IsSmoothLocal2D.ufd_of_smoothLocal2D
   have:IsIntegrallyClosed P.1:=UniqueFactorizationMonoid.instIsIntegrallyClosed
   have:IsFractionRing P.1 K:=by
    obtain⟨j,m,hm,hO⟩:=P.2
    have:m.IsPrime:=hm.isPrime
    have hAf:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
    have hleA:S.affineChart j≤P.1:=hO.symm ▸ fun x hx=>le_locSubalgebra _ m hx
    refine⟨fun x=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero x.2 (Subtype.ext h0)),
     fun z=> ?_,fun {x y} hxy=>⟨1,by
      change (1:P.1)*x=(1:P.1)*y;rw[one_mul,one_mul];exact Subtype.ext hxy⟩⟩
    obtain⟨r,s,hs,rfl⟩:=IsFractionRing.div_surjective (A:=S.affineChart j) z
    refine⟨(⟨r.1,hleA r.2⟩,⟨⟨s.1,hleA s.2⟩,mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0=>
     nonZeroDivisors.ne_zero hs (Subtype.ext (congr_arg (fun w:P.1=>w.1) h0)))⟩), ?_⟩
    change (r.1/s.1)*s.1=r.1
    have hs0:s.1≠0:=fun h0=>nonZeroDivisors.ne_zero hs (Subtype.ext h0)
    exact div_mul_cancel₀ _ hs0
   intro x hxB
   let _:Algebra (π.P b) (π.B b):=π.instAlgebraPB b
   have hfin:Module.Finite (π.P b) (π.B b):=π.B_finite_over_P b
   have hint_P:IsIntegral (π.P b) (⟨x,hxB⟩:π.B b):=(Algebra.IsIntegral.of_finite (π.P b) (π.B b)).1 _
   obtain⟨p,hp_mon,hp_ev⟩:=hint_P
   let incP:π.P b →+* P.1:=(Subalgebra.inclusion hPb_le).toRingHom
   have hint_O:IsIntegral P.1 x:=by
    refine⟨p.map incP,hp_mon.map incP, ?_⟩
    rw[Polynomial.eval₂_map]
    have hcomp:(algebraMap P.1 K).comp incP=algebraMap (π.P b) K:=rfl
    rw[hcomp]
    have hval:=congr_arg Subtype.val hp_ev
    have hmap:∀q:Polynomial (π.P b),
      (Polynomial.eval₂ (algebraMap (π.P b) (π.B b)) ⟨x,hxB⟩ q).1 =
       Polynomial.eval₂ (algebraMap (π.P b) K) x q:=fun q=>by
     induction q using Polynomial.induction_on' with
     | add p₁ p₂ h₁ h₂=>simp[Polynomial.eval₂_add,h₁,h₂]
     | monomial n c=>simp only[Polynomial.eval₂_monomial];rfl
    rw[hmap p] at hval;exact hval
   obtain⟨y,hy⟩:=IsIntegrallyClosed.isIntegral_iff.mp hint_O
   exact hy ▸ y.2
 · intro hBb
   refine isUnit_iff_exists_inv.mpr ⟨⟨π.y a/π.y b,hBb (π.P_le_B b (π.ratio_y_mem_P b a))⟩,Subtype.ext ?_⟩
   change (π.y b/π.y a)*(π.y a/π.y b)=1
   field_simp [π.y_ne0 a,π.y_ne0 b]
lemma mem_closedPt_of_ordVal_nonneg(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {z:K}(hord:z=0∨ ∀D:S.toProjModel.PrimeDiv,P.onDiv D→0≤S.ordVal D z):
  z∈P.1:=by
 rcases hord with rfl | hord
 · exact P.1.zero_mem
 · obtain⟨j,m,hm,hO⟩:=P.2
   have:m.IsPrime:=hm.isPrime
   have hAf:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
   have hleA:S.affineChart j≤P.1:=hO.symm ▸ fun x hx=>le_locSubalgebra _ m hx
   obtain⟨r,s,hs,rfl⟩:=IsFractionRing.div_surjective (A:=S.affineChart j) z
   by_cases hr0:r.1=0
   · change r.1/s.1∈P.1;rw[hr0,zero_div];exact P.1.zero_mem
   · have hs0:s.1≠0:=fun h0=>nonZeroDivisors.ne_zero hs (Subtype.ext h0)
     have hsn:(⟨s.1,hleA s.2⟩:P.1)≠0:=fun h0=>hs0 (congr_arg Subtype.val h0)
     refine SurfaceBlowup7000.div_mem_closedPt_of_ordVal_le S P (x:=⟨r.1,hleA r.2⟩) (y:=⟨s.1,hleA s.2⟩) hsn ?_
     intro D hPD
     have h1:=hord D hPD
     change 0≤S.ordVal D (r.1/s.1) at h1
     rw[div_eq_mul_inv,ordVal_mul S D hr0 (inv_ne_zero hs0),ordVal_inv S D s.1] at h1
     change S.ordVal D s.1≤S.ordVal D r.1;omega
end LocalLengthProps
section SkyscraperSheaf
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def incDivHom {S : SmoothProjSurface C K} (π : P2Projection S) (E : S.Div) (C₀ : S.toProjModel.PrimeDiv) :
    P2Coh.Hom (OSheaf π (E - Finsupp.single C₀ (1 : ℤ))) (OSheaf π E) := by
  have hle : ∀ {U : S.toProjModel.PrimeDiv → Prop} {x : K},
      (x = 0 ∨ ∀ D, U D → -(E - Finsupp.single C₀ (1 : ℤ)) D ≤ S.ordVal D x) →
      (x = 0 ∨ ∀ D, U D → -E D ≤ S.ordVal D x) := fun hx =>
    hx.imp id fun h D hUD => by
      have h1 := h D hUD
      rw [Finsupp.sub_apply, Finsupp.single_apply] at h1
      split_ifs at h1 <;> omega
  refine
    { f0 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f1 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f2 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f01 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f02 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f12 := { toFun := fun x => ⟨x.1, hle x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      f012 := { toFun := fun x => ⟨x.1, x.2.imp id fun h D h0 h1 h2 => by
                  have h' := h D h0 h1 h2
                  rw [Finsupp.sub_apply, Finsupp.single_apply] at h'
                  split_ifs at h' <;> omega⟩
                map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      comm0_01 := fun _ => rfl, comm1_01 := fun _ => rfl, comm0_02 := fun _ => rfl
      comm2_02 := fun _ => rfl, comm1_12 := fun _ => rfl, comm2_12 := fun _ => rfl
      comm01_012 := fun _ => rfl, comm02_012 := fun _ => rfl, comm12_012 := fun _ => rfl }
def QSheaf{S:SmoothProjSurface C K}(π:P2Projection S)(C₀:S.toProjModel.PrimeDiv)(E:S.Div):
  P2Coh C:=
 cokerCoh (incDivHom π E C₀)
lemma chi_QSheaf_eq{S:SmoothProjSurface C K}(π:P2Projection S)(C₀:S.toProjModel.PrimeDiv)(E:S.Div):
  P2Coh.chi (QSheaf π C₀ E)=P2Coh.chi (OSheaf π E)-P2Coh.chi (OSheaf π (E-Finsupp.single C₀ 1)):=by
 have h:=chi_cokerCoh_of_inj (incDivHom π E C₀)
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M0=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M1=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M2=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M01=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M02=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M12=>w.1) h))
  (fun _ _ h=>Subtype.ext (congr_arg (fun w:(OSheaf π E).M012=>w.1) h))
 unfold QSheaf;omega
private def liftQuotMap{R:Type*} [CommRing R]{M₁ M₂ M₃ M₄:Type*}
  [AddCommGroup M₁][AddCommGroup M₂][AddCommGroup M₃][AddCommGroup M₄]
  [Module R M₁][Module R M₂][Module R M₃][Module R M₄]
  (a:M₁ →ₗ[R] M₂)(b:M₃ →ₗ[R] M₄)(c:M₂ →ₗ[R] M₄)
  (hmap:∀x:M₁, ∃y:M₃,c (a x)=b y):
  (M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b):=
 Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
  rintro _ ⟨x,rfl⟩
  rw[LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain⟨y,hy⟩:=hmap x;exact⟨y,hy.symm⟩)
def incQHom{S:SmoothProjSurface C K}(π:P2Projection S)(C₀ D:S.toProjModel.PrimeDiv)(E:S.Div):
  P2Coh.Hom (QSheaf π C₀ (E-Finsupp.single D (1:ℤ))) (QSheaf π C₀ E):=by
 let j:=incDivHom π E D
 have hmap_ord:∀{U:S.toProjModel.PrimeDiv→ Prop} {x:K},
   (x=0∨ ∀D',U D'→ -(E-Finsupp.single D (1:ℤ)-Finsupp.single C₀ (1:ℤ)) D'≤S.ordVal D' x) →
   (x=0∨ ∀D',U D'→ -(E-Finsupp.single C₀ (1:ℤ)) D'≤S.ordVal D' x):=fun hx=>
  hx.imp id fun h D' hUD'=>by
   have h1:=h D' hUD'
   rw[Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.single_apply,Finsupp.single_apply] at h1
   rw[Finsupp.sub_apply,Finsupp.single_apply]
   split_ifs at h1 ⊢<;>omega
 refine
  { f0:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f0 (incDivHom π E C₀).f0 j.f0
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M0),rfl⟩)
    f1:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f1 (incDivHom π E C₀).f1 j.f1
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M1),rfl⟩)
    f2:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f2 (incDivHom π E C₀).f2 j.f2
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M2),rfl⟩)
    f01:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f01 (incDivHom π E C₀).f01 j.f01
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M01),rfl⟩)
    f02:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f02 (incDivHom π E C₀).f02 j.f02
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M02),rfl⟩)
    f12:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f12 (incDivHom π E C₀).f12 j.f12
     (fun x=>⟨(⟨x.1,hmap_ord x.2⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M12),rfl⟩)
    f012:=liftQuotMap (incDivHom π (E-Finsupp.single D 1) C₀).f012 (incDivHom π E C₀).f012 j.f012
     (fun x=>⟨(⟨x.1,x.2.imp id fun h D' h0 h1 h2=>by
      have h1':=h D' h0 h1 h2
      rw[Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.single_apply,Finsupp.single_apply] at h1'
      rw[Finsupp.sub_apply,Finsupp.single_apply]
      split_ifs at h1' ⊢<;>omega⟩:(OSheaf π (E-Finsupp.single C₀ 1)).M012),rfl⟩)
    comm0_01:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm1_01:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm0_02:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm2_02:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm1_12:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm2_12:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm01_012:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm02_012:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl
    comm12_012:=fun q=>by obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q;rfl }
def TSheaf{S:SmoothProjSurface C K}(π:P2Projection S)(C₀ D:S.toProjModel.PrimeDiv)(E:S.Div):
  P2Coh C:=
 cokerCoh (incQHom π C₀ D E)
lemma chi_TSheaf_eq{S:SmoothProjSurface C K}(π:P2Projection S){C₀ D:S.toProjModel.PrimeDiv}
  (hne:D≠C₀)(E:S.Div):
  P2Coh.chi (TSheaf π C₀ D E) =
   P2Coh.chi (QSheaf π C₀ E)-P2Coh.chi (QSheaf π C₀ (E-Finsupp.single D 1)):=by
 have hcomb:∀{U:S.toProjModel.PrimeDiv→ Prop} {x:K},
   (x=0∨ ∀D',U D'→ -(E-Finsupp.single D (1:ℤ)) D'≤S.ordVal D' x) →
   (x=0∨ ∀D',U D'→ -(E-Finsupp.single C₀ (1:ℤ)) D'≤S.ordVal D' x) →
   (x=0∨ ∀D',U D'→ -(E-Finsupp.single D (1:ℤ)-Finsupp.single C₀ (1:ℤ)) D'≤S.ordVal D' x):=
  fun {_ x} h1 h2=>by
   by_cases hx0:x=0
   · exact Or.inl hx0
   · right;intro D' hUD'
     have a1:=h1.resolve_left hx0 D' hUD'
     have a2:=h2.resolve_left hx0 D' hUD'
     rw[Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.single_apply,Finsupp.single_apply]
     rw[Finsupp.sub_apply,Finsupp.single_apply] at a1 a2
     by_cases hD':D=D'
     · subst hD';simp[hne.symm] at a1 a2 ⊢;omega
     · by_cases hC':C₀=D'
       · subst hC';simp[hne] at a1 a2 ⊢;omega
       · simp[hD',hC'] at a1 ⊢;omega
 have h:=chi_cokerCoh_of_inj (incQHom π C₀ D E)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f0 x) =
    (0:(OSheaf π E).M0 ⧸ LinearMap.range (incDivHom π E C₀).f0) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M0 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f0)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f1 x) =
    (0:(OSheaf π E).M1 ⧸ LinearMap.range (incDivHom π E C₀).f1) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M1 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f1)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f2 x) =
    (0:(OSheaf π E).M2 ⧸ LinearMap.range (incDivHom π E C₀).f2) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M2 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f2)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f01 x) =
    (0:(OSheaf π E).M01 ⧸ LinearMap.range (incDivHom π E C₀).f01) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M01 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f01)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f02 x) =
    (0:(OSheaf π E).M02 ⧸ LinearMap.range (incDivHom π E C₀).f02) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M02 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f02)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f12 x) =
    (0:(OSheaf π E).M12 ⧸ LinearMap.range (incDivHom π E C₀).f12) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M12 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f12)
   rw[Submodule.Quotient.mk_eq_zero]
   exact⟨⟨x.1,hcomb x.2 (hxy ▸ y.2)⟩,rfl⟩)
  (by
   rw[injective_iff_map_eq_zero];intro q hq
   obtain⟨x,rfl⟩:=Submodule.Quotient.mk_surjective _ q
   change Submodule.Quotient.mk ((incDivHom π E D).f012 x) =
    (0:(OSheaf π E).M012 ⧸ LinearMap.range (incDivHom π E C₀).f012) at hq
   rw[Submodule.Quotient.mk_eq_zero] at hq
   obtain⟨y,hy⟩:=hq
   have hxy:y.1=x.1:=congr_arg Subtype.val hy
   change Submodule.Quotient.mk x =
    (0:(OSheaf π (E-Finsupp.single D 1)).M012 ⧸ LinearMap.range (incDivHom π (E-Finsupp.single D 1) C₀).f012)
   rw[Submodule.Quotient.mk_eq_zero]
   refine⟨⟨x.1, ?_⟩,rfl⟩
   by_cases hx0:x.1.val=0
   · exact Or.inl hx0
   · right;intro D' h0 h1 h2
     have a1:=x.2.resolve_left hx0 D' h0 h1 h2
     have a2:=(hxy ▸ y.2).resolve_left hx0 D' h0 h1 h2
     rw[Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.single_apply,Finsupp.single_apply]
     rw[Finsupp.sub_apply,Finsupp.single_apply] at a1 a2
     by_cases hD':D=D'
     · subst hD';simp[hne.symm] at a1 a2 ⊢;omega
     · by_cases hC':C₀=D'
       · subst hC';simp[hne] at a1 a2 ⊢;omega
       · simp[hD',hC'] at a1 ⊢;omega)
 unfold TSheaf;omega
def localDivEq(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)(E:S.Div):K:=
 ∏D'∈E.support,(localEq S P D').1^(-E D')
lemma localDivEq_ne_zero(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)(E:S.Div):
  localDivEq S P E≠0:=
 Finset.prod_ne_zero_iff.mpr fun D' _=>zpow_ne_zero _ (localEq_val_ne_zero S P D')
lemma ordVal_localDivEq(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (E:S.Div)(D':S.toProjModel.PrimeDiv)(hPD':P.onDiv D'):
  S.ordVal D' (localDivEq S P E)= -E D':=by
 have hprod:∀T:Finset S.toProjModel.PrimeDiv,
   S.ordVal D' (∏D''∈T,(localEq S P D'').1^(-E D'')) =
    ∑D''∈T,(-E D'')*S.ordVal D' (localEq S P D'').1:=fun T=>by
  induction T using Finset.induction_on with
  | empty=>simp[ordVal_one]
  | insert D'' T hD'' ih=>
   rw[Finset.prod_insert hD'',Finset.sum_insert hD'']
   have h1:(localEq S P D'').1^(-E D'')≠0:=zpow_ne_zero _ (localEq_val_ne_zero S P D'')
   have h2:(∏D₃∈T,(localEq S P D₃).1^(-E D₃))≠0:=
    Finset.prod_ne_zero_iff.mpr fun D₃ _=>zpow_ne_zero _ (localEq_val_ne_zero S P D₃)
   rw[ordVal_mul S D' h1 h2,ordVal_zpow S D' (localEq_val_ne_zero S P D''),ih]
 unfold localDivEq
 rw[hprod]
 by_cases hmem:D'∈E.support
 · rw[Finset.sum_eq_single D'
    (fun D'' _ hne=>by rw[ordVal_localEq_ne S P hPD' hne,mul_zero])
    (fun h=>absurd hmem h),ordVal_localEq_self S P D' hPD',mul_one]
 · rw[Finsupp.notMem_support_iff.mp hmem,neg_zero]
   refine Finset.sum_eq_zero fun D'' hD''=> ?_
   have hne:D''≠D':=fun h=>hmem (h ▸ hD'')
   rw[ordVal_localEq_ne S P hPD' hne,mul_zero]
lemma div_localDivEq_mem{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1)(E:S.Div){y:K}
  (hy:y=0∨ ∀D',π.B a≤D'.1→ -E D'≤S.ordVal D' y):
  y/localDivEq S P E∈P.1:=by
 refine mem_closedPt_of_ordVal_nonneg S P ?_
 rcases hy with rfl | hy
 · left;rw[zero_div]
 · by_cases hy0:y=0
   · left;rw[hy0,zero_div]
   · right;intro D' hPD'
     have hBaD':π.B a≤D'.1:=le_trans hBa hPD'
     rw[div_eq_mul_inv,ordVal_mul S D' hy0 (inv_ne_zero (localDivEq_ne_zero S P E)),
      ordVal_inv S D' (localDivEq S P E),ordVal_localDivEq S P E D' hPD']
     have h1:=hy D' hBaD'
     omega
private lemma div_localDivEq_mem_span{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1)(E:S.Div)(D:S.toProjModel.PrimeDiv)
  (hPD:P.onDiv D){y:K}
  (hy:y=0∨ ∀D',π.B a≤D'.1→ -(E-Finsupp.single D (1:ℤ)) D'≤S.ordVal D' y)
  (hmem:y/localDivEq S P E∈P.1):
  (⟨y/localDivEq S P E,hmem⟩:P.1)∈Ideal.span ({localEq S P D}:Set P.1):=by
 rw[Ideal.mem_span_singleton]
 have hquot_mem:(y/localDivEq S P E)/(localEq S P D).1∈P.1:=by
  refine mem_closedPt_of_ordVal_nonneg S P ?_
  rcases hy with rfl | hy
  · left;simp
  · by_cases hy0:y=0
    · left;simp[hy0]
    · right;intro D' hPD'
      have hBaD':π.B a≤D'.1:=le_trans hBa hPD'
      have h1:=hy D' hBaD'
      rw[Finsupp.sub_apply,Finsupp.single_apply] at h1
      have hdiv0:y/localDivEq S P E≠0:=div_ne_zero hy0 (localDivEq_ne_zero S P E)
      rw[div_eq_mul_inv (y/_),ordVal_mul S D' hdiv0 (inv_ne_zero (localEq_val_ne_zero S P D)),
       ordVal_inv S D' (localEq S P D).1,div_eq_mul_inv y,
       ordVal_mul S D' hy0 (inv_ne_zero (localDivEq_ne_zero S P E)),
       ordVal_inv S D' (localDivEq S P E),ordVal_localDivEq S P E D' hPD']
      by_cases hEq:D=D'
      · subst hEq;simp only[↓reduceIte] at h1;rw[ordVal_localEq_self S P D hPD];omega
      · simp only[hEq, ↓reduceIte] at h1;rw[ordVal_localEq_ne S P hPD' hEq];omega
 refine⟨⟨(y/localDivEq S P E)/(localEq S P D).1,hquot_mem⟩,Subtype.ext ?_⟩
 change y/localDivEq S P E=(localEq S P D).1*((y/localDivEq S P E)/(localEq S P D).1)
 exact(mul_div_cancel₀ _ (localEq_val_ne_zero S P D)).symm
def chartSectPred{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (E:S.Div)(x:K):Prop:=
 x=0∨ ∀D',π.B a≤D'.1→ -E D'≤S.ordVal D' x
private abbrev chartZa{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀):Finset S.toProjModel.ClosedPt:=
 (SurfaceInter7000.finite_common_closedPt S hne).toFinset.filter fun P=>π.B a≤P.1
private def chartEvalAt{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div){x:K}
  (hx:chartSectPred π a E x)(P:chartZa π a hne):LocalQuot S P.1 D C₀:=
 Ideal.Quotient.mk (Ideal.span ({localEq S P.1 D,localEq S P.1 C₀}:Set P.1.1))
  ⟨x/localDivEq S P.1 E,div_localDivEq_mem π a P.1 (Finset.mem_filter.mp P.2).2 E hx⟩
omit [IsAlgClosed C] in
lemma chartSectPred_mul_B{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (E':S.Div)(b:π.B a){y:K}(hy:chartSectPred π a E' y):
  chartSectPred π a E' (b.1*y):=by
 by_cases hby0:b.1*y=0
 · exact Or.inl hby0
 · right;intro D' hB
   have hb0:b.1≠0:=left_ne_zero_of_mul hby0
   have hy0:y≠0:=right_ne_zero_of_mul hby0
   rw[ordVal_mul S D' hb0 hy0]
   have h1:0≤S.ordVal D' b.1:=(ordVal_nonneg_iff S D' hb0).mpr (hB b.2)
   have h2:=hy.resolve_left hy0 D' hB;omega
omit [IsAlgClosed C] in
lemma chartSectPred_add{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (E':S.Div){x y:K}(hx:chartSectPred π a E' x)(hy:chartSectPred π a E' y):
  chartSectPred π a E' (x+y):=by
 by_cases h0:x+y=0
 · exact Or.inl h0
 · right;intro D' hB
   by_cases hx0:x=0
   · rw[hx0,zero_add];exact hy.resolve_left (by simpa[hx0] using h0) D' hB
   · by_cases hy0:y=0
     · rw[hy0,add_zero];exact hx.resolve_left hx0 D' hB
     · exact le_trans (le_min (hx.resolve_left hx0 D' hB) (hy.resolve_left hy0 D' hB))
        (ordVal_add_ge_min S D' hx0 hy0 h0)
lemma exists_sep_pt_on_chart{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1)(D':S.toProjModel.PrimeDiv)
  (hBa':π.B a≤D'.1)(hnot:¬ P.onDiv D'):
  ∃t:π.B a,(⟨t.1,hBa t.2⟩:P.1)∉maximalIdeal P.1∧1≤S.ordVal D' t.1:=by
 let m_P:Ideal (π.B a):=(maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
 let q_D':Ideal (π.B a):=(maximalIdeal D'.1).comap (Subalgebra.inclusion hBa').toRingHom
 obtain⟨_,hP_loc⟩:=locSubalgebra_B_eq_closedPt π a P hBa
 obtain⟨_,_,hD'_loc⟩:=locSubalgebra_B_eq_primeDiv π a D' hBa'
 have hnot_le:¬ q_D'≤ m_P:=fun hle=>hnot (by
  change P.1≤D'.1
  rw[hP_loc,hD'_loc]
  rintro z ⟨r,s,hs,rfl⟩
  exact⟨r,s,fun hq=>hs (hle hq),rfl⟩)
 have⟨t,ht_in,ht_not⟩:∃t:π.B a,t∈q_D'∧t∉m_P:=by
  by_contra hall;push Not at hall;exact hnot_le hall
 have ht0:t.1≠0:=fun h0=>ht_not (by rw[show t=0 from Subtype.ext h0];exact m_P.zero_mem)
 have hord_pos:1≤S.ordVal D' t.1:=by
  have hnn:=(ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2)
  have hne0:S.ordVal D' t.1≠0:=fun h0=>by
   obtain⟨_,hu⟩:=(ordVal_eq_zero_iff_unit S D' ht0).mp h0
   exact(IsLocalRing.mem_maximalIdeal _).mp ht_in hu
  omega
 exact⟨t,ht_not,hord_pos⟩
lemma exists_clear_outside_pt{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  (P:S.toProjModel.ClosedPt)(hBa:π.B a≤P.1)(E':S.Div)(y:K)
  (hy:y=0∨ ∀D',P.onDiv D'→ -E' D'≤S.ordVal D' y):
  ∃u:π.B a,(⟨u.1,hBa u.2⟩:P.1)∉maximalIdeal P.1 ∧
   chartSectPred π a E' (u.1*y):=by
 by_cases hy0:y=0
 · refine⟨1, ?_,Or.inl (by rw[hy0,mul_zero])⟩
   change (1:P.1)∉maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,not_not];exact isUnit_one
 · let S_bad:Finset S.toProjModel.PrimeDiv:=
    ((S.principalDiv y).support ∪ E'.support).filter fun D'=>π.B a≤D'.1∧ ¬ P.onDiv D'
   let t_of:S.toProjModel.PrimeDiv→π.B a:=fun D'=>
    if h:π.B a≤D'.1∧ ¬ P.onDiv D' then (exists_sep_pt_on_chart π a P hBa D' h.1 h.2).choose else 1
   let m_P:Ideal (π.B a):=(maximalIdeal P.1).comap (Subalgebra.inclusion hBa).toRingHom
   have hm_prime:m_P.IsPrime:=(locSubalgebra_B_eq_closedPt π a P hBa).1.isPrime
   have ht_not_m:∀D',t_of D'∉m_P:=fun D'=>by
    dsimp only[t_of];split_ifs with h
    · exact(exists_sep_pt_on_chart π a P hBa D' h.1 h.2).choose_spec.1
    · exact hm_prime.one_notMem
   have ht_ne0:∀D',(t_of D').1≠0:=fun D' h0=>
    ht_not_m D' (by rw[show t_of D'=0 from Subtype.ext h0];exact m_P.zero_mem)
   let u:π.B a:= ∏D'∈S_bad,(t_of D')^(-E' D'-S.ordVal D' y).toNat
   have hu_not_m:u∉m_P:=by
    have hpr:∀T:Finset S.toProjModel.PrimeDiv,
      (∏D'∈T,(t_of D')^(-E' D'-S.ordVal D' y).toNat)∉m_P:=fun T=>by
     induction T using Finset.induction_on with
     | empty=>simp only[Finset.prod_empty];exact hm_prime.one_notMem
     | insert D' T hD' ih=>
      rw[Finset.prod_insert hD']
      exact fun hm=>(hm_prime.mem_or_mem hm).elim
       (fun hp=>ht_not_m D' (hm_prime.mem_of_pow_mem _ hp)) ih
    exact hpr S_bad
   have hu_val:u.1= ∏D'∈S_bad,(t_of D').1^(-E' D'-S.ordVal D' y).toNat:=by
    change (π.B a).val _=_;rw[map_prod (π.B a).val]
    exact Finset.prod_congr rfl fun D' _=>map_pow (π.B a).val _ _
   have hu0:u.1≠0:=fun h0=>hu_not_m (by rw[show u=0 from Subtype.ext h0];exact m_P.zero_mem)
   refine⟨u,hu_not_m,Or.inr fun D' hBa'=> ?_⟩
   rw[ordVal_mul S D' hu0 hy0]
   by_cases hPD':P.onDiv D'
   · have h1:0≤S.ordVal D' u.1:=(ordVal_nonneg_iff S D' hu0).mpr (hBa' u.2)
     have h2:=hy.resolve_left hy0 D' hPD';omega
   · by_cases hmem:D'∈S_bad
     · have hprod_ord:∀T:Finset S.toProjModel.PrimeDiv,
         S.ordVal D' (∏D''∈T,(t_of D'').1^(-E' D''-S.ordVal D'' y).toNat) =
          ∑D''∈T,((-E' D''-S.ordVal D'' y).toNat:ℤ)*S.ordVal D' (t_of D'').1:=fun T=>by
        induction T using Finset.induction_on with
        | empty=>simp[ordVal_one]
        | insert D'' T hD'' ih=>
         rw[Finset.prod_insert hD'',Finset.sum_insert hD'']
         have h1:=pow_ne_zero (-E' D''-S.ordVal D'' y).toNat (ht_ne0 D'')
         have h2:(∏D₃∈T,(t_of D₃).1^(-E' D₃-S.ordVal D₃ y).toNat)≠0:=
          Finset.prod_ne_zero_iff.mpr fun D₃ _=>pow_ne_zero _ (ht_ne0 D₃)
         rw[ordVal_mul S D' h1 h2,ordVal_pow S D' (ht_ne0 D''),ih]
       have hnn:∀D''∈S_bad,0≤((-E' D''-S.ordVal D'' y).toNat:ℤ)*S.ordVal D' (t_of D'').1:=fun D'' _=>
        mul_nonneg (Nat.cast_nonneg _) ((ordVal_nonneg_iff S D' (ht_ne0 D'')).mpr (hBa' (t_of D'').2))
       have ht_pos:1≤S.ordVal D' (t_of D').1:=by
        dsimp only[t_of];split_ifs with h
        · exact(exists_sep_pt_on_chart π a P hBa D' hBa' hPD').choose_spec.2
        · exact absurd ⟨hBa',hPD'⟩ h
       have hterm: -E' D'-S.ordVal D' y≤((-E' D'-S.ordVal D' y).toNat:ℤ)*S.ordVal D' (t_of D').1:=by
        calc -E' D'-S.ordVal D' y≤((-E' D'-S.ordVal D' y).toNat:ℤ):=Int.self_le_toNat _
         _=((-E' D'-S.ordVal D' y).toNat:ℤ)*1:=(mul_one _).symm
         _≤((-E' D'-S.ordVal D' y).toNat:ℤ)*S.ordVal D' (t_of D').1:=
          mul_le_mul_of_nonneg_left ht_pos (Nat.cast_nonneg _)
       have hge: -E' D'-S.ordVal D' y≤S.ordVal D' u.1:=by
        rw[hu_val,hprod_ord S_bad];exact le_trans hterm (Finset.single_le_sum hnn hmem)
       omega
     · have hnot_in:D'∉(S.principalDiv y).support ∪ E'.support:=fun hu_in=>
        hmem (Finset.mem_filter.mpr ⟨hu_in,hBa',hPD'⟩)
       have hord0:S.ordVal D' y=0:=by
        have h0:=Finsupp.notMem_support_iff.mp (fun h=>hnot_in (Finset.mem_union_left _ h))
        rwa[S.principalDiv_apply hy0] at h0
       have hE0:E' D'=0:=Finsupp.notMem_support_iff.mp (fun h=>hnot_in (Finset.mem_union_right _ h))
       have hunn:0≤S.ordVal D' u.1:=(ordVal_nonneg_iff S D' hu0).mpr (hBa' u.2)
       omega
private lemma chartEval_ker{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div){x:K}
  (hx:chartSectPred π a E x)
  (h0:∀P:chartZa π a hne,chartEvalAt π a hne E hx P=0):
  ∃yD yC:K,chartSectPred π a (E-Finsupp.single D (1:ℤ)) yD ∧
   chartSectPred π a (E-Finsupp.single C₀ (1:ℤ)) yC∧x=yD+yC:=by
 let I:Ideal (π.B a):=
  { carrier:={b:π.B a | ∃yD yC:K,
     chartSectPred π a (E-Finsupp.single D (1:ℤ)) yD ∧
     chartSectPred π a (E-Finsupp.single C₀ (1:ℤ)) yC ∧
     b.1*x=yD+yC}
    add_mem':=by
     rintro b₁ b₂ ⟨yD₁,yC₁,hD₁,hC₁,h₁⟩ ⟨yD₂,yC₂,hD₂,hC₂,h₂⟩
     refine⟨yD₁+yD₂,yC₁+yC₂,chartSectPred_add π a _ hD₁ hD₂,
      chartSectPred_add π a _ hC₁ hC₂, ?_⟩
     change (b₁.1+b₂.1)*x=(yD₁+yD₂)+(yC₁+yC₂)
     rw[add_mul,h₁,h₂];ring
    zero_mem':=⟨0,0,Or.inl rfl,Or.inl rfl,by simp⟩
    smul_mem':=by
     rintro r b ⟨yD,yC,hD,hC,h⟩
     refine⟨r.1*yD,r.1*yC,chartSectPred_mul_B π a _ r hD,
      chartSectPred_mul_B π a _ r hC, ?_⟩
     change (r.1*b.1)*x=r.1*yD+r.1*yC
     rw[mul_assoc,h,mul_add] }
 have hI_top:I= ⊤ := by
  by_contra hne_top
  obtain⟨m,hm_max,hI_le⟩:=Ideal.exists_le_maximal I hne_top
  obtain⟨P,hP_loc⟩:=π.closedPt_of_maximal_B a m hm_max
  have hBaP:π.B a≤P.1:=hP_loc.symm ▸ fun z hz=>le_locSubalgebra _ m hz
  have hm_eq:m=(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom:=by
   apply hm_max.eq_of_le (locSubalgebra_B_eq_closedPt π a P hBaP).1.ne_top
   intro z hz
   change (⟨z.1,hBaP z.2⟩:P.1)∈maximalIdeal P.1
   rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
   intro hu
   have hnu:=(mem_prime_iff_not_isUnit_locSubalgebra (π.B a) m z).mp hz
   apply hnu
   obtain⟨u,hu'⟩:=hu
   exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹:(P.1)ˣ).1.1,hP_loc ▸ (u⁻¹:(P.1)ˣ).1.2⟩,Subtype.ext (by
    have h1:=congr_arg Subtype.val u.mul_inv
    change u.1.1*(u⁻¹:(P.1)ˣ).1.1=1 at h1
    have h2:u.1.1=z.1:=congr_arg Subtype.val hu'
    change z.1*(u⁻¹:(P.1)ˣ).1.1=1
    rw[←h2];exact h1)⟩
  by_cases hPD:P.onDiv D
  · by_cases hPC:P.onDiv C₀
    · have hP_Za:P∈chartZa π a hne:=Finset.mem_filter.mpr
       ⟨(SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD,hPC⟩,hBaP⟩
      have h0P:chartEvalAt π a hne E hx ⟨P,hP_Za⟩=0:=h0 ⟨P,hP_Za⟩
      unfold chartEvalAt at h0P
      rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_pair] at h0P
      obtain⟨r₁,r₂,hr12⟩:=h0P
      let y₁:K:=r₁.1*(localEq S P D).1*localDivEq S P E
      let y₂:K:=r₂.1*(localEq S P C₀).1*localDivEq S P E
      have hx_split:x=y₁+y₂:=by
       have hv:=congr_arg Subtype.val hr12
       change r₁.1*(localEq S P D).1+r₂.1*(localEq S P C₀).1=x/localDivEq S P E at hv
       have hneL:=localDivEq_ne_zero S P E
       calc x=(x/localDivEq S P E)*localDivEq S P E:=(div_mul_cancel₀ _ hneL).symm
        _=(r₁.1*(localEq S P D).1+r₂.1*(localEq S P C₀).1)*localDivEq S P E:=by rw[hv]
        _=y₁+y₂:=add_mul _ _ _
      have hy₁_P:y₁=0∨ ∀D',P.onDiv D'→ -(E-Finsupp.single D (1:ℤ)) D'≤S.ordVal D' y₁:=by
       by_cases hy10:y₁=0; · exact Or.inl hy10
       · right;intro D' hPD'
         have hr10:r₁.1≠0:=fun h0=>hy10 (by simp[y₁,h0])
         have hord_r1:0≤S.ordVal D' r₁.1:=(ordVal_nonneg_iff S D' hr10).mpr (hPD' r₁.2)
         rw[show y₁=r₁.1*((localEq S P D).1*localDivEq S P E) from by dsimp only[y₁];ring,
          ordVal_mul S D' hr10 (mul_ne_zero (localEq_val_ne_zero S P D) (localDivEq_ne_zero S P E)),
          ordVal_mul S D' (localEq_val_ne_zero S P D) (localDivEq_ne_zero S P E),
          ordVal_localDivEq S P E D' hPD',Finsupp.sub_apply,Finsupp.single_apply]
         by_cases hEq:D=D'
         · subst hEq;simp only[↓reduceIte];rw[ordVal_localEq_self S P D hPD'];omega
         · simp only[hEq, ↓reduceIte];rw[ordVal_localEq_ne S P hPD' hEq];omega
      have hy₂_P:y₂=0∨ ∀D',P.onDiv D'→ -(E-Finsupp.single C₀ (1:ℤ)) D'≤S.ordVal D' y₂:=by
       by_cases hy20:y₂=0; · exact Or.inl hy20
       · right;intro D' hPD'
         have hr20:r₂.1≠0:=fun h0=>hy20 (by simp[y₂,h0])
         have hord_r2:0≤S.ordVal D' r₂.1:=(ordVal_nonneg_iff S D' hr20).mpr (hPD' r₂.2)
         rw[show y₂=r₂.1*((localEq S P C₀).1*localDivEq S P E) from by dsimp only[y₂];ring,
          ordVal_mul S D' hr20 (mul_ne_zero (localEq_val_ne_zero S P C₀) (localDivEq_ne_zero S P E)),
          ordVal_mul S D' (localEq_val_ne_zero S P C₀) (localDivEq_ne_zero S P E),
          ordVal_localDivEq S P E D' hPD',Finsupp.sub_apply,Finsupp.single_apply]
         by_cases hEq:C₀=D'
         · subst hEq;simp only[↓reduceIte];rw[ordVal_localEq_self S P C₀ hPD'];omega
         · simp only[hEq, ↓reduceIte];rw[ordVal_localEq_ne S P hPD' hEq];omega
      obtain⟨u₁,hu₁_not,hu₁_mem⟩:=exists_clear_outside_pt π a P hBaP (E-Finsupp.single D 1) y₁ hy₁_P
      obtain⟨u₂,hu₂_not,hu₂_mem⟩:=exists_clear_outside_pt π a P hBaP (E-Finsupp.single C₀ 1) y₂ hy₂_P
      have hu12_I:u₁*u₂∈I:=by
       refine⟨u₂.1*(u₁.1*y₁),u₁.1*(u₂.1*y₂),
        chartSectPred_mul_B π a _ u₂ hu₁_mem,chartSectPred_mul_B π a _ u₁ hu₂_mem, ?_⟩
       change (u₁.1*u₂.1)*x=u₂.1*(u₁.1*y₁)+u₁.1*(u₂.1*y₂)
       rw[hx_split];ring
      have hu12_m:u₁*u₂∈m:=hI_le hu12_I
      rcases hm_max.isPrime.mem_or_mem hu12_m with h1 | h2
      · exact hu₁_not (show u₁∈(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ h1)
      · exact hu₂_not (show u₂∈(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ h2)
    · by_cases hBaC:π.B a≤C₀.1
      · obtain⟨t,ht_not,ht_pos⟩:=exists_sep_pt_on_chart π a P hBaP C₀ hBaC hPC
        have ht_I:t∈I:=by
         refine⟨0,t.1*x,Or.inl rfl, ?_,by simp⟩
         by_cases htx0:t.1*x=0
         · exact Or.inl htx0
         · right;intro D' hBa'
           have ht0:t.1≠0:=left_ne_zero_of_mul htx0
           have hx0:x≠0:=right_ne_zero_of_mul htx0
           rw[ordVal_mul S D' ht0 hx0,Finsupp.sub_apply,Finsupp.single_apply]
           have hx_ord:=hx.resolve_left hx0 D' hBa'
           by_cases hEq:C₀=D'
           · subst hEq;simp only[↓reduceIte];omega
           · simp only[hEq, ↓reduceIte]
             have hnn:=(ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2);omega
        exact ht_not (show t∈(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le ht_I)
      · have h1_I:(1:π.B a)∈I:=by
         refine⟨0,x,Or.inl rfl,hx.imp id fun h D' hBa'=> ?_,by simp⟩
         have hneC:C₀≠D':=fun hEq=>hBaC (hEq ▸ hBa')
         rw[Finsupp.sub_apply,Finsupp.single_apply];simp only[hneC, ↓reduceIte,sub_zero]
         exact h D' hBa'
        exact hm_max.isPrime.one_notMem (hI_le h1_I)
  · by_cases hBaD:π.B a≤D.1
    · obtain⟨t,ht_not,ht_pos⟩:=exists_sep_pt_on_chart π a P hBaP D hBaD hPD
      have ht_I:t∈I:=by
       refine⟨t.1*x,0, ?_,Or.inl rfl,by simp⟩
       by_cases htx0:t.1*x=0
       · exact Or.inl htx0
       · right;intro D' hBa'
         have ht0:t.1≠0:=left_ne_zero_of_mul htx0
         have hx0:x≠0:=right_ne_zero_of_mul htx0
         rw[ordVal_mul S D' ht0 hx0,Finsupp.sub_apply,Finsupp.single_apply]
         have hx_ord:=hx.resolve_left hx0 D' hBa'
         by_cases hEq:D=D'
         · subst hEq;simp only[↓reduceIte];omega
         · simp only[hEq, ↓reduceIte]
           have hnn:=(ordVal_nonneg_iff S D' ht0).mpr (hBa' t.2);omega
      exact ht_not (show t∈(maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le ht_I)
    · have h1_I:(1:π.B a)∈I:=by
       refine⟨x,0,hx.imp id fun h D' hBa'=> ?_,Or.inl rfl,by simp⟩
       have hneD:D≠D':=fun hEq=>hBaD (hEq ▸ hBa')
       rw[Finsupp.sub_apply,Finsupp.single_apply];simp only[hneD, ↓reduceIte,sub_zero]
       exact h D' hBa'
      exact hm_max.isPrime.one_notMem (hI_le h1_I)
 obtain⟨yD,yC,hD,hC,h1⟩:=(Ideal.eq_top_iff_one I).mp hI_top
 rw[OneMemClass.coe_one,one_mul] at h1
 exact⟨yD,yC,hD,hC,h1⟩
private lemma chartEval_surj{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div)
  (v:(P:chartZa π a hne)→ LocalQuot S P.1 D C₀):
  ∃x:K, ∃hx:chartSectPred π a E x, ∀P:chartZa π a hne,chartEvalAt π a hne E hx P=v P:=by
 let Za:=chartZa π a hne
 have hZa_on:∀P:Za,P.1.onDiv D∧P.1.onDiv C₀∧π.B a≤P.1.1:=fun P=>by
  have h1:=Finset.mem_filter.mp P.2
  have h2:=(SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mp h1.1
  exact⟨h2.1,h2.2,h1.2⟩
 have hhit:∀(P₀:Za), ∃x:K, ∃hx:chartSectPred π a E x,
   ∀P:Za,chartEvalAt π a hne E hx P=if h:P=P₀ then h ▸ v P₀ else 0:=by
  intro P₀
  have hBa₀:π.B a≤P₀.1.1:=(hZa_on P₀).2.2
  obtain⟨hm₀_max,hP₀_loc⟩:=locSubalgebra_B_eq_closedPt π a P₀.1 hBa₀
  let m₀:Ideal (π.B a):=(maximalIdeal P₀.1.1).comap (Subalgebra.inclusion hBa₀).toRingHom
  obtain⟨a_loc,ha_loc⟩:=Ideal.Quotient.mk_surjective (v P₀)
  have ha_mem:a_loc.1∈locSubalgebra (π.B a) m₀:=hP₀_loc ▸ a_loc.2
  obtain⟨p,q,hq_not,ha_eq⟩:=ha_mem
  have hq0:q.1≠0:=fun h0=>hq_not (by rw[show q=0 from Subtype.ext h0];exact m₀.zero_mem)
  have hz0_P₀:p.1*localDivEq S P₀.1 E=0 ∨
    ∀D',P₀.1.onDiv D'→ -E D'≤S.ordVal D' (p.1*localDivEq S P₀.1 E):=by
   by_cases h0:p.1*localDivEq S P₀.1 E=0; · exact Or.inl h0
   · right;intro D' hPD'
     have hp0:p.1≠0:=left_ne_zero_of_mul h0
     rw[ordVal_mul S D' hp0 (localDivEq_ne_zero S P₀.1 E),ordVal_localDivEq S P₀.1 E D' hPD']
     have hnn:0≤S.ordVal D' p.1:=(ordVal_nonneg_iff S D' hp0).mpr ((le_trans hBa₀ hPD') p.2)
     omega
  obtain⟨u₁,hu₁_not,hu₁_mem⟩:=exists_clear_outside_pt π a P₀.1 hBa₀ E (p.1*localDivEq S P₀.1 E) hz0_P₀
  have hsep_other:∀P:Za,P≠P₀ →
    ∃s:π.B a,(⟨s.1,(hZa_on P).2.2 s.2⟩:P.1.1)∈maximalIdeal P.1.1∧s∉m₀:=fun P hneP=>by
   obtain⟨hmP_max,hP_loc⟩:=locSubalgebra_B_eq_closedPt π a P.1 (hZa_on P).2.2
   let mP:Ideal (π.B a):=(maximalIdeal P.1.1).comap (Subalgebra.inclusion (hZa_on P).2.2).toRingHom
   have hnot_le:¬ mP≤ m₀:=fun hle=>hneP (Subtype.ext (Subtype.ext (by
    have heq_m:mP=m₀:=hmP_max.eq_of_le hm₀_max.ne_top hle
    rw[hP_loc,hP₀_loc];ext z
    change (∃r s:π.B a,s∉mP∧z=r.1/s.1)↔(∃r s:π.B a,s∉m₀∧z=r.1/s.1)
    rw[heq_m])))
   have⟨s,hs1,hs2⟩:∃s,s∈mP∧s∉m₀:=by
    by_contra hall;push Not at hall;exact hnot_le hall
   exact⟨s,hs1,hs2⟩
  let s_of:Za→π.B a:=fun P=>if h:P≠P₀ then (hsep_other P h).choose else 1
  let u₂:π.B a:= ∏P∈(Finset.univ:Finset Za).erase P₀,(s_of P)^(localInter S P.1 D C₀)
  have hu₂_not:u₂∉m₀:=by
   have hpr:∀T:Finset Za,(∏P∈T,(s_of P)^(localInter S P.1 D C₀))∉m₀:=fun T=>by
    induction T using Finset.induction_on with
    | empty=>simp only[Finset.prod_empty];exact hm₀_max.isPrime.one_notMem
    | insert P T hP ih=>
     rw[Finset.prod_insert hP]
     have hs_not:s_of P∉m₀:=by
      dsimp only[s_of];split_ifs with h
      · exact(hsep_other P h).choose_spec.2
      · exact hm₀_max.isPrime.one_notMem
     exact fun hm=>(hm₀_max.isPrime.mem_or_mem hm).elim
      (fun hp=>hs_not (hm₀_max.isPrime.mem_of_pow_mem _ hp)) ih
   exact hpr _
  let v₀:π.B a:=q*u₁*u₂
  have hv₀_not:v₀∉m₀:=fun hm=>by
   rcases hm₀_max.isPrime.mem_or_mem hm with hqu | hu2
   · rcases hm₀_max.isPrime.mem_or_mem hqu with hq | hu1
     · exact hq_not hq
     · exact hu₁_not hu1
   · exact hu₂_not hu2
  let c:C:=P₀.1.ev ⟨v₀.1,hBa₀ v₀.2⟩
  have hc0:c≠0:=fun h0=>hv₀_not ((ClosedPt.ev_eq_zero_iff P₀.1 ⟨v₀.1,hBa₀ v₀.2⟩).mp h0)
  let w:π.B a:=1-algebraMap C (π.B a) c⁻¹*v₀
  have hw_m₀:(⟨w.1,hBa₀ w.2⟩:P₀.1.1)∈maximalIdeal P₀.1.1:=by
   rw[←ClosedPt.ev_eq_zero_iff]
   have hweq:(⟨w.1,hBa₀ w.2⟩:P₀.1.1)=1-algebraMap C P₀.1.1 c⁻¹*⟨v₀.1,hBa₀ v₀.2⟩:=
    Subtype.ext rfl
   rw[hweq,map_sub,map_one,map_mul,ClosedPt.ev_algebraMap,inv_mul_cancel₀ hc0,sub_self]
  let N₀:=localInter S P₀.1 D C₀
  let v':π.B a:=algebraMap C (π.B a) c⁻¹ * ∑j∈Finset.range N₀,w^j
  have hv'v:v'*v₀=1-w^N₀:=by
   have h1:(∑j∈Finset.range N₀,w^j)*(1-w)=1-w^N₀:=by
    have:=geom_sum_mul w N₀;linear_combination -this
   have h1w:1-w=algebraMap C (π.B a) c⁻¹*v₀:=by dsimp only[w];ring
   calc v'*v₀=(∑j∈Finset.range N₀,w^j)*(algebraMap C (π.B a) c⁻¹*v₀):=by dsimp only[v'];ring
    _=(∑j∈Finset.range N₀,w^j)*(1-w):=by rw[←h1w]
    _=1-w^N₀:=h1
  let y:K:=(v'*u₂).1*(u₁.1*(p.1*localDivEq S P₀.1 E))
  have hy_mem:chartSectPred π a E y:=chartSectPred_mul_B π a E (v'*u₂) hu₁_mem
  refine⟨y,hy_mem,fun P=> ?_⟩
  by_cases hEqP:P=P₀
  · subst hEqP;simp only[↓reduceDIte];rw[←ha_loc]
    unfold chartEvalAt
    rw[Ideal.Quotient.eq]
    have hdiff:(⟨y/localDivEq S P.1 E,div_localDivEq_mem π a P.1 hBa₀ E hy_mem⟩:P.1.1)-a_loc =
      -((⟨w.1,hBa₀ w.2⟩:P.1.1)^N₀*a_loc):=Subtype.ext (by
     have hv'v_val:v'.1*(q.1*u₁.1*u₂.1)=1-w.1^N₀:=congr_arg Subtype.val hv'v
     have hL0:=localDivEq_ne_zero S P.1 E
     change ((v'.1*u₂.1)*(u₁.1*(p.1*localDivEq S P.1 E)))/localDivEq S P.1 E-a_loc.1 =
      -(w.1^N₀*a_loc.1)
     rw[mul_div_assoc,mul_div_assoc,mul_div_assoc,div_self hL0,mul_one,ha_eq]
     have hmul:(v'.1*u₂.1)*(u₁.1*p.1)=(v'.1*(q.1*u₁.1*u₂.1))*(p.1/q.1):=by
      field_simp [hq0]
     rw[hmul,hv'v_val];ring)
    rw[hdiff]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ((localQuot_props S P.1 hne).2.2 ⟨w.1,hBa₀ w.2⟩ hw_m₀))
  · simp only[hEqP, ↓reduceDIte]
    unfold chartEvalAt
    rw[Ideal.Quotient.eq_zero_iff_mem]
    have hBaP:=(hZa_on P).2.2
    have hz_mem:(v'.1*(u₁.1*(p.1*localDivEq S P₀.1 E)))/localDivEq S P.1 E∈P.1.1:=
     div_localDivEq_mem π a P.1 hBaP E (chartSectPred_mul_B π a E v' hu₁_mem)
    have hfac:(⟨y/localDivEq S P.1 E,div_localDivEq_mem π a P.1 hBaP E hy_mem⟩:P.1.1) =
      ⟨u₂.1,hBaP u₂.2⟩*⟨(v'.1*(u₁.1*(p.1*localDivEq S P₀.1 E)))/localDivEq S P.1 E,hz_mem⟩:=
     Subtype.ext (by change ((v'.1*u₂.1)*_)/_=u₂.1*((v'.1*_)/_);ring)
    rw[hfac]
    have hu₂_in:(⟨u₂.1,hBaP u₂.2⟩:P.1.1)∈Ideal.span ({localEq S P.1 D,localEq S P.1 C₀}:Set P.1.1):=by
     have hmemP:P∈(Finset.univ:Finset Za).erase P₀:=Finset.mem_erase.mpr ⟨hEqP,Finset.mem_univ P⟩
     obtain⟨k,hk⟩:=Finset.dvd_prod_of_mem (fun Q:Za=>(s_of Q)^(localInter S Q.1 D C₀)) hmemP
     have hval:(⟨u₂.1,hBaP u₂.2⟩:P.1.1) =
       (⟨(s_of P).1,hBaP (s_of P).2⟩:P.1.1)^(localInter S P.1 D C₀)*⟨k.1,hBaP k.2⟩:=
      Subtype.ext (by
       have:=congr_arg Subtype.val hk
       dsimp only[u₂]
       simpa using this)
     rw[hval]
     have hs_mP:(⟨(s_of P).1,hBaP (s_of P).2⟩:P.1.1)∈maximalIdeal P.1.1:=by
      dsimp only[s_of];split_ifs with h
      · exact(hsep_other P h).choose_spec.1
      · exact absurd hEqP h
     exact Ideal.mul_mem_right _ _ ((localQuot_props S P.1 hne).2.2 _ hs_mP)
    exact Ideal.mul_mem_right _ _ hu₂_in
 have hsum:∀T:Finset Za, ∃x:K, ∃hx:chartSectPred π a E x,
   ∀P:Za,chartEvalAt π a hne E hx P=if P∈T then v P else 0:=fun T=>by
  induction T using Finset.induction_on with
  | empty=>
   refine⟨0,Or.inl rfl,fun P=> ?_⟩
   simp only[Finset.notMem_empty, ↓reduceIte]
   unfold chartEvalAt
   rw[Ideal.Quotient.eq_zero_iff_mem]
   convert Ideal.zero_mem _ using 1;apply Subtype.ext;exact zero_div _
  | insert P₀ T hP₀ ih=>
   obtain⟨x₀,hx₀,hev₀⟩:=hhit P₀
   obtain⟨xT,hxT,hevT⟩:=ih
   have hadd:=chartSectPred_add π a E hx₀ hxT
   refine⟨x₀+xT,hadd,fun P=> ?_⟩
   have hev_add:chartEvalAt π a hne E hadd P =
     chartEvalAt π a hne E hx₀ P+chartEvalAt π a hne E hxT P:=by
    unfold chartEvalAt
    rw[←map_add];congr 1;apply Subtype.ext;exact add_div _ _ _
   rw[hev_add,hev₀ P,hevT P]
   by_cases hEq:P=P₀
   · subst hEq;simp[hP₀]
   · simp[Finset.mem_insert,hEq]
 obtain⟨x,hx,hev⟩:=hsum Finset.univ
 exact⟨x,hx,fun P=>by simpa using hev P⟩
private lemma chartSkyscraperEquiv{S:SmoothProjSurface C K}(π:P2Projection S)(a:Fin 3)
  {R:Type*} [CommRing R][Algebra C R](toB:R →+* π.B a)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div)
  (M:S.Div→Type _) [∀E',AddCommGroup (M E')] [∀E',Module C (M E')]
  [∀E',Module R (M E')] [∀E',IsScalarTower C R (M E')]
  (toK:∀E',M E'→K)
  (hpred:∀E' (m:M E'),chartSectPred π a E' (toK E' m))
  (hofK:∀E' (x:K),chartSectPred π a E' x→ ∃m:M E',toK E' m=x)
  (hinjK:∀E',Function.Injective (toK E'))
  (hadd:∀E' (m₁ m₂:M E'),toK E' (m₁+m₂)=toK E' m₁+toK E' m₂)
  (hneg:∀E' (m:M E'),toK E' (-m)= -(toK E' m))
  (hsub:∀E' (m₁ m₂:M E'),toK E' (m₁-m₂)=toK E' m₁-toK E' m₂)
  (hsmulC:∀E' (c:C)(m:M E'),toK E' (c•m)=algebraMap C K c*toK E' m)
  (hsmulR:∀E' (r:R)(m:M E'),toK E' (r•m)=(toB r).1*toK E' m)
  (incC:∀E',M (E'-Finsupp.single C₀ (1:ℤ)) →ₗ[R] M E')
  (hincC:∀E' m,toK E' (incC E' m)=toK _ m)
  (incD:M (E-Finsupp.single D (1:ℤ)) →ₗ[R] M E)
  (hincD:∀m,toK E (incD m)=toK _ m)
  (incQ:(M (E-Finsupp.single D (1:ℤ)) ⧸ LinearMap.range (incC (E-Finsupp.single D (1:ℤ)))) →ₗ[R]
   (M E ⧸ LinearMap.range (incC E)))
  (hincQ:∀m,incQ (Submodule.Quotient.mk m)=Submodule.Quotient.mk (incD m)):
  ∃e:((M E ⧸ LinearMap.range (incC E)) ⧸ LinearMap.range incQ) ≃ₗ[C]
      (P:chartZa π a hne)→ LocalQuot S P.1 D C₀,
   ∀(r:R) (q:(M E ⧸ LinearMap.range (incC E)) ⧸ LinearMap.range incQ) (P:chartZa π a hne),
    e (r•q) P=(⟨(toB r).1,(Finset.mem_filter.mp P.2).2 (toB r).2⟩:P.1.1)•e q P:=by
 let Za:=chartZa π a hne
 have hZa_on:∀P:Za,P.1.onDiv D∧P.1.onDiv C₀∧π.B a≤P.1.1:=fun P=>by
  have h1:=Finset.mem_filter.mp P.2
  have h2:=(SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mp h1.1
  exact⟨h2.1,h2.2,h1.2⟩
 let ev0:M E →ₗ[C] (P:Za)→ LocalQuot S P.1 D C₀:=
  { toFun:=fun m P=>chartEvalAt π a hne E (hpred E m) P
    map_add':=fun x y=>funext fun P=>by
     unfold chartEvalAt
     rw[Pi.add_apply, ←map_add];congr 1;apply Subtype.ext
     change toK E (x+y)/localDivEq S P.1 E=toK E x/localDivEq S P.1 E+toK E y/localDivEq S P.1 E
     rw[hadd,add_div]
    map_smul':=fun c x=>funext fun P=>by
     unfold chartEvalAt
     let I_P:Ideal P.1.1:=Ideal.span ({localEq S P.1 D,localEq S P.1 C₀}:Set P.1.1)
     let y_P:P.1.1:=⟨toK E x/localDivEq S P.1 E,div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E x)⟩
     change Ideal.Quotient.mk I_P _=Ideal.Quotient.mk I_P (c•y_P)
     congr 1;apply Subtype.ext
     rw[Subalgebra.coe_smul,Algebra.smul_def]
     change toK E (c•x)/localDivEq S P.1 E=algebraMap C K c*(toK E x/localDivEq S P.1 E)
     rw[hsmulC,mul_div_assoc] }
 have hev0_smul:∀(r:R) (m:M E) (P:Za),
   ev0 (r•m) P=(⟨(toB r).1,(hZa_on P).2.2 (toB r).2⟩:P.1.1)•ev0 m P:=fun r m P=>by
  change chartEvalAt π a hne E (hpred E (r•m)) P=_
  unfold chartEvalAt
  change Ideal.Quotient.mk (Ideal.span ({localEq S P.1 D,localEq S P.1 C₀}:Set P.1.1)) _ =
   Ideal.Quotient.mk _ _*Ideal.Quotient.mk _ _
  rw[←map_mul];congr 1;apply Subtype.ext
  change toK E (r•m)/localDivEq S P.1 E=(toB r).1*(toK E m/localDivEq S P.1 E)
  rw[hsmulR,mul_div_assoc]
 have hev0_C:∀m:M (E-Finsupp.single C₀ 1),ev0 (incC E m)=0:=fun m=>funext fun P=>by
  change chartEvalAt π a hne E (hpred E (incC E m)) P=0
  unfold chartEvalAt
  rw[Ideal.Quotient.eq_zero_iff_mem]
  have hsp:=div_localDivEq_mem_span π a P.1 (hZa_on P).2.2 E C₀ (hZa_on P).2.1
   (hincC E m ▸ hpred _ m) (div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E (incC E m)))
  exact Ideal.span_mono (by simp) hsp
 have hev0_D:∀m:M (E-Finsupp.single D 1),ev0 (incD m)=0:=fun m=>funext fun P=>by
  change chartEvalAt π a hne E (hpred E (incD m)) P=0
  unfold chartEvalAt
  rw[Ideal.Quotient.eq_zero_iff_mem]
  have hsp:=div_localDivEq_mem_span π a P.1 (hZa_on P).2.2 E D (hZa_on P).1
   (hincD m ▸ hpred _ m) (div_localDivEq_mem π a P.1 (hZa_on P).2.2 E (hpred E (incD m)))
  exact Ideal.span_mono (by simp) hsp
 let p₁:Submodule R (M E):=LinearMap.range (incC E)
 let Q₁:=M E ⧸ p₁
 let p₂:Submodule R Q₁:=LinearMap.range incQ
 let Q₂:=Q₁ ⧸ p₂
 let ev1Add:Q₁ →+ ((P:Za)→ LocalQuot S P.1 D C₀):=
  QuotientAddGroup.lift p₁.toAddSubgroup ev0.toAddMonoidHom (by
   rintro _ ⟨m,rfl⟩;exact hev0_C m)
 let ev1:Q₁ →ₗ[C] (P:Za)→ LocalQuot S P.1 D C₀:=
  { toFun:=ev1Add
    map_add':=ev1Add.map_add
    map_smul':=fun c q=>by
     obtain⟨m,rfl⟩:=Submodule.Quotient.mk_surjective p₁ q
     change ev0 (c•m)=c•ev0 m;exact ev0.map_smul c m }
 let evAdd:Q₂ →+ ((P:Za)→ LocalQuot S P.1 D C₀):=
  QuotientAddGroup.lift p₂.toAddSubgroup ev1.toAddMonoidHom (by
   rintro _ ⟨q,rfl⟩
   obtain⟨m,rfl⟩:=Submodule.Quotient.mk_surjective (LinearMap.range (incC (E-Finsupp.single D 1))) q
   rw[hincQ]
   exact hev0_D m)
 let ev:Q₂ →ₗ[C] (P:Za)→ LocalQuot S P.1 D C₀:=
  { toFun:=evAdd
    map_add':=evAdd.map_add
    map_smul':=fun c q=>by
     obtain⟨q1,rfl⟩:=Submodule.Quotient.mk_surjective p₂ q
     change ev1 (c•q1)=c•ev1 q1;exact ev1.map_smul c q1 }
 have hev_mk:∀m:M E,ev (p₂.mkQ (p₁.mkQ m))=ev0 m:=fun _=>rfl
 have hev_smul:∀(r:R) (q:Q₂) (P:Za),
   ev (r•q) P=(⟨(toB r).1,(hZa_on P).2.2 (toB r).2⟩:P.1.1)•ev q P:=fun r q P=>by
  obtain⟨q1,rfl⟩:=Submodule.Quotient.mk_surjective p₂ q
  obtain⟨m,rfl⟩:=Submodule.Quotient.mk_surjective p₁ q1
  exact hev0_smul r m P
 have hev_inj:Function.Injective ev:=by
  rw[injective_iff_map_eq_zero]
  intro q hq
  obtain⟨q1,rfl⟩:=Submodule.Quotient.mk_surjective p₂ q
  obtain⟨m,rfl⟩:=Submodule.Quotient.mk_surjective p₁ q1
  change ev (p₂.mkQ (p₁.mkQ m))=0 at hq
  rw[hev_mk] at hq
  obtain⟨yD,yC,hD,hC,hsplit⟩:=chartEval_ker π a hne E (hpred E m) (fun P=>congr_fun hq P)
  obtain⟨mD,hmD⟩:=hofK _ yD hD
  obtain⟨mC,hmC⟩:=hofK _ yC hC
  rw[Submodule.Quotient.mk_eq_zero]
  refine⟨Submodule.Quotient.mk mD, ?_⟩
  rw[hincQ,Submodule.Quotient.eq]
  refine⟨-mC,hinjK E ?_⟩
  rw[hincC,hneg,hsub,hincD,hmD,hmC,hsplit];ring
 have hev_surj:Function.Surjective ev:=by
  intro v
  obtain⟨x,hx,hv⟩:=chartEval_surj π a hne E v
  obtain⟨m,hm⟩:=hofK E x hx
  refine⟨p₂.mkQ (p₁.mkQ m),funext fun P=> ?_⟩
  rw[hev_mk, ←hv P]
  change chartEvalAt π a hne E (hpred E m) P=chartEvalAt π a hne E hx P
  unfold chartEvalAt
  congr 1;apply Subtype.ext
  change toK E m/localDivEq S P.1 E=x/localDivEq S P.1 E
  rw[hm]
 exact⟨LinearEquiv.ofBijective ev ⟨hev_inj,hev_surj⟩,hev_smul⟩
private lemma TSheaf_chart0_equiv{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div):
  ∃e0:(TSheaf π C₀ D E).M0 ≃ₗ[C] (P:chartZa π 0 hne)→ LocalQuot S P.1 D C₀,
   ∀(r:A0 C) (q:(TSheaf π C₀ D E).M0) (P:chartZa π 0 hne),
    e0 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩:P.1.1)•e0 q P:=by
 let toB0:A0 C →+* π.B 0:=
  { toFun:=fun r=>⟨laurEmbed π r.1,π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2)⟩
    map_one':=Subtype.ext (map_one _)
    map_mul':=fun _ _=>Subtype.ext (map_mul _ _ _)
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
 exact chartSkyscraperEquiv π 0 toB0 hne E
  (fun E'=>(OSheaf π E').M0) (fun _ m=>m.1.val) (fun _ m=>m.2)
  (fun _ x hx=>⟨⟨⟨x⟩,hx⟩,rfl⟩) (fun _ _ _ h=>Subtype.ext (KOver.ext h))
  (fun _ _ _=>rfl) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun E'=>(incDivHom π E' C₀).f0) (fun _ _=>rfl)
  (incDivHom π E D).f0 (fun _=>rfl) (incQHom π C₀ D E).f0 (fun _=>rfl)
private lemma TSheaf_chart1_equiv{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div):
  ∃e1:(TSheaf π C₀ D E).M1 ≃ₗ[C] (P:chartZa π 1 hne)→ LocalQuot S P.1 D C₀,
   ∀(r:A1 C) (q:(TSheaf π C₀ D E).M1) (P:chartZa π 1 hne),
    e1 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩:P.1.1)•e1 q P:=by
 let toB1:A1 C →+* π.B 1:=
  { toFun:=fun r=>⟨laurEmbed π r.1,π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2)⟩
    map_one':=Subtype.ext (map_one _)
    map_mul':=fun _ _=>Subtype.ext (map_mul _ _ _)
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
 exact chartSkyscraperEquiv π 1 toB1 hne E
  (fun E'=>(OSheaf π E').M1) (fun _ m=>m.1.val) (fun _ m=>m.2)
  (fun _ x hx=>⟨⟨⟨x⟩,hx⟩,rfl⟩) (fun _ _ _ h=>Subtype.ext (KOver.ext h))
  (fun _ _ _=>rfl) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun E'=>(incDivHom π E' C₀).f1) (fun _ _=>rfl)
  (incDivHom π E D).f1 (fun _=>rfl) (incQHom π C₀ D E).f1 (fun _=>rfl)
private lemma TSheaf_chart2_equiv{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div):
  ∃e2:(TSheaf π C₀ D E).M2 ≃ₗ[C] (P:chartZa π 2 hne)→ LocalQuot S P.1 D C₀,
   ∀(r:A2 C) (q:(TSheaf π C₀ D E).M2) (P:chartZa π 2 hne),
    e2 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 2 (laurEmbed_A2_le_P2 π r.2))⟩:P.1.1)•e2 q P:=by
 let toB2:A2 C →+* π.B 2:=
  { toFun:=fun r=>⟨laurEmbed π r.1,π.P_le_B 2 (laurEmbed_A2_le_P2 π r.2)⟩
    map_one':=Subtype.ext (map_one _)
    map_mul':=fun _ _=>Subtype.ext (map_mul _ _ _)
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
 exact chartSkyscraperEquiv π 2 toB2 hne E
  (fun E'=>(OSheaf π E').M2) (fun _ m=>m.1.val) (fun _ m=>m.2)
  (fun _ x hx=>⟨⟨⟨x⟩,hx⟩,rfl⟩) (fun _ _ _ h=>Subtype.ext (KOver.ext h))
  (fun _ _ _=>rfl) (fun _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun E'=>(incDivHom π E' C₀).f2) (fun _ _=>rfl)
  (incDivHom π E D).f2 (fun _=>rfl) (incQHom π C₀ D E).f2 (fun _=>rfl)
private def mulEndLocal{S:SmoothProjSurface C K}{C₀ D:S.toProjModel.PrimeDiv}
  (P:S.toProjModel.ClosedPt)(w:P.1):LocalQuot S P D C₀ →ₗ[C] LocalQuot S P D C₀ where
 toFun q:=w•q
 map_add' _ _:=smul_add _ _ _
 map_smul' c q:=by change w•(c•q)=c•(w•q);rw[smul_comm]
private lemma mulEndLocal_pow{S:SmoothProjSurface C K}{C₀ D:S.toProjModel.PrimeDiv}
  (P:S.toProjModel.ClosedPt)(w:P.1)(k:ℕ)(q:LocalQuot S P D C₀):
  ((mulEndLocal (C₀:=C₀) (D:=D) P w)^k) q=(w^k)•q:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul];rfl
private lemma mulEndLocal_bij{S:SmoothProjSurface C K}{C₀ D:S.toProjModel.PrimeDiv}
  (P:S.toProjModel.ClosedPt)(w:P.1)(hu:IsUnit w):
  Function.Bijective (mulEndLocal (C₀:=C₀) (D:=D) P w):=by
 obtain⟨u,rfl⟩:=hu
 refine⟨fun x y h=> ?_,fun y=>⟨(u⁻¹:(P.1)ˣ).1•y, ?_⟩⟩
 · calc x=(u⁻¹:(P.1)ˣ).1•((u:P.1)•x):=by rw[smul_smul,Units.inv_mul,one_smul]
    _=(u⁻¹:(P.1)ˣ).1•((u:P.1)•y):=congr_arg _ h
    _=y:=by rw[smul_smul,Units.inv_mul,one_smul]
 · change (u:P.1)•((u⁻¹:(P.1)ˣ).1•y)=y;rw[smul_smul,Units.mul_inv,one_smul]
private lemma mulEndLocal_nil{S:SmoothProjSurface C K}{C₀ D:S.toProjModel.PrimeDiv}
  (hne:D≠C₀)(P:S.toProjModel.ClosedPt)(w:P.1)(hnu:¬ IsUnit w):
  ∃k:ℕ, ∀q:LocalQuot S P D C₀,((mulEndLocal (C₀:=C₀) (D:=D) P w)^k) q=0:=by
 refine⟨localInter S P D C₀,fun q=> ?_⟩
 rw[mulEndLocal_pow]
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
 change Ideal.Quotient.mk _ (w^localInter S P D C₀*x)=0
 rw[Ideal.Quotient.eq_zero_iff_mem]
 exact Ideal.mul_mem_right x _ ((localQuot_props S P hne).2.2 w ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
private lemma skyscraper_overlap_01{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(F:P2Coh C)
  (e0:F.M0 ≃ₗ[C](P:chartZa π 0 hne)→ LocalQuot S P.1 D C₀)
  (he0:∀(r:A0 C)(q:F.M0)(P:chartZa π 0 hne),
   e0 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩:P.1.1)•e0 q P):
  ∃e01:F.M01 ≃ₗ[C] (P:{P:chartZa π 0 hne // π.B 1≤P.1.1})→ LocalQuot S P.1.1 D C₀,
   (∀(x:F.M0)(P:{P:chartZa π 0 hne // π.B 1≤P.1.1}),e01 (F.r0_01 x) P=e0 x P.1) ∧
   (∀(n:ℕ)(y:F.M01)(P:{P:chartZa π 0 hne // π.B 1≤P.1.1}),
    e01 (((inc0_01 (C:=C)).toRingHom uA0)^n•y) P =
     ((mulEndLocal (C₀:=C₀) (D:=D) P.1.1
      ⟨π.y 1/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩)^n) (e01 y P)):=by
 have huA0_val:laurEmbed π (uA0 (C:=C)).1=π.y 1/π.y 0:=by
  change laurEmbed π (mon C 1 0)=π.y 1/π.y 0;rw[laurEmbed_mon,zpow_one,zpow_zero,mul_one];rfl
 exact isAwayLoc_pi_equiv (uUnit01 (C:=C)).isUnit F.loc0_01
  (fun P:chartZa π 0 hne=>LocalQuot S P.1 D C₀) e0
  (fun P=>mulEndLocal P.1 ⟨π.y 1/π.y 0,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩)
  (fun x P=>(he0 uA0 x P).trans (congr_arg (fun w:P.1.1=>w•e0 x P) (Subtype.ext huA0_val)))
  (fun P:chartZa π 0 hne=>π.B 1≤P.1.1)
  (fun P hP=>mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 0 1 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
  (fun P hP=>mulEndLocal_nil hne P.1 _ (fun hu=>hP ((ratio_y_isUnit_iff_B_le π 0 1 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
private lemma skyscraper_overlap_012{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(F:P2Coh C)
  (e0:F.M0 ≃ₗ[C](P:chartZa π 0 hne)→ LocalQuot S P.1 D C₀)
  (he0:∀(r:A0 C)(q:F.M0)(P:chartZa π 0 hne),
   e0 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩:P.1.1)•e0 q P)
  (e01:F.M01 ≃ₗ[C](P:{P:chartZa π 0 hne // π.B 1≤P.1.1})→ LocalQuot S P.1.1 D C₀)
  (he01_r:∀(x:F.M0)(P:{P:chartZa π 0 hne // π.B 1≤P.1.1}),e01 (F.r0_01 x) P=e0 x P.1)
  (he01_pow:∀(n:ℕ)(y:F.M01)(P:{P:chartZa π 0 hne // π.B 1≤P.1.1}),
   e01 (((inc0_01 (C:=C)).toRingHom uA0)^n•y) P =
    ((mulEndLocal (C₀:=C₀) (D:=D) P.1.1
     ⟨π.y 1/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩)^n) (e01 y P)):
  Nonempty (F.M012 ≃ₗ[C] (P:{P:{P:chartZa π 0 hne // π.B 1≤P.1.1} // π.B 2≤P.1.1.1})→ LocalQuot S P.1.1.1 D C₀):=by
 have hvA0_val:laurEmbed π (vA0 (C:=C)).1=π.y 2/π.y 0:=by
  change laurEmbed π (mon C 0 1)=π.y 2/π.y 0;rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];rfl
 have h01_v:∀(y:F.M01) (P:{P:chartZa π 0 hne // π.B 1≤P.1.1}),
   e01 ((vA01 (C:=C))•y) P =
    mulEndLocal P.1.1 ⟨π.y 2/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩ (e01 y P):=by
  intro y P
  obtain⟨n,x,hx⟩:=F.loc0_01.surj y
  let uP:P.1.1.1:=⟨π.y 1/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 1))⟩
  let vP:P.1.1.1:=⟨π.y 2/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩
  have huP:IsUnit uP:=(ratio_y_isUnit_iff_B_le π 0 1 P.1.1 (Finset.mem_filter.mp P.1.2).2).mpr P.2
  have hinj_un:∀m:ℕ,Function.Injective ((mulEndLocal (C₀:=C₀) (D:=D) P.1.1 uP)^m):=fun m=>by
   induction m with
   | zero=>intro _ _ h;simpa using h
   | succ k ih=>
    intro a b h;rw[pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at h
    exact ih ((mulEndLocal_bij P.1.1 uP huP).1 h)
  apply hinj_un n
  have hr_vx:F.r0_01 ((vA0 (C:=C))•x) =
    ((inc0_01 (C:=C)).toRingHom uA0)^n•((vA01 (C:=C))•y):=by
   rw[F.loc0_01.map_smul,hx,smul_smul,smul_smul]
   congr 1;exact mul_comm _ _
  have hvP_eq:(⟨laurEmbed π (vA0 (C:=C)).1,
    (Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π (vA0 (C:=C)).2))⟩:P.1.1.1)=vP:=
   Subtype.ext hvA0_val
  have hv_e0:e0 ((vA0 (C:=C))•x) P.1=vP•e0 x P.1:=by
   rw[he0 vA0 x P.1,hvP_eq]
  calc ((mulEndLocal (C₀:=C₀) (D:=D) P.1.1 uP)^n) (e01 ((vA01 (C:=C))•y) P)
    = e01 (((inc0_01 (C:=C)).toRingHom uA0)^n•((vA01 (C:=C))•y)) P:=(he01_pow n _ P).symm
   _=e01 (F.r0_01 ((vA0 (C:=C))•x)) P:=by rw[←hr_vx]
   _=e0 ((vA0 (C:=C))•x) P.1:=he01_r _ P
   _=vP•e0 x P.1:=hv_e0
   _=vP•e01 (F.r0_01 x) P:=by rw[he01_r x P]
   _=vP•e01 (((inc0_01 (C:=C)).toRingHom uA0)^n•y) P:=by rw[hx]
   _=vP•(((mulEndLocal (C₀:=C₀) (D:=D) P.1.1 uP)^n) (e01 y P)):=by rw[he01_pow n y P]
   _=vP•((uP^n)•e01 y P):=by rw[mulEndLocal_pow (C₀:=C₀) (D:=D) P.1.1 uP n (e01 y P)]
   _=(uP^n)•(vP•e01 y P):=by rw[smul_smul,smul_smul,mul_comm]
   _=((mulEndLocal (C₀:=C₀) (D:=D) P.1.1 uP)^n) (mulEndLocal P.1.1 vP (e01 y P)):=
      (mulEndLocal_pow (C₀:=C₀) (D:=D) P.1.1 uP n (vP•e01 y P)).symm
 obtain⟨e012,_,_⟩:=isAwayLoc_pi_equiv (vUnit012 (C:=C)).isUnit F.loc01_012
  (fun P:{P:chartZa π 0 hne // π.B 1≤P.1.1}=>LocalQuot S P.1.1 D C₀) e01
  (fun P=>mulEndLocal P.1.1 ⟨π.y 2/π.y 0,(Finset.mem_filter.mp P.1.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩)
  h01_v
  (fun P:{P:chartZa π 0 hne // π.B 1≤P.1.1}=>π.B 2≤P.1.1.1)
  (fun P hP=>mulEndLocal_bij P.1.1 _ ((ratio_y_isUnit_iff_B_le π 0 2 P.1.1 (Finset.mem_filter.mp P.1.2).2).mpr hP))
  (fun P hP=>mulEndLocal_nil hne P.1.1 _ (fun hu=>hP ((ratio_y_isUnit_iff_B_le π 0 2 P.1.1 (Finset.mem_filter.mp P.1.2).2).mp hu)))
 exact⟨e012⟩
private lemma skyscraper_overlaps_02_12{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(F:P2Coh C)
  (e0:F.M0 ≃ₗ[C](P:chartZa π 0 hne)→ LocalQuot S P.1 D C₀)
  (he0:∀(r:A0 C)(q:F.M0)(P:chartZa π 0 hne),
   e0 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩:P.1.1)•e0 q P)
  (e1:F.M1 ≃ₗ[C](P:chartZa π 1 hne)→ LocalQuot S P.1 D C₀)
  (he1:∀(r:A1 C)(q:F.M1)(P:chartZa π 1 hne),
   e1 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩:P.1.1)•e1 q P):
  Nonempty (F.M02 ≃ₗ[C] (P:{P:chartZa π 0 hne // π.B 2≤P.1.1})→ LocalQuot S P.1.1 D C₀) ∧
  Nonempty (F.M12 ≃ₗ[C] (P:{P:chartZa π 1 hne // π.B 2≤P.1.1})→ LocalQuot S P.1.1 D C₀):=by
 have hvA0_val:laurEmbed π (vA0 (C:=C)).1=π.y 2/π.y 0:=by
  change laurEmbed π (mon C 0 1)=π.y 2/π.y 0;rw[laurEmbed_mon,zpow_zero,zpow_one,one_mul];rfl
 have hvuA1_val:laurEmbed π (vuA1 (C:=C)).1=π.y 2/π.y 1:=by
  change laurEmbed π (mon C (-1) 1)=π.y 2/π.y 1;rw[laurEmbed_mon,zpow_neg_one,zpow_one]
  change (π.y 1/π.y 0)⁻¹*(π.y 2/π.y 0)=π.y 2/π.y 1;field_simp [π.y_ne0 0,π.y_ne0 1]
 obtain⟨e02,_,_⟩:=isAwayLoc_pi_equiv (vUnit02 (C:=C)).isUnit F.loc0_02
  (fun P:chartZa π 0 hne=>LocalQuot S P.1 D C₀) e0
  (fun P=>mulEndLocal P.1 ⟨π.y 2/π.y 0,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (π.ratio_y_mem_P 0 2))⟩)
  (fun x P=>(he0 vA0 x P).trans (congr_arg (fun w:P.1.1=>w•e0 x P) (Subtype.ext hvA0_val)))
  (fun P:chartZa π 0 hne=>π.B 2≤P.1.1)
  (fun P hP=>mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 0 2 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
  (fun P hP=>mulEndLocal_nil hne P.1 _ (fun hu=>hP ((ratio_y_isUnit_iff_B_le π 0 2 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
 obtain⟨e12,_,_⟩:=isAwayLoc_pi_equiv (vuUnit12 (C:=C)).isUnit F.loc1_12
  (fun P:chartZa π 1 hne=>LocalQuot S P.1 D C₀) e1
  (fun P=>mulEndLocal P.1 ⟨π.y 2/π.y 1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (π.ratio_y_mem_P 1 2))⟩)
  (fun x P=>(he1 vuA1 x P).trans (congr_arg (fun w:P.1.1=>w•e1 x P) (Subtype.ext hvuA1_val)))
  (fun P:chartZa π 1 hne=>π.B 2≤P.1.1)
  (fun P hP=>mulEndLocal_bij P.1 _ ((ratio_y_isUnit_iff_B_le π 1 2 P.1 (Finset.mem_filter.mp P.2).2).mpr hP))
  (fun P hP=>mulEndLocal_nil hne P.1 _ (fun hu=>hP ((ratio_y_isUnit_iff_B_le π 1 2 P.1 (Finset.mem_filter.mp P.2).2).mp hu)))
 exact⟨⟨e02⟩,⟨e12⟩⟩
private lemma finrank_pi_localQuot{S:SmoothProjSurface C K}{C₀ D:S.toProjModel.PrimeDiv}
  (hne:D≠C₀){ι:Type*} [Fintype ι](g:ι→ S.toProjModel.ClosedPt):
  Module.finrank C ((i:ι)→ LocalQuot S (g i) D C₀)= ∑i:ι,localInter S (g i) D C₀:=by
 have:∀i,Module.Free C (LocalQuot S (g i) D C₀):=fun _=>Module.Free.of_divisionRing C _
 have:∀i,FiniteDimensional C (LocalQuot S (g i) D C₀):=fun i=>(localQuot_props S (g i) hne).1
 rw[Module.finrank_pi_fintype (R:=C) (M:=fun i=>LocalQuot S (g i) D C₀)]
 exact Finset.sum_congr rfl fun i _=>(localQuot_props S (g i) hne).2.1
private lemma chi_of_skyscraper_charts{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(F:P2Coh C)
  (e0:F.M0 ≃ₗ[C](P:chartZa π 0 hne)→ LocalQuot S P.1 D C₀)
  (he0:∀(r:A0 C)(q:F.M0)(P:chartZa π 0 hne),
   e0 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 0 (laurEmbed_A0_le_P0 π r.2))⟩:P.1.1)•e0 q P)
  (e1:F.M1 ≃ₗ[C](P:chartZa π 1 hne)→ LocalQuot S P.1 D C₀)
  (he1:∀(r:A1 C)(q:F.M1)(P:chartZa π 1 hne),
   e1 (r•q) P=(⟨laurEmbed π r.1,(Finset.mem_filter.mp P.2).2 (π.P_le_B 1 (laurEmbed_A1_le_P1 π r.2))⟩:P.1.1)•e1 q P)
  (e2:F.M2 ≃ₗ[C](P:chartZa π 2 hne)→ LocalQuot S P.1 D C₀):
  P2Coh.chi F=inter S (Finsupp.single D 1) (Finsupp.single C₀ 1):=by
 let Z:Finset S.toProjModel.ClosedPt:=(SurfaceInter7000.finite_common_closedPt S hne).toFinset
 let Z012:=Z.filter fun P=>π.B 0≤P.1∧π.B 1≤P.1∧π.B 2≤P.1
 obtain⟨e01,he01_r,he01_pow⟩:=skyscraper_overlap_01 π hne F e0 he0
 obtain⟨e012⟩:=skyscraper_overlap_012 π hne F e0 he0 e01 he01_r he01_pow
 obtain⟨⟨e02⟩,⟨e12⟩⟩:=skyscraper_overlaps_02_12 π hne F e0 he0 e1 he1
 have hfin_loc:∀P:S.toProjModel.ClosedPt,FiniteDimensional C (LocalQuot S P D C₀):=
  fun P=>(localQuot_props S P hne).1
 have hfin0:FiniteDimensional C F.M0:=Module.Finite.of_surjective e0.symm.toLinearMap e0.symm.surjective
 have hfin1:FiniteDimensional C F.M1:=Module.Finite.of_surjective e1.symm.toLinearMap e1.symm.surjective
 have hfin2:FiniteDimensional C F.M2:=Module.Finite.of_surjective e2.symm.toLinearMap e2.symm.surjective
 have hfin01:FiniteDimensional C F.M01:=Module.Finite.of_surjective e01.symm.toLinearMap e01.symm.surjective
 have hfin02:FiniteDimensional C F.M02:=Module.Finite.of_surjective e02.symm.toLinearMap e02.symm.surjective
 have hfin12:FiniteDimensional C F.M12:=Module.Finite.of_surjective e12.symm.toLinearMap e12.symm.surjective
 have hfin012:FiniteDimensional C F.M012:=Module.Finite.of_surjective e012.symm.toLinearMap e012.symm.surjective
 have hsum_filter:∀(p:S.toProjModel.ClosedPt→ Prop) [DecidablePred p],
   (∑P:Z.filter p,localInter S P.1 D C₀) =
    ∑P∈Z,if p P then localInter S P D C₀ else 0:=fun p _=>by
  rw[Finset.univ_eq_attach,Finset.sum_attach (Z.filter p) (fun P=>localInter S P D C₀),
   Finset.sum_filter]
 have hsum_sub:∀(p q:S.toProjModel.ClosedPt→ Prop) [DecidablePred p] [DecidablePred q],
   (∑P:{P:Z.filter p // q P.1},localInter S P.1.1 D C₀) =
    ∑P∈Z,if p P∧q P then localInter S P D C₀ else 0:=fun p q _ _=>by
  let eSub:{P:Z.filter p // q P.1} ≃ (Z.filter fun P=>p P∧q P):=
   { toFun:=fun P=>⟨P.1.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.1.2).1,
      (Finset.mem_filter.mp P.1.2).2,P.2⟩⟩
     invFun:=fun P=>⟨⟨P.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.2).1,
      (Finset.mem_filter.mp P.2).2.1⟩⟩,(Finset.mem_filter.mp P.2).2.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  rw[Fintype.sum_equiv eSub (fun P=>localInter S P.1.1 D C₀) (fun P=>localInter S P.1 D C₀) (fun _=>rfl)]
  exact hsum_filter (fun P=>p P∧q P)
 have hsum_sub3:
   (∑P:{P:{P:chartZa π 0 hne // π.B 1≤P.1.1} // π.B 2≤P.1.1.1},localInter S P.1.1.1 D C₀) =
    ∑P∈Z,if π.B 0≤P.1∧π.B 1≤P.1∧π.B 2≤P.1 then localInter S P D C₀ else 0:=by
  let eSub3:{P:{P:chartZa π 0 hne // π.B 1≤P.1.1} // π.B 2≤P.1.1.1} ≃ Z012:=
   { toFun:=fun P=>⟨P.1.1.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.1.1.2).1,
      (Finset.mem_filter.mp P.1.1.2).2,P.1.2,P.2⟩⟩
     invFun:=fun P=>⟨⟨⟨P.1,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp P.2).1,
      (Finset.mem_filter.mp P.2).2.1⟩⟩,(Finset.mem_filter.mp P.2).2.2.1⟩,(Finset.mem_filter.mp P.2).2.2.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  rw[Fintype.sum_equiv eSub3 (fun P=>localInter S P.1.1.1 D C₀) (fun P=>localInter S P.1 D C₀) (fun _=>rfl)]
  exact hsum_filter (fun P=>π.B 0≤P.1∧π.B 1≤P.1∧π.B 2≤P.1)
 have hrk0:Module.finrank C F.M0= ∑P∈Z,if π.B 0≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e0).trans ((finrank_pi_localQuot hne (fun P:chartZa π 0 hne=>P.1)).trans (hsum_filter _))
 have hrk1:Module.finrank C F.M1= ∑P∈Z,if π.B 1≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e1).trans ((finrank_pi_localQuot hne (fun P:chartZa π 1 hne=>P.1)).trans (hsum_filter _))
 have hrk2:Module.finrank C F.M2= ∑P∈Z,if π.B 2≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e2).trans ((finrank_pi_localQuot hne (fun P:chartZa π 2 hne=>P.1)).trans (hsum_filter _))
 have hrk01:Module.finrank C F.M01= ∑P∈Z,if π.B 0≤P.1∧π.B 1≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e01).trans ((finrank_pi_localQuot hne (fun P:{P:chartZa π 0 hne // π.B 1≤P.1.1}=>P.1.1)).trans
   (hsum_sub (fun P=>π.B 0≤P.1) (fun P=>π.B 1≤P.1)))
 have hrk02:Module.finrank C F.M02= ∑P∈Z,if π.B 0≤P.1∧π.B 2≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e02).trans ((finrank_pi_localQuot hne (fun P:{P:chartZa π 0 hne // π.B 2≤P.1.1}=>P.1.1)).trans
   (hsum_sub (fun P=>π.B 0≤P.1) (fun P=>π.B 2≤P.1)))
 have hrk12:Module.finrank C F.M12= ∑P∈Z,if π.B 1≤P.1∧π.B 2≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e12).trans ((finrank_pi_localQuot hne (fun P:{P:chartZa π 1 hne // π.B 2≤P.1.1}=>P.1.1)).trans
   (hsum_sub (fun P=>π.B 1≤P.1) (fun P=>π.B 2≤P.1)))
 have hrk012:Module.finrank C F.M012 =
   ∑P∈Z,if π.B 0≤P.1∧π.B 1≤P.1∧π.B 2≤P.1 then localInter S P D C₀ else 0:=
  (LinearEquiv.finrank_eq e012).trans
   ((finrank_pi_localQuot hne (fun P:{P:{P:chartZa π 0 hne // π.B 1≤P.1.1} // π.B 2≤P.1.1.1}=>P.1.1.1)).trans hsum_sub3)
 rw[chi_eq_alt_finrank F,hrk0,hrk1,hrk2,hrk01,hrk02,hrk12,hrk012]
 push_cast
 simp only[←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
 have hsum_eq:(∑P∈Z,
   (((if π.B 0≤P.1 then (localInter S P D C₀:ℤ) else 0) +
    (if π.B 1≤P.1 then (localInter S P D C₀:ℤ) else 0) +
    (if π.B 2≤P.1 then (localInter S P D C₀:ℤ) else 0)) -
    ((if π.B 0≤P.1∧π.B 1≤P.1 then (localInter S P D C₀:ℤ) else 0) +
    (if π.B 0≤P.1∧π.B 2≤P.1 then (localInter S P D C₀:ℤ) else 0) +
    (if π.B 1≤P.1∧π.B 2≤P.1 then (localInter S P D C₀:ℤ) else 0)) +
    (if π.B 0≤P.1∧π.B 1≤P.1∧π.B 2≤P.1 then (localInter S P D C₀:ℤ) else 0))) =
   ∑P∈Z,(localInter S P D C₀:ℤ):=by
  refine Finset.sum_congr rfl fun P _=> ?_
  obtain⟨a,ha⟩:=π.cover_closedPt P
  by_cases h0:π.B 0≤P.1<;>by_cases h1:π.B 1≤P.1<;>by_cases h2:π.B 2≤P.1
  all_goals simp only[h0,h1,h2,and_self,and_false,false_and, ↓reduceIte]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · exfalso;fin_cases a<;>first | exact h0 ha | exact h1 ha | exact h2 ha
 rw[hsum_eq, ←Nat.cast_sum]
 rw[inter_single_single,primeInter_of_ne S hne]
 simp only[one_mul]
 congr 1
 exact(primeInterDistinct_eq_sum_of_subset S hne Z fun P hPD hPC=>
  (SurfaceInter7000.finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD,hPC⟩).symm
theorem chi_TSheaf_eq_inter{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div):
  P2Coh.chi (TSheaf π C₀ D E)=inter S (Finsupp.single D 1) (Finsupp.single C₀ 1):=by
 obtain⟨e0,he0⟩:=TSheaf_chart0_equiv π hne E
 obtain⟨e1,he1⟩:=TSheaf_chart1_equiv π hne E
 obtain⟨e2,_⟩:=TSheaf_chart2_equiv π hne E
 exact chi_of_skyscraper_charts π hne (TSheaf π C₀ D E) e0 he0 e1 he1 e2
end SkyscraperSheaf
section BilinearRR
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
lemma chi_QSheaf_sub_ne{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div):
  P2Coh.chi (QSheaf π C₀ E)-P2Coh.chi (QSheaf π C₀ (E-Finsupp.single D 1)) =
   inter S (Finsupp.single D 1) (Finsupp.single C₀ 1):=by
 rw[←chi_TSheaf_eq π hne E,chi_TSheaf_eq_inter π hne E]
lemma chi_QSheaf_add_single_ne{S:SmoothProjSurface C K}(π:P2Projection S)
  {C₀ D:S.toProjModel.PrimeDiv}(hne:D≠C₀)(E:S.Div)(k:ℤ):
  P2Coh.chi (QSheaf π C₀ (E+Finsupp.single D k))-P2Coh.chi (QSheaf π C₀ E) =
   inter S (Finsupp.single D k) (Finsupp.single C₀ 1):=by
 have hstep_pos:∀(n:ℕ) (E₀:S.Div),
   P2Coh.chi (QSheaf π C₀ (E₀+Finsupp.single D (n:ℤ)))-P2Coh.chi (QSheaf π C₀ E₀) =
    (n:ℤ)*inter S (Finsupp.single D 1) (Finsupp.single C₀ 1):=by
  intro n;induction n with
  | zero=>intro E₀;simp
  | succ n ih=>
   intro E₀
   have h1:=chi_QSheaf_sub_ne π hne (E₀+Finsupp.single D ((n+1:ℕ):ℤ))
   have hsub:E₀+Finsupp.single D ((n+1:ℕ):ℤ)-Finsupp.single D 1=E₀+Finsupp.single D (n:ℤ):=by
    ext D';simp only[Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>push_cast<;>omega
   rw[hsub] at h1
   have h2:=ih E₀
   push_cast at h1 ⊢;linarith
 have hsmul_single:Finsupp.single D k=k•Finsupp.single D (1:ℤ):=by
  ext D';simp[Finsupp.single_apply]
 conv_rhs=>rw[hsmul_single,map_zsmul,LinearMap.smul_apply,smul_eq_mul]
 cases k with
 | ofNat n=>
  have h:=hstep_pos n E
  simpa using h
 | negSucc n=>
  have h:=hstep_pos (n+1) (E+Finsupp.single D (Int.negSucc n))
  have heq:E+Finsupp.single D (Int.negSucc n)+Finsupp.single D ((n+1:ℕ):ℤ)=E:=by
   ext D';simp only[Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>omega
  rw[heq] at h
  rw[Int.negSucc_eq] at h ⊢;push_cast at h ⊢;linarith
lemma chi_QSheaf_add_of_notMem{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(E F:S.Div)(hnot:C₀∉F.support):
  P2Coh.chi (QSheaf π C₀ (E+F))-P2Coh.chi (QSheaf π C₀ E) =
   inter S F (Finsupp.single C₀ 1):=by
 induction F using Finsupp.induction generalizing E with
 | zero=>simp
 | single_add D k F hD hk ih=>
  have hnot_eq:(Finsupp.single D k+F) C₀=0:=Finsupp.notMem_support_iff.mp hnot
  have hne:D≠C₀:=fun hEq=>by
   subst hEq
   rw[Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hD,add_zero] at hnot_eq
   exact hk hnot_eq
  have hnotF:C₀∉F.support:=by
   rw[Finsupp.notMem_support_iff]
   rw[Finsupp.add_apply,Finsupp.single_eq_of_ne hne.symm,zero_add] at hnot_eq
   exact hnot_eq
  have h1:=chi_QSheaf_add_single_ne π hne (E+F) k
  have h2:=ih E hnotF
  have hadd:E+(Finsupp.single D k+F)=E+F+Finsupp.single D k:=by abel
  rw[hadd,map_add,LinearMap.add_apply]
  linarith
lemma chi_QSheaf_sub_self{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(E:S.Div):
  P2Coh.chi (QSheaf π C₀ E)-P2Coh.chi (QSheaf π C₀ (E-Finsupp.single C₀ 1)) =
   inter S (Finsupp.single C₀ 1) (Finsupp.single C₀ 1):=by
 obtain⟨g,hg0,hg_ord⟩:=SurfaceInter7000.exists_ordVal_eq_one S C₀
 let R:S.Div:=S.principalDiv g-Finsupp.single C₀ 1
 have hC₀_not:C₀∉R.support:=by
  rw[Finsupp.notMem_support_iff,Finsupp.sub_apply,S.principalDiv_apply hg0,hg_ord,Finsupp.single_eq_same,sub_self]
 have hshift:P2Coh.chi (QSheaf π C₀ (E-Finsupp.single C₀ 1))=P2Coh.chi (QSheaf π C₀ (E+R)):=by
  rw[chi_QSheaf_eq,chi_QSheaf_eq]
  have h1:E-Finsupp.single C₀ 1+S.principalDiv g=E+R:=by dsimp only[R];abel
  have h2:E-Finsupp.single C₀ 1-Finsupp.single C₀ 1+S.principalDiv g=E+R-Finsupp.single C₀ 1:=by
   dsimp only[R];abel
  rw[←chi_OSheaf_add_principalDiv π (E-Finsupp.single C₀ 1) hg0,h1,
   ←chi_OSheaf_add_principalDiv π (E-Finsupp.single C₀ 1-Finsupp.single C₀ 1) hg0,h2]
 have hdisj:=chi_QSheaf_add_of_notMem π C₀ E R hC₀_not
 have hR_inter:inter S R (Finsupp.single C₀ 1)= -inter S (Finsupp.single C₀ 1) (Finsupp.single C₀ 1):=by
  dsimp only[R];rw[map_sub,LinearMap.sub_apply,SurfaceInter7000.inter_principalDiv_left,zero_sub]
 linarith
theorem chi_QSheaf_add{S:SmoothProjSurface C K}(π:P2Projection S)
  (C₀:S.toProjModel.PrimeDiv)(E F:S.Div):
  P2Coh.chi (QSheaf π C₀ (E+F))-P2Coh.chi (QSheaf π C₀ E) =
   inter S F (Finsupp.single C₀ 1):=by
 have hsingle:∀(D:S.toProjModel.PrimeDiv) (k:ℤ) (E₀:S.Div),
   P2Coh.chi (QSheaf π C₀ (E₀+Finsupp.single D k))-P2Coh.chi (QSheaf π C₀ E₀) =
    inter S (Finsupp.single D k) (Finsupp.single C₀ 1):=by
  intro D k E₀
  by_cases hne:D=C₀
  · subst hne
    have hstep_pos:∀(n:ℕ) (E₁:S.Div),
      P2Coh.chi (QSheaf π D (E₁+Finsupp.single D (n:ℤ)))-P2Coh.chi (QSheaf π D E₁) =
       (n:ℤ)*inter S (Finsupp.single D 1) (Finsupp.single D 1):=by
     intro n;induction n with
     | zero=>intro E₁;simp
     | succ n ih=>
      intro E₁
      have h1:=chi_QSheaf_sub_self π D (E₁+Finsupp.single D ((n+1:ℕ):ℤ))
      have hsub:E₁+Finsupp.single D ((n+1:ℕ):ℤ)-Finsupp.single D 1=E₁+Finsupp.single D (n:ℤ):=by
       ext D';simp only[Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>push_cast<;>omega
      rw[hsub] at h1
      have h2:=ih E₁
      push_cast at h1 ⊢;linarith
    have hsmul_single:Finsupp.single D k=k•Finsupp.single D (1:ℤ):=by
     ext D';simp[Finsupp.single_apply]
    conv_rhs=>rw[hsmul_single,map_zsmul,LinearMap.smul_apply,smul_eq_mul]
    cases k with
    | ofNat n=>simpa using hstep_pos n E₀
    | negSucc n=>
     have h:=hstep_pos (n+1) (E₀+Finsupp.single D (Int.negSucc n))
     have heq:E₀+Finsupp.single D (Int.negSucc n)+Finsupp.single D ((n+1:ℕ):ℤ)=E₀:=by
      ext D';simp only[Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>omega
     rw[heq] at h;rw[Int.negSucc_eq] at h ⊢;push_cast at h ⊢;linarith
  · exact chi_QSheaf_add_single_ne π hne E₀ k
 induction F using Finsupp.induction generalizing E with
 | zero=>simp
 | single_add D k F hD hk ih=>
  have h1:=hsingle D k (E+F)
  have h2:=ih E
  have hadd:E+(Finsupp.single D k+F)=E+F+Finsupp.single D k:=by abel
  rw[hadd,map_add,LinearMap.add_apply]
  linarith
theorem chi_OSheaf_bilinear{S:SmoothProjSurface C K}(π:P2Projection S)(E D:S.Div):
  P2Coh.chi (OSheaf π (E+D))-P2Coh.chi (OSheaf π E) -
   P2Coh.chi (OSheaf π D)+P2Coh.chi (OSheaf π 0)=inter S E D:=by
 have hsingle_step:∀(C₀:S.toProjModel.PrimeDiv) (D₀:S.Div),
   (P2Coh.chi (OSheaf π (E+(D₀+Finsupp.single C₀ 1)))-P2Coh.chi (OSheaf π (E+D₀))) -
   (P2Coh.chi (OSheaf π (D₀+Finsupp.single C₀ 1))-P2Coh.chi (OSheaf π D₀)) =
    inter S E (Finsupp.single C₀ 1):=fun C₀ D₀=>by
  have h1:=chi_QSheaf_add π C₀ (D₀+Finsupp.single C₀ 1) E
  have hEq1:D₀+Finsupp.single C₀ 1+E=E+(D₀+Finsupp.single C₀ 1):=by abel
  have hEq2:E+(D₀+Finsupp.single C₀ 1)-Finsupp.single C₀ 1=E+D₀:=by abel
  have hEq3:D₀+Finsupp.single C₀ 1-Finsupp.single C₀ 1=D₀:=by abel
  rw[hEq1,chi_QSheaf_eq,chi_QSheaf_eq,hEq2,hEq3] at h1
  exact h1
 have hsingle_k:∀(C₀:S.toProjModel.PrimeDiv) (k:ℤ) (D₀:S.Div),
   (P2Coh.chi (OSheaf π (E+(D₀+Finsupp.single C₀ k)))-P2Coh.chi (OSheaf π (E+D₀))) -
   (P2Coh.chi (OSheaf π (D₀+Finsupp.single C₀ k))-P2Coh.chi (OSheaf π D₀)) =
    inter S E (Finsupp.single C₀ k):=by
  intro C₀ k D₀
  have hpos:∀(n:ℕ) (D₁:S.Div),
    (P2Coh.chi (OSheaf π (E+(D₁+Finsupp.single C₀ (n:ℤ))))-P2Coh.chi (OSheaf π (E+D₁))) -
    (P2Coh.chi (OSheaf π (D₁+Finsupp.single C₀ (n:ℤ)))-P2Coh.chi (OSheaf π D₁)) =
     (n:ℤ)*inter S E (Finsupp.single C₀ 1):=by
   intro n;induction n with
   | zero=>intro D₁;simp
   | succ n ih=>
    intro D₁
    have h1:=hsingle_step C₀ (D₁+Finsupp.single C₀ (n:ℤ))
    have h2:=ih D₁
    have heq:D₁+Finsupp.single C₀ (n:ℤ)+Finsupp.single C₀ 1=D₁+Finsupp.single C₀ ((n+1:ℕ):ℤ):=by
     ext D';simp only[Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>push_cast<;>omega
    rw[heq] at h1;push_cast at h1 ⊢;linarith
  have hsmul_single:Finsupp.single C₀ k=k•Finsupp.single C₀ (1:ℤ):=by
   ext D';simp[Finsupp.single_apply]
  conv_rhs=>rw[hsmul_single,map_zsmul,smul_eq_mul]
  cases k with
  | ofNat n=>simpa using hpos n D₀
  | negSucc n=>
   have h:=hpos (n+1) (D₀+Finsupp.single C₀ (Int.negSucc n))
   have heq:D₀+Finsupp.single C₀ (Int.negSucc n)+Finsupp.single C₀ ((n+1:ℕ):ℤ)=D₀:=by
    ext D';simp only[Finsupp.add_apply,Finsupp.single_apply];split_ifs<;>omega
   rw[heq] at h;rw[Int.negSucc_eq] at h ⊢;push_cast at h ⊢;linarith
 induction D using Finsupp.induction with
 | zero=>simp
 | single_add C₀ k D₀ hC₀ hk ih=>
  have h1:=hsingle_k C₀ k D₀
  have hcomm:D₀+Finsupp.single C₀ k=Finsupp.single C₀ k+D₀:=add_comm _ _
  rw[hcomm] at h1
  rw[map_add];linarith
theorem chi_OSheaf_nsmul{S:SmoothProjSurface C K}(π:P2Projection S)(D:S.Div)(n:ℕ):
  2*P2Coh.chi (OSheaf π (n•D)) =
   inter S D D*(n:ℤ)^2 +
    (2*P2Coh.chi (OSheaf π D)-2*P2Coh.chi (OSheaf π 0)-inter S D D)*(n:ℤ) +
    2*P2Coh.chi (OSheaf π 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have hbil:=chi_OSheaf_bilinear π (n•D) D
  have hns:(n+1)•D=n•D+D:=succ_nsmul D n
  have hinter:inter S (n•D) D=(n:ℤ)*inter S D D:=by
   rw[map_nsmul,LinearMap.smul_apply,nsmul_eq_mul]
  rw[←hns,hinter] at hbil
  push_cast
  linarith
theorem chi_OSheaf_neg_nsmul{S:SmoothProjSurface C K}(π:P2Projection S)(D:S.Div)(n:ℕ):
  2*P2Coh.chi (OSheaf π (n•(-D))) =
   inter S D D*(n:ℤ)^2 +
    (2*P2Coh.chi (OSheaf π (-D))-2*P2Coh.chi (OSheaf π 0)-inter S D D)*(n:ℤ) +
    2*P2Coh.chi (OSheaf π 0):=by
 have h:=chi_OSheaf_nsmul π (-D) n
 have hneg:inter S (-D) (-D)=inter S D D:=by simp
 rwa[hneg] at h
end BilinearRR
end
end SurfaceAsympRR7000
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
namespace P2CechHodge7000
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
end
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
variable{C: Type u} [Field C]
structure P2CohIso(F: P2Coh.{u, v₁} C) (G: P2Coh.{u, v₂} C) where
  hom: P2Coh.Hom F G
  inv: P2Coh.Hom G F
  left0:∀x, inv.f0 (hom.f0 x)= x
  left1:∀x, inv.f1 (hom.f1 x)= x
  left2:∀x, inv.f2 (hom.f2 x)= x
  left01:∀x, inv.f01 (hom.f01 x)= x
  left02:∀x, inv.f02 (hom.f02 x)= x
  left12:∀x, inv.f12 (hom.f12 x)= x
  left012:∀x, inv.f012 (hom.f012 x)= x
  right0:∀y, hom.f0 (inv.f0 y)= y
  right1:∀y, hom.f1 (inv.f1 y)= y
  right2:∀y, hom.f2 (inv.f2 y)= y
  right01:∀y, hom.f01 (inv.f01 y)= y
  right02:∀y, hom.f02 (inv.f02 y)= y
  right12:∀y, hom.f12 (inv.f12 y)= y
  right012:∀y, hom.f012 (inv.f012 y)= y
namespace P2CohIso
def H0_equiv{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}(e: P2CohIso F G):
    P2Coh.H0 F ≃ₗ[C] P2Coh.H0 G:=
  LinearEquiv.ofLinearMap (P2Coh.H0_map e.hom) (P2Coh.H0_map e.inv)
    (LinearMap.ext fun _=>Subtype.ext (Prod.ext (e.right0 _) (Prod.ext (e.right1 _) (e.right2 _))))
    (LinearMap.ext fun _=>Subtype.ext (Prod.ext (e.left0 _) (Prod.ext (e.left1 _) (e.left2 _))))
def H1_equiv{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}(e: P2CohIso F G):
    P2Coh.H1 F ≃ₗ[C] P2Coh.H1 G:=
  LinearEquiv.ofLinearMap (P2Coh.H1_map e.hom) (P2Coh.H1_map e.inv)
    (LinearMap.ext fun q=>by
      obtain⟨y, rfl⟩:= Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (P2Coh.Z1_map e.hom (P2Coh.Z1_map e.inv y))= Submodule.Quotient.mk y
      congr 1;exact Subtype.ext (Prod.ext (e.right01 _) (Prod.ext (e.right02 _) (e.right12 _))))
    (LinearMap.ext fun q=>by
      obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (P2Coh.Z1_map e.inv (P2Coh.Z1_map e.hom x))= Submodule.Quotient.mk x
      congr 1;exact Subtype.ext (Prod.ext (e.left01 _) (Prod.ext (e.left02 _) (e.left12 _))))
def H2_equiv{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}(e: P2CohIso F G):
    P2Coh.H2 F ≃ₗ[C] P2Coh.H2 G:=
  LinearEquiv.ofLinearMap (P2Coh.H2_map e.hom) (P2Coh.H2_map e.inv)
    (LinearMap.ext fun q=>by
      obtain⟨y, rfl⟩:= Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.hom.f012 (e.inv.f012 y))= Submodule.Quotient.mk y
      rw[e.right012])
    (LinearMap.ext fun q=>by
      obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (e.inv.f012 (e.hom.f012 x))= Submodule.Quotient.mk x
      rw[e.left012])
end P2CohIso
private lemma isAwayLoc_smul_unit{R S: Type*} [CommRing R][CommRing S]
    {M N: Type*} [AddCommGroup M][AddCommGroup N][Module R M][Module S N]
    {i: R →+* S}{s: R}{r: M→ N}(h: IsAwayLoc i s r)(w: Sˣ):
    IsAwayLoc i s (fun x=>(w: S) • r x) where
  map_smul a x:= by rw[h.map_smul, smul_smul, smul_smul, mul_comm]
  surj y:= by
    obtain⟨n, x, hx⟩:= h.surj ((w⁻¹: Sˣ) • y)
    refine⟨n, x, ?_⟩
    rw[hx, smul_smul, mul_comm (w: S), mul_smul]
    congr 1;rw[Units.smul_def, smul_smul, Units.mul_inv, one_smul]
  ker x hx:= by
    have h0: r x= 0:= by
      calc r x= ((w⁻¹: Sˣ): S) • ((w: S) • r x):= by rw[smul_smul, Units.inv_mul, one_smul]
        _= 0:= by rw[hx, smul_zero]
    exact h.ker x h0
private lemma uUnit01_zpow_val(m: ℤ): ((uUnit01 (C:= C) ^ m: (A01 C)ˣ).1: Laur2 C)= mon C m 0:= by
  have hnat:∀k: ℕ, ((uUnit01 (C:= C) ^ k: (A01 C)ˣ).1: Laur2 C)= (mon C 1 0) ^ k:= fun k=>by
    induction k with
    | zero=>rfl
    | succ k ih=>rw[pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih];rfl
  cases m with
  | ofNat n=>
    change ((uUnit01 (C:= C) ^ n: (A01 C)ˣ).1: Laur2 C)= mon C (n: ℤ) 0
    rw[hnat n, mon_pow];simp
  | negSucc n=>
    change (((uUnit01 (C:= C) ^ (n + 1))⁻¹: (A01 C)ˣ).1: Laur2 C)= mon C (-(n + 1: ℤ)) 0
    have hpos: ((uUnit01 (C:= C) ^ (n + 1): (A01 C)ˣ).1: Laur2 C)= mon C (n + 1: ℤ) 0:= by
      rw[hnat (n + 1), mon_pow];simp
    have hprod: ((uUnit01 (C:= C) ^ (n + 1): (A01 C)ˣ).1: Laur2 C) *
        (((uUnit01 (C:= C) ^ (n + 1))⁻¹: (A01 C)ˣ).1: Laur2 C)= 1:= by
      rw[←Subalgebra.coe_mul, ←Units.val_mul, mul_inv_cancel];rfl
    rw[hpos] at hprod
    calc (((uUnit01 (C:= C) ^ (n + 1))⁻¹: (A01 C)ˣ).1: Laur2 C)
        = (mon C (-(n + 1: ℤ)) 0 * mon C (n + 1: ℤ) 0) *
            (((uUnit01 (C:= C) ^ (n + 1))⁻¹: (A01 C)ˣ).1: Laur2 C):= by
          rw[mon_mul];simp[mon_zero_zero]
      _= mon C (-(n + 1: ℤ)) 0 * (mon C (n + 1: ℤ) 0 *
            (((uUnit01 (C:= C) ^ (n + 1))⁻¹: (A01 C)ˣ).1: Laur2 C)):= mul_assoc _ _ _
      _= mon C (-(n + 1: ℤ)) 0:= by rw[hprod, mul_one]
private lemma vUnit02_zpow_val(m: ℤ): ((vUnit02 (C:= C) ^ m: (A02 C)ˣ).1: Laur2 C)= mon C 0 m:= by
  have hnat:∀k: ℕ, ((vUnit02 (C:= C) ^ k: (A02 C)ˣ).1: Laur2 C)= (mon C 0 1) ^ k:= fun k=>by
    induction k with
    | zero=>rfl
    | succ k ih=>rw[pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih];rfl
  cases m with
  | ofNat n=>
    change ((vUnit02 (C:= C) ^ n: (A02 C)ˣ).1: Laur2 C)= mon C 0 (n: ℤ)
    rw[hnat n, mon_pow];simp
  | negSucc n=>
    change (((vUnit02 (C:= C) ^ (n + 1))⁻¹: (A02 C)ˣ).1: Laur2 C)= mon C 0 (-(n + 1: ℤ))
    have hpos: ((vUnit02 (C:= C) ^ (n + 1): (A02 C)ˣ).1: Laur2 C)= mon C 0 (n + 1: ℤ):= by
      rw[hnat (n + 1), mon_pow];simp
    have hprod: ((vUnit02 (C:= C) ^ (n + 1): (A02 C)ˣ).1: Laur2 C) *
        (((vUnit02 (C:= C) ^ (n + 1))⁻¹: (A02 C)ˣ).1: Laur2 C)= 1:= by
      rw[←Subalgebra.coe_mul, ←Units.val_mul, mul_inv_cancel];rfl
    rw[hpos] at hprod
    calc (((vUnit02 (C:= C) ^ (n + 1))⁻¹: (A02 C)ˣ).1: Laur2 C)
        = (mon C 0 (-(n + 1: ℤ)) * mon C 0 (n + 1: ℤ)) *
            (((vUnit02 (C:= C) ^ (n + 1))⁻¹: (A02 C)ˣ).1: Laur2 C):= by
          rw[mon_mul];simp[mon_zero_zero]
      _= mon C 0 (-(n + 1: ℤ)) * (mon C 0 (n + 1: ℤ) *
            (((vUnit02 (C:= C) ^ (n + 1))⁻¹: (A02 C)ˣ).1: Laur2 C)):= mul_assoc _ _ _
      _= mon C 0 (-(n + 1: ℤ)):= by rw[hprod, mul_one]
private lemma vuUnit12_zpow_val(m: ℤ): ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ).1: Laur2 C)= mon C (-m) m:= by
  have hnat:∀k: ℕ, ((vuUnit12 (C:= C) ^ k: (A12 C)ˣ).1: Laur2 C)= (mon C (-1) 1) ^ k:= fun k=>by
    induction k with
    | zero=>rfl
    | succ k ih=>rw[pow_succ, pow_succ, Units.val_mul, Subalgebra.coe_mul, ih];rfl
  cases m with
  | ofNat n=>
    change ((vuUnit12 (C:= C) ^ n: (A12 C)ˣ).1: Laur2 C)= mon C (-(n: ℤ)) (n: ℤ)
    rw[hnat n, mon_pow];simp
  | negSucc n=>
    change (((vuUnit12 (C:= C) ^ (n + 1))⁻¹: (A12 C)ˣ).1: Laur2 C)= mon C (n + 1: ℤ) (-(n + 1: ℤ))
    have hpos: ((vuUnit12 (C:= C) ^ (n + 1): (A12 C)ˣ).1: Laur2 C)= mon C (-(n + 1: ℤ)) (n + 1: ℤ):= by
      rw[hnat (n + 1), mon_pow];simp
    have hprod: ((vuUnit12 (C:= C) ^ (n + 1): (A12 C)ˣ).1: Laur2 C) *
        (((vuUnit12 (C:= C) ^ (n + 1))⁻¹: (A12 C)ˣ).1: Laur2 C)= 1:= by
      rw[←Subalgebra.coe_mul, ←Units.val_mul, mul_inv_cancel];rfl
    rw[hpos] at hprod
    calc (((vuUnit12 (C:= C) ^ (n + 1))⁻¹: (A12 C)ˣ).1: Laur2 C)
        = (mon C (n + 1: ℤ) (-(n + 1: ℤ)) * mon C (-(n + 1: ℤ)) (n + 1: ℤ)) *
            (((vuUnit12 (C:= C) ^ (n + 1))⁻¹: (A12 C)ˣ).1: Laur2 C):= by
          rw[mon_mul];simp[mon_zero_zero]
      _= mon C (n + 1: ℤ) (-(n + 1: ℤ)) * (mon C (-(n + 1: ℤ)) (n + 1: ℤ) *
            (((vuUnit12 (C:= C) ^ (n + 1))⁻¹: (A12 C)ˣ).1: Laur2 C)):= mul_assoc _ _ _
      _= mon C (n + 1: ℤ) (-(n + 1: ℤ)):= by rw[hprod, mul_one]
private lemma uUnit012_zpow_val(m: ℤ): ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C)= mon C m 0:= by
  have hnat:∀k: ℕ, ((uUnit012 (C:= C) ^ k: (Laur2 C)ˣ): Laur2 C)= (mon C 1 0) ^ k:= fun k=>by
    induction k with
    | zero=>rfl
    | succ k ih=>rw[pow_succ, pow_succ, Units.val_mul, ih];rfl
  cases m with
  | ofNat n=>
    change ((uUnit012 (C:= C) ^ n: (Laur2 C)ˣ): Laur2 C)= mon C (n: ℤ) 0
    rw[hnat n, mon_pow];simp
  | negSucc n=>
    change (((uUnit012 (C:= C) ^ (n + 1))⁻¹: (Laur2 C)ˣ): Laur2 C)= mon C (-(n + 1: ℤ)) 0
    have hpos: ((uUnit012 (C:= C) ^ (n + 1): (Laur2 C)ˣ): Laur2 C)= mon C (n + 1: ℤ) 0:= by
      rw[hnat (n + 1), mon_pow];simp
    have hprod: ((uUnit012 (C:= C) ^ (n + 1): (Laur2 C)ˣ): Laur2 C) *
        (((uUnit012 (C:= C) ^ (n + 1))⁻¹: (Laur2 C)ˣ): Laur2 C)= 1:= by
      rw[←Units.val_mul, mul_inv_cancel];rfl
    rw[hpos] at hprod
    calc (((uUnit012 (C:= C) ^ (n + 1))⁻¹: (Laur2 C)ˣ): Laur2 C)
        = (mon C (-(n + 1: ℤ)) 0 * mon C (n + 1: ℤ) 0) *
            (((uUnit012 (C:= C) ^ (n + 1))⁻¹: (Laur2 C)ˣ): Laur2 C):= by
          rw[mon_mul];simp[mon_zero_zero]
      _= mon C (-(n + 1: ℤ)) 0 * (mon C (n + 1: ℤ) 0 *
            (((uUnit012 (C:= C) ^ (n + 1))⁻¹: (Laur2 C)ˣ): Laur2 C)):= mul_assoc _ _ _
      _= mon C (-(n + 1: ℤ)) 0:= by rw[hprod, mul_one]
def twistCoh(F: P2Coh.{u, v₁} C)(m: ℤ): P2Coh.{u, v₁} C where
  M0:= F.M0
  M1:= F.M1
  M2:= F.M2
  M01:= F.M01
  M02:= F.M02
  M12:= F.M12
  M012:= F.M012
  fin0:= F.fin0
  fin1:= F.fin1
  fin2:= F.fin2
  r0_01:= F.r0_01
  r1_01:=
    { toFun:= fun x=>((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • F.r1_01 x
      map_add':= fun x y=>by rw[map_add, smul_add]
      map_smul':= fun c x=>by
        change _ • F.r1_01 (c • x)= c • (_ • F.r1_01 x)
        rw[map_smul, smul_comm] }
  r0_02:= F.r0_02
  r2_02:=
    { toFun:= fun x=>((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • F.r2_02 x
      map_add':= fun x y=>by rw[map_add, smul_add]
      map_smul':= fun c x=>by
        change _ • F.r2_02 (c • x)= c • (_ • F.r2_02 x)
        rw[map_smul, smul_comm] }
  r1_12:= F.r1_12
  r2_12:=
    { toFun:= fun x=>((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • F.r2_12 x
      map_add':= fun x y=>by rw[map_add, smul_add]
      map_smul':= fun c x=>by
        change _ • F.r2_12 (c • x)= c • (_ • F.r2_12 x)
        rw[map_smul, smul_comm] }
  r01_012:= F.r01_012
  r02_012:= F.r02_012
  r12_012:=
    { toFun:= fun x=>((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • F.r12_012 x
      map_add':= fun x y=>by rw[map_add, smul_add]
      map_smul':= fun c x=>by
        change _ • F.r12_012 (c • x)= c • (_ • F.r12_012 x)
        rw[map_smul, smul_comm] }
  loc0_01:= F.loc0_01
  loc1_01:= isAwayLoc_smul_unit F.loc1_01 (uUnit01 (C:= C) ^ m)
  loc0_02:= F.loc0_02
  loc2_02:= isAwayLoc_smul_unit F.loc2_02 (vUnit02 (C:= C) ^ m)
  loc1_12:= F.loc1_12
  loc2_12:= isAwayLoc_smul_unit F.loc2_12 (vuUnit12 (C:= C) ^ m)
  loc01_012:= F.loc01_012
  loc02_012:= F.loc02_012
  loc12_012:= isAwayLoc_smul_unit F.loc12_012 (uUnit012 (C:= C) ^ m)
  comm0:= F.comm0
  comm1:= fun x=>by
    change F.r01_012 (((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • F.r1_01 x) =
      ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • F.r12_012 (F.r1_12 x)
    rw[F.loc01_012.map_smul, F.comm1]
    congr 1
    change ((uUnit01 (C:= C) ^ m: (A01 C)ˣ).1: Laur2 C)= ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C)
    rw[uUnit01_zpow_val, uUnit012_zpow_val]
  comm2:= fun x=>by
    change F.r02_012 (((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • F.r2_02 x) =
      ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) •
        F.r12_012 (((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • F.r2_12 x)
    rw[F.loc02_012.map_smul, F.loc12_012.map_smul, F.comm2, smul_smul]
    congr 1
    change ((vUnit02 (C:= C) ^ m: (A02 C)ˣ).1: Laur2 C) =
      ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) * ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ).1: Laur2 C)
    rw[vUnit02_zpow_val, uUnit012_zpow_val, vuUnit12_zpow_val, mon_mul]
    simp
def twistHom{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}(φ: P2Coh.Hom F G)(m: ℤ):
    P2Coh.Hom (twistCoh F m) (twistCoh G m) where
  f0:= φ.f0
  f1:= φ.f1
  f2:= φ.f2
  f01:= φ.f01
  f02:= φ.f02
  f12:= φ.f12
  f012:= φ.f012
  comm0_01:= φ.comm0_01
  comm1_01:= fun x=>by
    change φ.f01 (((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • F.r1_01 (x: F.M1)) =
      ((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • G.r1_01 (φ.f1 (x: F.M1))
    rw[map_smul];exact congr_arg _ (φ.comm1_01 (x: F.M1))
  comm0_02:= φ.comm0_02
  comm2_02:= fun x=>by
    change φ.f02 (((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • F.r2_02 (x: F.M2)) =
      ((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • G.r2_02 (φ.f2 (x: F.M2))
    rw[map_smul];exact congr_arg _ (φ.comm2_02 (x: F.M2))
  comm1_12:= φ.comm1_12
  comm2_12:= fun x=>by
    change φ.f12 (((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • F.r2_12 (x: F.M2)) =
      ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • G.r2_12 (φ.f2 (x: F.M2))
    rw[map_smul];exact congr_arg _ (φ.comm2_12 (x: F.M2))
  comm01_012:= φ.comm01_012
  comm02_012:= φ.comm02_012
  comm12_012:= fun x=>by
    change φ.f012 (((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • F.r12_012 (x: F.M12)) =
      ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • G.r12_012 (φ.f12 (x: F.M12))
    rw[map_smul];exact congr_arg _ (φ.comm12_012 (x: F.M12))
def twistSES{A: P2Coh.{u, v₁} C}{B: P2Coh.{u, v₂} C}{D: P2Coh.{u, v₃} C}
    (E: P2Coh.SES A B D)(m: ℤ):
    P2Coh.SES (twistCoh A m) (twistCoh B m) (twistCoh D m) where
  ι:= twistHom E.ι m
  π:= twistHom E.π m
  inj0:= E.inj0;inj1:= E.inj1;inj2:= E.inj2
  inj01:= E.inj01;inj02:= E.inj02;inj12:= E.inj12;inj012:= E.inj012
  surj0:= E.surj0;surj1:= E.surj1;surj2:= E.surj2
  surj01:= E.surj01;surj02:= E.surj02;surj12:= E.surj12;surj012:= E.surj012
  exact0:= E.exact0;exact1:= E.exact1;exact2:= E.exact2
  exact01:= E.exact01;exact02:= E.exact02;exact12:= E.exact12;exact012:= E.exact012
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
            change ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [uUnit01_zpow_val])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * x.1 = mon C 0 m * x.1
            rw [vUnit02_zpow_val])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C m 0 * (((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * x.1) = mon C 0 m * x.1
            rw [vuUnit12_zpow_val, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * x.1 = mon C m 0 * x.1
            rw [uUnit012_zpow_val] }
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
            change x.1 = ((uUnit01 (C := C) ^ m : (A01 C)ˣ).1 : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [uUnit01_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm0_02 := fun _ => rfl
          comm2_02 := fun x => Subtype.ext (by
            change x.1 = ((vUnit02 (C := C) ^ m : (A02 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [vUnit02_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero])
          comm1_12 := fun _ => rfl
          comm2_12 := fun x => Subtype.ext (by
            change mon C (-m) 0 * x.1 = ((vuUnit12 (C := C) ^ m : (A12 C)ˣ).1 : Laur2 C) * (mon C 0 (-m) * x.1)
            rw [vuUnit12_zpow_val, ← mul_assoc, mon_mul]; simp)
          comm01_012 := fun _ => rfl
          comm02_012 := fun _ => rfl
          comm12_012 := fun x => by
            change x.1 = ((uUnit012 (C := C) ^ m : (Laur2 C)ˣ) : Laur2 C) * (mon C (-m) 0 * x.1)
            rw [uUnit012_zpow_val, ← mul_assoc, mon_mul]; simp [mon_zero_zero] }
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
def twistCoh_finSumO_iso(n: ℕ)(k m: ℤ):
    P2CohIso (twistCoh (finSumO C n k) m) (finSumO C n (k + m)):=
  let e:= twistCoh_O_P2_iso (C:= C) k m
  { hom:=
      { f0:= { toFun:= fun x i=>e.hom.f0 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f1:= { toFun:= fun x i=>e.hom.f1 (x i),
                map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                map_smul':= fun r x=>funext fun i=>e.hom.f1.map_smul r (x i) }
        f2:= { toFun:= fun x i=>e.hom.f2 (x i),
                map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                map_smul':= fun r x=>funext fun i=>e.hom.f2.map_smul r (x i) }
        f01:= { toFun:= fun x i=>e.hom.f01 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f02:= { toFun:= fun x i=>e.hom.f02 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f12:= { toFun:= fun x i=>e.hom.f12 (x i),
                 map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                 map_smul':= fun r x=>funext fun i=>e.hom.f12.map_smul r (x i) }
        f012:= { toFun:= fun x i=>e.hom.f012 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        comm0_01:= fun _=>funext fun _=>e.hom.comm0_01 _
        comm1_01:= fun _=>funext fun _=>e.hom.comm1_01 _
        comm0_02:= fun _=>funext fun _=>e.hom.comm0_02 _
        comm2_02:= fun _=>funext fun _=>e.hom.comm2_02 _
        comm1_12:= fun _=>funext fun _=>e.hom.comm1_12 _
        comm2_12:= fun _=>funext fun _=>e.hom.comm2_12 _
        comm01_012:= fun _=>funext fun _=>e.hom.comm01_012 _
        comm02_012:= fun _=>funext fun _=>e.hom.comm02_012 _
        comm12_012:= fun _=>funext fun _=>e.hom.comm12_012 _ }
    inv:=
      { f0:= { toFun:= fun x i=>e.inv.f0 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f1:= { toFun:= fun x i=>e.inv.f1 (x i),
                map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                map_smul':= fun r x=>funext fun i=>e.inv.f1.map_smul r (x i) }
        f2:= { toFun:= fun x i=>e.inv.f2 (x i),
                map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                map_smul':= fun r x=>funext fun i=>e.inv.f2.map_smul r (x i) }
        f01:= { toFun:= fun x i=>e.inv.f01 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f02:= { toFun:= fun x i=>e.inv.f02 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        f12:= { toFun:= fun x i=>e.inv.f12 (x i),
                 map_add':= fun _ _=>funext fun _=>map_add _ _ _,
                 map_smul':= fun r x=>funext fun i=>e.inv.f12.map_smul r (x i) }
        f012:= { toFun:= fun x i=>e.inv.f012 (x i), map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
        comm0_01:= fun _=>funext fun _=>e.inv.comm0_01 _
        comm1_01:= fun _=>funext fun _=>e.inv.comm1_01 _
        comm0_02:= fun _=>funext fun _=>e.inv.comm0_02 _
        comm2_02:= fun _=>funext fun _=>e.inv.comm2_02 _
        comm1_12:= fun _=>funext fun _=>e.inv.comm1_12 _
        comm2_12:= fun _=>funext fun _=>e.inv.comm2_12 _
        comm01_012:= fun _=>funext fun _=>e.inv.comm01_012 _
        comm02_012:= fun _=>funext fun _=>e.inv.comm02_012 _
        comm12_012:= fun _=>funext fun _=>e.inv.comm12_012 _ }
    left0:= fun _=>funext fun _=>e.left0 _
    left1:= fun _=>funext fun _=>e.left1 _
    left2:= fun _=>funext fun _=>e.left2 _
    left01:= fun _=>funext fun _=>e.left01 _
    left02:= fun _=>funext fun _=>e.left02 _
    left12:= fun _=>funext fun _=>e.left12 _
    left012:= fun _=>funext fun _=>e.left012 _
    right0:= fun _=>funext fun _=>e.right0 _
    right1:= fun _=>funext fun _=>e.right1 _
    right2:= fun _=>funext fun _=>e.right2 _
    right01:= fun _=>funext fun _=>e.right01 _
    right02:= fun _=>funext fun _=>e.right02 _
    right12:= fun _=>funext fun _=>e.right12 _
    right012:= fun _=>funext fun _=>e.right012 _ }
theorem subsingleton_H2_O_P2(m: ℤ)(hm: -2≤ m): Subsingleton (P2Coh.H2 (O_P2 C m)):= by
  refine⟨fun q₁ q₂=> ?_⟩
  suffices h0:∀q: P2Coh.H2 (O_P2 C m), q= 0 by rw[h0 q₁, h0 q₂]
  intro q
  obtain⟨z, rfl⟩:= Submodule.Quotient.mk_surjective _ q
  rw[Submodule.Quotient.mk_eq_zero]
  let z': Laur2 C:= z
  let y01: (O_P2 C m).M01:= ⟨laurFilter (fun p=>0≤ p.2) z', fun p hp=>by
    have h:= Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
    split_ifs at h with hc;exact hc;exact absurd rfl h⟩
  let y02: (O_P2 C m).M02:= ⟨-(laurFilter (fun p=>p.2 < 0∧ 0≤ p.1) z'), fun p hp=>by
    have h:= Finsupp.mem_support_iff.mp hp
    rw[AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero, laurFilter_coeff] at h
    split_ifs at h with hc;exact hc.2;exact absurd rfl h⟩
  let y12: (O_P2 C m).M12:= ⟨laurFilter (fun p=>p.2 < 0∧ p.1 < 0∧ p.1 + p.2≤ m) z', fun p hp=>by
    have h:= Finsupp.mem_support_iff.mp hp;rw[laurFilter_coeff] at h
    split_ifs at h with hc;exact hc.2.2;exact absurd rfl h⟩
  refine⟨(y01, y02, y12), ?_⟩
  change (y12.1 - y02.1 + y01.1: Laur2 C)= z'
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro p
  change y12.1.coeff p - y02.1.coeff p + y01.1.coeff p= z'.coeff p
  simp only[y01, y02, y12, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, laurFilter_coeff]
  by_cases h2: 0≤ p.2
  · have h2':¬ (p.2 < 0):= by omega
    simp only[h2, h2', false_and, ↓reduceIte, neg_zero, sub_zero, zero_add]
  · have h2': p.2 < 0:= by omega
    by_cases h1: 0≤ p.1
    · have h1':¬ (p.1 < 0):= by omega
      simp only[h2, h2', h1, h1', and_self, false_and, and_false, ↓reduceIte, sub_neg_eq_add, zero_add, add_zero]
    · have h1': p.1 < 0:= by omega
      have h3: p.1 + p.2≤ m:= by omega
      simp only[h2, h2', h1, h1', h3, and_self, and_false, ↓reduceIte, neg_zero, sub_zero, add_zero]
lemma subsingleton_H1_finSumO(n: ℕ)(m: ℤ): Subsingleton (P2Coh.H1 (finSumO C n m)):=
  ⟨fun q₁ q₂=>by
    suffices h0:∀q: P2Coh.H1 (finSumO C n m), q= 0 by rw[h0 q₁, h0 q₂]
    intro q;obtain⟨y, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    rw[Submodule.Quotient.mk_eq_zero]
    let y01: Fin n→ (O_P2 C m).M01:= y.1.1
    let y02: Fin n→ (O_P2 C m).M02:= y.1.2.1
    let y12: Fin n→ (O_P2 C m).M12:= y.1.2.2
    have hcoord:∀i: Fin n, ∃x: P2Coh.C0 (O_P2 C m), P2Coh.d0 (O_P2 C m) x= (y01 i, y02 i, y12 i):= fun i=>by
      have hyi: P2Coh.d1 (O_P2 C m) (y01 i, y02 i, y12 i)= 0:=
        congr_fun (LinearMap.mem_ker.mp y.2: (fun j=>P2Coh.d1 (O_P2 C m) (y01 j, y02 j, y12 j))= 0) i
      have h0:= (subsingleton_H1_O_P2 (C:= C) m).elim
        (Submodule.Quotient.mk (p:= P2Coh.B1 (O_P2 C m)) ⟨(y01 i, y02 i, y12 i), hyi⟩) 0
      exact(Submodule.Quotient.mk_eq_zero _).mp h0
    choose xi hxi using hcoord
    refine⟨((fun i=>(xi i).1: (finSumO C n m).M0), (fun i=>(xi i).2.1: (finSumO C n m).M1),
      (fun i=>(xi i).2.2: (finSumO C n m).M2)), ?_⟩
    exact Prod.ext (funext fun i=>congr_arg Prod.fst (hxi i))
      (Prod.ext (funext fun i=>congr_arg (fun p=>p.2.1) (hxi i))
        (funext fun i=>congr_arg (fun p=>p.2.2) (hxi i)))⟩
lemma subsingleton_H2_finSumO(n: ℕ)(m: ℤ)(hm: -2≤ m):
    Subsingleton (P2Coh.H2 (finSumO C n m)):=
  ⟨fun q₁ q₂=>by
    suffices h0:∀q: P2Coh.H2 (finSumO C n m), q= 0 by rw[h0 q₁, h0 q₂]
    intro q;obtain⟨z, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    rw[Submodule.Quotient.mk_eq_zero]
    let get2: (finSumO C n m).C2→ (Fin n→ (O_P2 C m).C2):= id
    have hcoord:∀i: Fin n, ∃y: P2Coh.C1 (O_P2 C m), P2Coh.d1 (O_P2 C m) y= get2 z i:= fun i=>
      (Submodule.Quotient.mk_eq_zero _).mp ((subsingleton_H2_O_P2 (C:= C) m hm).elim
        (Submodule.Quotient.mk (get2 z i)) 0)
    choose yi hyi using hcoord
    exact⟨((fun i=>(yi i).1: (finSumO C n m).M01), (fun i=>(yi i).2.1: (finSumO C n m).M02),
      (fun i=>(yi i).2.2: (finSumO C n m).M12)), funext hyi⟩⟩
theorem exists_serre_vanishing_H2(F: P2Coh C):
    ∃m₀: ℤ, ∀m: ℤ, m₀≤ m→ Subsingleton (P2Coh.H2 (twistCoh F m)):= by
  obtain⟨n, k, φ, hφ⟩:= exists_surj_from_finSumO F
  let E:= P2Coh.sesOfSurj φ hφ
  refine⟨(k: ℤ) - 2, fun m hm=>⟨fun q₁ q₂=> ?_⟩⟩
  let Em:= twistSES E m
  have hsubO: Subsingleton (P2Coh.H2 (twistCoh (finSumO C n (-(k: ℤ))) m)):=
    (twistCoh_finSumO_iso (C:= C) n (-(k: ℤ)) m).H2_equiv.toEquiv.subsingleton_congr.mpr
      (subsingleton_H2_finSumO n (-(k: ℤ) + m) (by omega))
  obtain⟨a₁, rfl⟩:= P2Coh.H2_π_surj Em q₁
  obtain⟨a₂, rfl⟩:= P2Coh.H2_π_surj Em q₂
  rw[hsubO.elim a₁ a₂]
theorem exists_serre_vanishing_H1(F: P2Coh C):
    ∃m₀: ℤ, ∀m: ℤ, m₀≤ m→ Subsingleton (P2Coh.H1 (twistCoh F m)):= by
  obtain⟨n, k, φ, hφ⟩:= exists_surj_from_finSumO F
  let E:= P2Coh.sesOfSurj φ hφ
  obtain⟨m₁, hm₁⟩:= exists_serre_vanishing_H2 (P2Coh.kerCoh φ)
  refine⟨m₁, fun m hm=>⟨fun q₁ q₂=> ?_⟩⟩
  suffices h0:∀q: P2Coh.H1 (twistCoh F m), q= 0 by rw[h0 q₁, h0 q₂]
  intro q
  let Em:= twistSES E m
  have hsub2: Subsingleton (P2Coh.H2 (twistCoh (P2Coh.kerCoh φ) m)):= hm₁ m hm
  have hker: q∈ LinearMap.ker (P2Coh.delta1 Em):= by
    rw[LinearMap.mem_ker];exact hsub2.elim _ 0
  rw[P2Coh.exact_H1D Em] at hker
  obtain⟨b, rfl⟩:= hker
  have hsub1: Subsingleton (P2Coh.H1 (twistCoh (finSumO C n (-(k: ℤ))) m)):=
    (twistCoh_finSumO_iso (C:= C) n (-(k: ℤ)) m).H1_equiv.toEquiv.subsingleton_congr.mpr
      (subsingleton_H1_finSumO n (-(k: ℤ) + m))
  rw[hsub1.elim b 0, map_zero]
theorem exists_global_gen_charts(F: P2Coh C):
    ∃k₀: ℕ, ∀m: ℕ, k₀≤ m →
      ∃(N: ℕ) (s: Fin N→ P2Coh.H0 (twistCoh F (m: ℤ))),
        Submodule.span (A0 C) (Set.range fun i=>(s i).1.1)= ⊤ ∧
        Submodule.span (A1 C) (Set.range fun i=>(s i).1.2.1)= ⊤ ∧
        Submodule.span (A2 C) (Set.range fun i=>(s i).1.2.2)= ⊤ := by
  obtain⟨n, k, φ, hφ⟩:= exists_surj_from_finSumO F
  refine⟨k, fun m hm=> ?_⟩
  let d: ℤ:= -(k: ℤ) + (m: ℤ)
  have hd_nn: 0≤ d:= by dsimp only[d];omega
  let eIso:= twistCoh_finSumO_iso (C:= C) n (-(k: ℤ)) (m: ℤ)
  let φm:= twistHom φ (m: ℤ)

  let g0: P2Coh.H0 (O_P2 C d):=
    ⟨(⟨mon C 0 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨le_rfl, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, le_rfl⟩⟩,
      ⟨mon C 0 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g1: P2Coh.H0 (O_P2 C d):=
    ⟨(⟨mon C d 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨hd_nn, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, le_rfl⟩⟩,
      ⟨mon C d 0, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, hd_nn⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let g2: P2Coh.H0 (O_P2 C d):=
    ⟨(⟨mon C 0 d, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨le_rfl, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, hd_nn⟩⟩,
      ⟨mon C 0 d, fun p hp=>by
        have h:= Finset.mem_singleton.mp (Finsupp.support_single_subset hp);rw[h];exact⟨by omega, le_rfl⟩⟩),
     LinearMap.mem_ker.mpr (Prod.ext (sub_self _) (Prod.ext (sub_self _) (sub_self _)))⟩
  let singleH0: Fin n→ P2Coh.H0 (O_P2 C d)→ P2Coh.H0 (finSumO C n d):= fun i g=>
    ⟨((fun j=>if j= i then g.1.1 else 0),
      (fun j=>if j= i then g.1.2.1 else 0),
      (fun j=>if j= i then g.1.2.2 else 0)),
     LinearMap.mem_ker.mpr (Prod.ext
       (funext fun j=>by
         change (O_P2 C d).r1_01 (if j= i then g.1.2.1 else 0) -
           (O_P2 C d).r0_01 (if j= i then g.1.1 else 0)= 0
         split_ifs
         · exact congr_arg Prod.fst (LinearMap.mem_ker.mp g.2)
         · simp)
       (Prod.ext
         (funext fun j=>by
           change (O_P2 C d).r2_02 (if j= i then g.1.2.2 else 0) -
             (O_P2 C d).r0_02 (if j= i then g.1.1 else 0)= 0
           split_ifs
           · exact congr_arg (fun p=>p.2.1) (LinearMap.mem_ker.mp g.2)
           · simp)
         (funext fun j=>by
           change (O_P2 C d).r2_12 (if j= i then g.1.2.2 else 0) -
             (O_P2 C d).r1_12 (if j= i then g.1.2.1 else 0)= 0
           split_ifs
           · exact congr_arg (fun p=>p.2.2) (LinearMap.mem_ker.mp g.2)
           · simp)))⟩
  let pushSec: P2Coh.H0 (finSumO C n d)→ P2Coh.H0 (twistCoh F (m: ℤ)):= fun g=>
    P2Coh.H0_map φm (P2Coh.H0_map eIso.inv g)
  let s: Fin (n + n + n)→ P2Coh.H0 (twistCoh F (m: ℤ)):=
    Fin.addCases (Fin.addCases (fun i=>pushSec (singleH0 i g0)) (fun i=>pushSec (singleH0 i g1)))
      (fun i=>pushSec (singleH0 i g2))
  refine⟨n + n + n, s, ?_, ?_, ?_⟩
  · rw[eq_top_iff];intro y _
    obtain⟨x, rfl⟩:= hφ.s0 y
    let x':= eIso.hom.f0 x
    have hx_eq: x= eIso.inv.f0 x':= (eIso.left0 x).symm
    rw[hx_eq]
    have hx'_sum: x'= ∑i: Fin n, (⟨(x' i).1, (x' i).2⟩: A0 C) • (singleH0 i g0).1.1:= by
      have hT:∀(T: Finset (Fin n)) (j: Fin n),
          ((∑i∈ T, (⟨(x' i).1, (x' i).2⟩: A0 C) • (singleH0 i g0).1.1: (finSumO C n d).M0) j) =
            if j∈ T then x' j else 0:= fun T=>by
        induction T using Finset.induction_on with
        | empty=>intro j;simp;rfl
        | insert a s ha ih=>
          intro j
          rw[Finset.sum_insert ha]
          change ((⟨(x' a).1, (x' a).2⟩: A0 C) • (singleH0 a g0).1.1) j +
            (∑i∈ s, (⟨(x' i).1, (x' i).2⟩: A0 C) • (singleH0 i g0).1.1: (finSumO C n d).M0) j= _
          rw[ih j]
          by_cases hja: j= a
          · subst hja
            have hnot: j ∉ s:= ha
            simp only[Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change (⟨(x' j).1, (x' j).2⟩: A0 C) • (if j= j then g0.1.1 else 0)= x' j
            simp only[↓reduceIte]
            apply Subtype.ext;change (x' j).1 * mon C 0 0= (x' j).1;rw[mon_zero_zero, mul_one]
          · have h0: ((⟨(x' a).1, (x' a).2⟩: A0 C) • (singleH0 a g0).1.1) j= 0:= by
              change (⟨(x' a).1, (x' a).2⟩: A0 C) • (if j= a then g0.1.1 else 0)= 0
              simp only[hja, ↓reduceIte, smul_zero]
            rw[h0, zero_add];by_cases hjs: j∈ s<;>simp[hja, hjs]
      funext j;simpa using (hT Finset.univ j).symm
    change φm.f0 (eIso.inv.f0 x')∈ _
    rw[hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _=> ?_
    rw[map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact⟨Fin.castAdd n (Fin.castAdd n i), by
      dsimp only[s];rw[Fin.addCases_left, Fin.addCases_left];rfl⟩
  · rw[eq_top_iff];intro y _
    obtain⟨x, rfl⟩:= hφ.s1 y
    let x':= eIso.hom.f1 x
    have hx_eq: x= eIso.inv.f1 x':= (eIso.left1 x).symm
    rw[hx_eq]
    let c1: Fin n→ A1 C:= fun i=>⟨mon C (-d) 0 * (x' i).1, fun p hp=>by
      have h1:= Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
      have h2:= (x' i).2 _ (Finsupp.mem_support_iff.mpr h1);dsimp at h2;exact⟨by omega, by omega⟩⟩
    have hx'_sum: x'= ∑i: Fin n, c1 i • (singleH0 i g1).1.2.1:= by
      have hT:∀(T: Finset (Fin n)) (j: Fin n),
          ((∑i∈ T, c1 i • (singleH0 i g1).1.2.1: (finSumO C n d).M1) j) =
            if j∈ T then x' j else 0:= fun T=>by
        induction T using Finset.induction_on with
        | empty=>intro j;simp;rfl
        | insert a s ha ih=>
          intro j
          rw[Finset.sum_insert ha]
          change (c1 a • (singleH0 a g1).1.2.1) j +
            (∑i∈ s, c1 i • (singleH0 i g1).1.2.1: (finSumO C n d).M1) j= _
          rw[ih j]
          by_cases hja: j= a
          · subst hja
            have hnot: j ∉ s:= ha
            simp only[Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c1 j • (if j= j then g1.1.2.1 else 0)= x' j
            simp only[↓reduceIte]
            apply Subtype.ext;change (mon C (-d) 0 * (x' j).1) * mon C d 0= (x' j).1
            rw[mul_comm (mon C (-d) 0), mul_assoc, mon_mul];simp[mon_zero_zero]
          · have h0: (c1 a • (singleH0 a g1).1.2.1) j= 0:= by
              change c1 a • (if j= a then g1.1.2.1 else 0)= 0
              simp only[hja, ↓reduceIte, smul_zero]
            rw[h0, zero_add];by_cases hjs: j∈ s<;>simp[hja, hjs]
      funext j;simpa using (hT Finset.univ j).symm
    change φm.f1 (eIso.inv.f1 x')∈ _
    rw[hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _=> ?_
    rw[map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact⟨Fin.castAdd n (Fin.natAdd n i), by
      dsimp only[s];rw[Fin.addCases_left, Fin.addCases_right];rfl⟩
  · rw[eq_top_iff];intro y _
    obtain⟨x, rfl⟩:= hφ.s2 y
    let x':= eIso.hom.f2 x
    have hx_eq: x= eIso.inv.f2 x':= (eIso.left2 x).symm
    rw[hx_eq]
    let c2: Fin n→ A2 C:= fun i=>⟨mon C 0 (-d) * (x' i).1, fun p hp=>by
      have h1:= Finsupp.mem_support_iff.mp hp;rw[mul_mon_coeff] at h1
      have h2:= (x' i).2 _ (Finsupp.mem_support_iff.mpr h1);dsimp at h2;exact⟨by omega, by omega⟩⟩
    have hx'_sum: x'= ∑i: Fin n, c2 i • (singleH0 i g2).1.2.2:= by
      have hT:∀(T: Finset (Fin n)) (j: Fin n),
          ((∑i∈ T, c2 i • (singleH0 i g2).1.2.2: (finSumO C n d).M2) j) =
            if j∈ T then x' j else 0:= fun T=>by
        induction T using Finset.induction_on with
        | empty=>intro j;simp;rfl
        | insert a s ha ih=>
          intro j
          rw[Finset.sum_insert ha]
          change (c2 a • (singleH0 a g2).1.2.2) j +
            (∑i∈ s, c2 i • (singleH0 i g2).1.2.2: (finSumO C n d).M2) j= _
          rw[ih j]
          by_cases hja: j= a
          · subst hja
            have hnot: j ∉ s:= ha
            simp only[Finset.mem_insert_self, ↓reduceIte, hnot, add_zero]
            change c2 j • (if j= j then g2.1.2.2 else 0)= x' j
            simp only[↓reduceIte]
            apply Subtype.ext;change (mon C 0 (-d) * (x' j).1) * mon C 0 d= (x' j).1
            rw[mul_comm (mon C 0 (-d)), mul_assoc, mon_mul];simp[mon_zero_zero]
          · have h0: (c2 a • (singleH0 a g2).1.2.2) j= 0:= by
              change c2 a • (if j= a then g2.1.2.2 else 0)= 0
              simp only[hja, ↓reduceIte, smul_zero]
            rw[h0, zero_add];by_cases hjs: j∈ s<;>simp[hja, hjs]
      funext j;simpa using (hT Finset.univ j).symm
    change φm.f2 (eIso.inv.f2 x')∈ _
    rw[hx'_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _=> ?_
    rw[map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact⟨Fin.natAdd (n + n) i, by
      dsimp only[s];rw[Fin.addCases_right];rfl⟩
private def liftQHom(R: Type*)[CommRing R]
    {M₁ M₂ M₃ M₄: Type*} [AddCommGroup M₁][AddCommGroup M₂]
    [AddCommGroup M₃][AddCommGroup M₄][Module R M₁][Module R M₂][Module R M₃][Module R M₄]
    (a: M₁ →ₗ[R] M₂)(b: M₃ →ₗ[R] M₄)(c: M₂ →ₗ[R] M₄)
    (h:∀x, ∃y, c (a x)= b y): (M₂ ⧸ LinearMap.range a) →ₗ[R] (M₄ ⧸ LinearMap.range b):=
  Submodule.liftQ (LinearMap.range a) ((LinearMap.range b).mkQ.comp c) (by
    rintro _ ⟨x, rfl⟩
    rw[LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain⟨y, hy⟩:= h x;exact⟨y, hy.symm⟩)
private def cokerHomOfHom{F₁: P2Coh.{u, v₁} C}{G₁: P2Coh.{u, v₂} C}
    {F₂: P2Coh.{u, v₃} C}{G₂: P2Coh.{u, v₄} C}
    (i₁: P2Coh.Hom F₁ G₁)(i₂: P2Coh.Hom F₂ G₂)(g: P2Coh.Hom G₁ G₂)
    (h0:∀x, ∃y, g.f0 (i₁.f0 x)= i₂.f0 y)
    (h1:∀x, ∃y, g.f1 (i₁.f1 x)= i₂.f1 y)
    (h2:∀x, ∃y, g.f2 (i₁.f2 x)= i₂.f2 y)
    (h01:∀x, ∃y, g.f01 (i₁.f01 x)= i₂.f01 y)
    (h02:∀x, ∃y, g.f02 (i₁.f02 x)= i₂.f02 y)
    (h12:∀x, ∃y, g.f12 (i₁.f12 x)= i₂.f12 y)
    (h012:∀x, ∃y, g.f012 (i₁.f012 x)= i₂.f012 y):
    P2Coh.Hom (cokerCoh i₁) (cokerCoh i₂) where
  f0:= liftQHom (A0 C) i₁.f0 i₂.f0 g.f0 h0
  f1:= liftQHom (A1 C) i₁.f1 i₂.f1 g.f1 h1
  f2:= liftQHom (A2 C) i₁.f2 i₂.f2 g.f2 h2
  f01:= liftQHom (A01 C) i₁.f01 i₂.f01 g.f01 h01
  f02:= liftQHom (A02 C) i₁.f02 i₂.f02 g.f02 h02
  f12:= liftQHom (A12 C) i₁.f12 i₂.f12 g.f12 h12
  f012:= liftQHom (Laur2 C) i₁.f012 i₂.f012 g.f012 h012
  comm0_01:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f01)) (g.comm0_01 x)
  comm1_01:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f01)) (g.comm1_01 x)
  comm0_02:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f02)) (g.comm0_02 x)
  comm2_02:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f02)) (g.comm2_02 x)
  comm1_12:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f12)) (g.comm1_12 x)
  comm2_12:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f12)) (g.comm2_12 x)
  comm01_012:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f012)) (g.comm01_012 x)
  comm02_012:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f012)) (g.comm02_012 x)
  comm12_012:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f012)) (g.comm12_012 x)
private def cokerIsoOfIso{F₁: P2Coh.{u, v₁} C}{G₁: P2Coh.{u, v₂} C}
    {F₂: P2Coh.{u, v₃} C}{G₂: P2Coh.{u, v₄} C}
    (i₁: P2Coh.Hom F₁ G₁)(i₂: P2Coh.Hom F₂ G₂)(eG: P2CohIso G₁ G₂)
    (hF_fwd0:∀x, ∃y, eG.hom.f0 (i₁.f0 x)= i₂.f0 y)
    (hF_fwd1:∀x, ∃y, eG.hom.f1 (i₁.f1 x)= i₂.f1 y)
    (hF_fwd2:∀x, ∃y, eG.hom.f2 (i₁.f2 x)= i₂.f2 y)
    (hF_fwd01:∀x, ∃y, eG.hom.f01 (i₁.f01 x)= i₂.f01 y)
    (hF_fwd02:∀x, ∃y, eG.hom.f02 (i₁.f02 x)= i₂.f02 y)
    (hF_fwd12:∀x, ∃y, eG.hom.f12 (i₁.f12 x)= i₂.f12 y)
    (hF_fwd012:∀x, ∃y, eG.hom.f012 (i₁.f012 x)= i₂.f012 y)
    (hF_bwd0:∀x, ∃y, eG.inv.f0 (i₂.f0 x)= i₁.f0 y)
    (hF_bwd1:∀x, ∃y, eG.inv.f1 (i₂.f1 x)= i₁.f1 y)
    (hF_bwd2:∀x, ∃y, eG.inv.f2 (i₂.f2 x)= i₁.f2 y)
    (hF_bwd01:∀x, ∃y, eG.inv.f01 (i₂.f01 x)= i₁.f01 y)
    (hF_bwd02:∀x, ∃y, eG.inv.f02 (i₂.f02 x)= i₁.f02 y)
    (hF_bwd12:∀x, ∃y, eG.inv.f12 (i₂.f12 x)= i₁.f12 y)
    (hF_bwd012:∀x, ∃y, eG.inv.f012 (i₂.f012 x)= i₁.f012 y):
    P2CohIso (cokerCoh i₁) (cokerCoh i₂) where
  hom:= cokerHomOfHom i₁ i₂ eG.hom hF_fwd0 hF_fwd1 hF_fwd2 hF_fwd01 hF_fwd02 hF_fwd12 hF_fwd012
  inv:= cokerHomOfHom i₂ i₁ eG.inv hF_bwd0 hF_bwd1 hF_bwd2 hF_bwd01 hF_bwd02 hF_bwd12 hF_bwd012
  left0:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f0)) (eG.left0 x)
  left1:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f1)) (eG.left1 x)
  left2:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f2)) (eG.left2 x)
  left01:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f01)) (eG.left01 x)
  left02:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f02)) (eG.left02 x)
  left12:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f12)) (eG.left12 x)
  left012:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₁.f012)) (eG.left012 x)
  right0:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f0)) (eG.right0 x)
  right1:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f1)) (eG.right1 x)
  right2:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f2)) (eG.right2 x)
  right01:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f01)) (eG.right01 x)
  right02:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f02)) (eG.right02 x)
  right12:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f12)) (eG.right12 x)
  right012:= fun q=>by obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q;exact congr_arg (Submodule.Quotient.mk (p:= LinearMap.range i₂.f012)) (eG.right012 x)
private def twistCoh_cokerCoh_fwd{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}
    (i: P2Coh.Hom F G)(m: ℤ):
    P2Coh.Hom (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
  f0:= LinearMap.id;f1:= LinearMap.id;f2:= LinearMap.id
  f01:= LinearMap.id;f02:= LinearMap.id;f12:= LinearMap.id;f012:= LinearMap.id
  comm0_01:= fun _=>rfl
  comm1_01:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change ((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • (LinearMap.range i.f01).mkQ (G.r1_01 x) =
      (LinearMap.range i.f01).mkQ (((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • G.r1_01 x)
    rw[map_smul]
  comm0_02:= fun _=>rfl
  comm2_02:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change ((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • (LinearMap.range i.f02).mkQ (G.r2_02 x) =
      (LinearMap.range i.f02).mkQ (((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • G.r2_02 x)
    rw[map_smul]
  comm1_12:= fun _=>rfl
  comm2_12:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • (LinearMap.range i.f12).mkQ (G.r2_12 x) =
      (LinearMap.range i.f12).mkQ (((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • G.r2_12 x)
    rw[map_smul]
  comm01_012:= fun _=>rfl
  comm02_012:= fun _=>rfl
  comm12_012:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • (LinearMap.range i.f012).mkQ (G.r12_012 x) =
      (LinearMap.range i.f012).mkQ (((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • G.r12_012 x)
    rw[map_smul]
private def twistCoh_cokerCoh_bwd{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}
    (i: P2Coh.Hom F G)(m: ℤ):
    P2Coh.Hom (cokerCoh (twistHom i m)) (twistCoh (cokerCoh i) m) where
  f0:= LinearMap.id;f1:= LinearMap.id;f2:= LinearMap.id
  f01:= LinearMap.id;f02:= LinearMap.id;f12:= LinearMap.id;f012:= LinearMap.id
  comm0_01:= fun _=>rfl
  comm1_01:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f01).mkQ (((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • G.r1_01 x) =
      ((uUnit01 (C:= C) ^ m: (A01 C)ˣ): A01 C) • (LinearMap.range i.f01).mkQ (G.r1_01 x)
    rw[map_smul]
  comm0_02:= fun _=>rfl
  comm2_02:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f02).mkQ (((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • G.r2_02 x) =
      ((vUnit02 (C:= C) ^ m: (A02 C)ˣ): A02 C) • (LinearMap.range i.f02).mkQ (G.r2_02 x)
    rw[map_smul]
  comm1_12:= fun _=>rfl
  comm2_12:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f12).mkQ (((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • G.r2_12 x) =
      ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ): A12 C) • (LinearMap.range i.f12).mkQ (G.r2_12 x)
    rw[map_smul]
  comm01_012:= fun _=>rfl
  comm02_012:= fun _=>rfl
  comm12_012:= fun q=>by
    obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
    change (LinearMap.range i.f012).mkQ (((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • G.r12_012 x) =
      ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) • (LinearMap.range i.f012).mkQ (G.r12_012 x)
    rw[map_smul]
private def twistCoh_cokerCoh_iso{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}
    (i: P2Coh.Hom F G)(m: ℤ):
    P2CohIso (twistCoh (cokerCoh i) m) (cokerCoh (twistHom i m)) where
  hom:= twistCoh_cokerCoh_fwd i m
  inv:= twistCoh_cokerCoh_bwd i m
  left0:= fun _=>rfl;left1:= fun _=>rfl;left2:= fun _=>rfl
  left01:= fun _=>rfl;left02:= fun _=>rfl;left12:= fun _=>rfl;left012:= fun _=>rfl
  right0:= fun _=>rfl;right1:= fun _=>rfl;right2:= fun _=>rfl
  right01:= fun _=>rfl;right02:= fun _=>rfl;right12:= fun _=>rfl;right012:= fun _=>rfl
def P2CohIso.trans{F: P2Coh.{u, v₁} C}{G: P2Coh.{u, v₂} C}{H: P2Coh.{u, v₃} C}
    (e₁: P2CohIso F G)(e₂: P2CohIso G H): P2CohIso F H where
  hom:=
    { f0:= e₂.hom.f0.comp e₁.hom.f0, f1:= e₂.hom.f1.comp e₁.hom.f1, f2:= e₂.hom.f2.comp e₁.hom.f2
      f01:= e₂.hom.f01.comp e₁.hom.f01, f02:= e₂.hom.f02.comp e₁.hom.f02
      f12:= e₂.hom.f12.comp e₁.hom.f12, f012:= e₂.hom.f012.comp e₁.hom.f012
      comm0_01:= fun x=>by dsimp;rw[e₁.hom.comm0_01, e₂.hom.comm0_01]
      comm1_01:= fun x=>by dsimp;rw[e₁.hom.comm1_01, e₂.hom.comm1_01]
      comm0_02:= fun x=>by dsimp;rw[e₁.hom.comm0_02, e₂.hom.comm0_02]
      comm2_02:= fun x=>by dsimp;rw[e₁.hom.comm2_02, e₂.hom.comm2_02]
      comm1_12:= fun x=>by dsimp;rw[e₁.hom.comm1_12, e₂.hom.comm1_12]
      comm2_12:= fun x=>by dsimp;rw[e₁.hom.comm2_12, e₂.hom.comm2_12]
      comm01_012:= fun x=>by dsimp;rw[e₁.hom.comm01_012, e₂.hom.comm01_012]
      comm02_012:= fun x=>by dsimp;rw[e₁.hom.comm02_012, e₂.hom.comm02_012]
      comm12_012:= fun x=>by dsimp;rw[e₁.hom.comm12_012, e₂.hom.comm12_012] }
  inv:=
    { f0:= e₁.inv.f0.comp e₂.inv.f0, f1:= e₁.inv.f1.comp e₂.inv.f1, f2:= e₁.inv.f2.comp e₂.inv.f2
      f01:= e₁.inv.f01.comp e₂.inv.f01, f02:= e₁.inv.f02.comp e₂.inv.f02
      f12:= e₁.inv.f12.comp e₂.inv.f12, f012:= e₁.inv.f012.comp e₂.inv.f012
      comm0_01:= fun x=>by dsimp;rw[e₂.inv.comm0_01, e₁.inv.comm0_01]
      comm1_01:= fun x=>by dsimp;rw[e₂.inv.comm1_01, e₁.inv.comm1_01]
      comm0_02:= fun x=>by dsimp;rw[e₂.inv.comm0_02, e₁.inv.comm0_02]
      comm2_02:= fun x=>by dsimp;rw[e₂.inv.comm2_02, e₁.inv.comm2_02]
      comm1_12:= fun x=>by dsimp;rw[e₂.inv.comm1_12, e₁.inv.comm1_12]
      comm2_12:= fun x=>by dsimp;rw[e₂.inv.comm2_12, e₁.inv.comm2_12]
      comm01_012:= fun x=>by dsimp;rw[e₂.inv.comm01_012, e₁.inv.comm01_012]
      comm02_012:= fun x=>by dsimp;rw[e₂.inv.comm02_012, e₁.inv.comm02_012]
      comm12_012:= fun x=>by dsimp;rw[e₂.inv.comm12_012, e₁.inv.comm12_012] }
  left0:= fun x=>by dsimp;rw[e₂.left0, e₁.left0]
  left1:= fun x=>by dsimp;rw[e₂.left1, e₁.left1]
  left2:= fun x=>by dsimp;rw[e₂.left2, e₁.left2]
  left01:= fun x=>by dsimp;rw[e₂.left01, e₁.left01]
  left02:= fun x=>by dsimp;rw[e₂.left02, e₁.left02]
  left12:= fun x=>by dsimp;rw[e₂.left12, e₁.left12]
  left012:= fun x=>by dsimp;rw[e₂.left012, e₁.left012]
  right0:= fun y=>by dsimp;rw[e₁.right0, e₂.right0]
  right1:= fun y=>by dsimp;rw[e₁.right1, e₂.right1]
  right2:= fun y=>by dsimp;rw[e₁.right2, e₂.right2]
  right01:= fun y=>by dsimp;rw[e₁.right01, e₂.right01]
  right02:= fun y=>by dsimp;rw[e₁.right02, e₂.right02]
  right12:= fun y=>by dsimp;rw[e₁.right12, e₂.right12]
  right012:= fun y=>by dsimp;rw[e₁.right012, e₂.right012]
end P2CohTwist
section SurfaceSheafTwist
variable{C K: Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
omit [IsAlgClosed C] in
private lemma ordVal_zpow_S(S: SmoothProjSurface C K)(D: S.toProjModel.PrimeDiv)
    {x: K}(hx: x≠ 0)(m: ℤ): S.ordVal D (x ^ m)= m * S.ordVal D x:= by
  cases m with
  | ofNat n=>
    change S.ordVal D (x ^ (n: ℤ))= (n: ℤ) * S.ordVal D x
    rw[zpow_natCast, ordVal_pow S D hx n]
  | negSucc n=>
    rw[zpow_negSucc, ordVal_inv S D (x ^ (n + 1)), ordVal_pow S D hx (n + 1)]
    change -(((n + 1: ℕ): ℤ) * S.ordVal D x)= -(↑(n + 1): ℤ) * S.ordVal D x;ring
def mulIsoOSheaf{S: SmoothProjSurface C K}(π: P2Projection S)(E: S.Div)
    {g: K}(hg: g≠ 0):
    P2CohIso (OSheaf π (E + S.principalDiv g)) (OSheaf π E):= by
  have hfwd:∀{U: S.toProjModel.PrimeDiv→ Prop} {x: K},
      (x= 0∨ ∀D, U D→ -(E + S.principalDiv g) D≤ S.ordVal D x) →
      (g * x= 0∨ ∀D, U D→ -E D≤ S.ordVal D (g * x)):= fun {U x} hx=>by
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D hUD
      have h1:= hx.resolve_left hx0 D hUD
      rw[Finsupp.add_apply, S.principalDiv_apply hg] at h1
      rw[ordVal_mul S D hg hx0];omega
  have hbwd:∀{U: S.toProjModel.PrimeDiv→ Prop} {x: K},
      (x= 0∨ ∀D, U D→ -E D≤ S.ordVal D x) →
      (g⁻¹ * x= 0∨ ∀D, U D→ -(E + S.principalDiv g) D≤ S.ordVal D (g⁻¹ * x)):= fun {U x} hx=>by
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D hUD
      have h1:= hx.resolve_left hx0 D hUD
      rw[Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
      omega
  refine
    { hom:=
        { f0:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f1:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f2:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f01:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f02:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f12:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, hfwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g * x.1.val);ring)) }
          f012:= { toFun:= fun x=>⟨⟨g * x.1.val⟩, by
                      by_cases hx0: x.1.val= 0
                      · exact Or.inl (by rw[hx0, mul_zero])
                      · right;intro D h0 h1 h2
                        have h:= x.2.resolve_left hx0 D h0 h1 h2
                        rw[Finsupp.add_apply, S.principalDiv_apply hg] at h
                        rw[ordVal_mul S D hg hx0];omega⟩,
                    map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g * (laurEmbed π r * x.1.val)= laurEmbed π r * (g * x.1.val);ring)) }
          comm0_01:= fun _=>rfl, comm1_01:= fun _=>rfl, comm0_02:= fun _=>rfl
          comm2_02:= fun _=>rfl, comm1_12:= fun _=>rfl, comm2_12:= fun _=>rfl
          comm01_012:= fun _=>rfl, comm02_012:= fun _=>rfl, comm12_012:= fun _=>rfl }
      inv:=
        { f0:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f1:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f2:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f01:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f02:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f12:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, hbwd x.2⟩, map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (g⁻¹ * x.1.val);ring)) }
          f012:= { toFun:= fun x=>⟨⟨g⁻¹ * x.1.val⟩, by
                      by_cases hx0: x.1.val= 0
                      · exact Or.inl (by rw[hx0, mul_zero])
                      · right;intro D h0 h1 h2
                        have h:= x.2.resolve_left hx0 D h0 h1 h2
                        rw[Finsupp.add_apply, S.principalDiv_apply hg, ordVal_mul S D (inv_ne_zero hg) hx0, ordVal_inv S D g]
                        omega⟩,
                    map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                    map_smul':= fun r x=>Subtype.ext (KOver.ext (by change g⁻¹ * (laurEmbed π r * x.1.val)= laurEmbed π r * (g⁻¹ * x.1.val);ring)) }
          comm0_01:= fun _=>rfl, comm1_01:= fun _=>rfl, comm0_02:= fun _=>rfl
          comm2_02:= fun _=>rfl, comm1_12:= fun _=>rfl, comm2_12:= fun _=>rfl
          comm01_012:= fun _=>rfl, comm02_012:= fun _=>rfl, comm12_012:= fun _=>rfl }
      left0:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left1:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left2:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left01:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left02:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left12:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      left012:= fun _=>Subtype.ext (KOver.ext (inv_mul_cancel_left₀ hg _))
      right0:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right1:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right2:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right01:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right02:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right12:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _))
      right012:= fun _=>Subtype.ext (KOver.ext (mul_inv_cancel_left₀ hg _)) }
def mulIsoQSheaf{S: SmoothProjSurface C K}(π: P2Projection S)
    (C₀: S.toProjModel.PrimeDiv)(E: S.Div){g: K}(hg: g≠ 0):
    P2CohIso (QSheaf π C₀ (E + S.principalDiv g)) (QSheaf π C₀ E):= by
  have heq_sub: E + S.principalDiv g - Finsupp.single C₀ (1: ℤ) =
      E - Finsupp.single C₀ (1: ℤ) + S.principalDiv g:= by abel
  let eG:= mulIsoOSheaf π E hg
  let eF:= mulIsoOSheaf π (E - Finsupp.single C₀ (1: ℤ)) hg
  have hcast:∀{U: S.toProjModel.PrimeDiv→ Prop} {x: K},
      (x= 0∨ ∀D, U D→ -(E + S.principalDiv g - Finsupp.single C₀ (1: ℤ)) D≤ S.ordVal D x)↔
      (x= 0∨ ∀D, U D→ -(E - Finsupp.single C₀ (1: ℤ) + S.principalDiv g) D≤ S.ordVal D x):= by
    rw[heq_sub]
  exact cokerIsoOfIso (incDivHom π (E + S.principalDiv g) C₀) (incDivHom π E C₀) eG
    (fun x=>⟨eF.hom.f0 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f1 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f2 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f01 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f02 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f12 ⟨x.1, hcast.mp x.2⟩, rfl⟩)
    (fun x=>⟨eF.hom.f012 ⟨x.1, by rw[←heq_sub];exact x.2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f0 x).1, hcast.mpr (eF.inv.f0 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f1 x).1, hcast.mpr (eF.inv.f1 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f2 x).1, hcast.mpr (eF.inv.f2 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f01 x).1, hcast.mpr (eF.inv.f01 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f02 x).1, hcast.mpr (eF.inv.f02 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f12 x).1, hcast.mpr (eF.inv.f12 x).2⟩, rfl⟩)
    (fun x=>⟨⟨(eF.inv.f012 x).1, by rw[heq_sub];exact(eF.inv.f012 x).2⟩, rfl⟩)
def twistCoh_OSheaf_iso{S: SmoothProjSurface C K}(π: P2Projection S)(D: S.Div)(m: ℤ):
    P2CohIso (twistCoh (OSheaf π D) m) (OSheaf π (D + m • π.hyperplaneDiv 0)):= by
  have hH0_0:∀D': S.toProjModel.PrimeDiv, π.B 0≤ D'.1→ π.hyperplaneDiv 0 D'= 0:=
    fun D' h=>(π.hyperplaneDiv_eq_zero_iff 0 D').mpr h
  have hH0_1:∀D': S.toProjModel.PrimeDiv, π.B 1≤ D'.1→ π.hyperplaneDiv 0 D'= -S.ordVal D' π.u:= fun D' h=>by
    have h1:= congr_arg (fun div: S.Div=>div D') (π.hyperplaneDiv_eq_add_principalDiv 0 1)
    rw[Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 1 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 1) (π.y_ne0 0))] at h1
    change 0= π.hyperplaneDiv 0 D' + S.ordVal D' π.u at h1;omega
  have hH0_2:∀D': S.toProjModel.PrimeDiv, π.B 2≤ D'.1→ π.hyperplaneDiv 0 D'= -S.ordVal D' π.v:= fun D' h=>by
    have h1:= congr_arg (fun div: S.Div=>div D') (π.hyperplaneDiv_eq_add_principalDiv 0 2)
    rw[Finsupp.add_apply, (π.hyperplaneDiv_eq_zero_iff 2 D').mpr h,
      S.principalDiv_apply (div_ne_zero (π.y_ne0 2) (π.y_ne0 0))] at h1
    change 0= π.hyperplaneDiv 0 D' + S.ordVal D' π.v at h1;omega
  have hf0:∀{U: S.toProjModel.PrimeDiv→ Prop} (_hU:∀D', U D'→ π.B 0≤ D'.1) {x: K},
      (x= 0∨ ∀D', U D'→ -D D'≤ S.ordVal D' x)↔
      (x= 0∨ ∀D', U D'→ -(D + m • π.hyperplaneDiv 0) D'≤ S.ordVal D' x):= by
    intro U hU x
    constructor<;>refine fun h=>h.imp id fun hx D' hUD'=> ?_
    · rw[Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero]
      exact hx D' hUD'
    · have:= hx D' hUD'
      rwa[Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' (hU D' hUD'), smul_zero, add_zero] at this
  have hf1_fwd:∀{U: S.toProjModel.PrimeDiv→ Prop} (_hU:∀D', U D'→ π.B 1≤ D'.1) {x: K},
      (x= 0∨ ∀D', U D'→ -D D'≤ S.ordVal D' x) →
      (π.u ^ m * x= 0∨ ∀D', U D'→ -(D + m • π.hyperplaneDiv 0) D'≤ S.ordVal D' (π.u ^ m * x)):= by
    intro U hU x hx
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D' hUD'
      have h1:= hx.resolve_left hx0 D' hUD'
      rw[ordVal_mul S D' (zpow_ne_zero m π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')]
      linarith
  have hf1_bwd:∀{U: S.toProjModel.PrimeDiv→ Prop} (_hU:∀D', U D'→ π.B 1≤ D'.1) {x: K},
      (x= 0∨ ∀D', U D'→ -(D + m • π.hyperplaneDiv 0) D'≤ S.ordVal D' x) →
      (π.u ^ (-m) * x= 0∨ ∀D', U D'→ -D D'≤ S.ordVal D' (π.u ^ (-m) * x)):= by
    intro U hU x hx
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D' hUD'
      have h1:= hx.resolve_left hx0 D' hUD'
      rw[Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_1 D' (hU D' hUD')] at h1
      rw[ordVal_mul S D' (zpow_ne_zero (-m) π.u_ne0) hx0, ordVal_zpow_S S D' π.u_ne0 (-m)]
      linarith
  have hf2_fwd:∀{x: K},
      (x= 0∨ ∀D', π.B 2≤ D'.1→ -D D'≤ S.ordVal D' x) →
      (π.v ^ m * x= 0∨ ∀D', π.B 2≤ D'.1→ -(D + m • π.hyperplaneDiv 0) D'≤ S.ordVal D' (π.v ^ m * x)):= fun {x} hx=>by
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D' hUD'
      have h1:= hx.resolve_left hx0 D' hUD'
      rw[ordVal_mul S D' (zpow_ne_zero m π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 m,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD']
      linarith
  have hf2_bwd:∀{x: K},
      (x= 0∨ ∀D', π.B 2≤ D'.1→ -(D + m • π.hyperplaneDiv 0) D'≤ S.ordVal D' x) →
      (π.v ^ (-m) * x= 0∨ ∀D', π.B 2≤ D'.1→ -D D'≤ S.ordVal D' (π.v ^ (-m) * x)):= fun {x} hx=>by
    by_cases hx0: x= 0
    · exact Or.inl (by rw[hx0, mul_zero])
    · right;intro D' hUD'
      have h1:= hx.resolve_left hx0 D' hUD'
      rw[Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hH0_2 D' hUD'] at h1
      rw[ordVal_mul S D' (zpow_ne_zero (-m) π.v_ne0) hx0, ordVal_zpow_S S D' π.v_ne0 (-m)]
      linarith
  have hu_inv:∀z: K, π.u ^ (-m) * (π.u ^ m * z)= z:= fun z=>by
    rw[←mul_assoc, ←zpow_add₀ π.u_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hu_inv':∀z: K, π.u ^ m * (π.u ^ (-m) * z)= z:= fun z=>by
    rw[←mul_assoc, ←zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]
  have hv_inv:∀z: K, π.v ^ (-m) * (π.v ^ m * z)= z:= fun z=>by
    rw[←mul_assoc, ←zpow_add₀ π.v_ne0, neg_add_cancel, zpow_zero, one_mul]
  have hv_inv':∀z: K, π.v ^ m * (π.v ^ (-m) * z)= z:= fun z=>by
    rw[←mul_assoc, ←zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]
  have huv_eq: laurEmbed π (mon C (-m) m)= π.u ^ (-m) * π.v ^ m:= laurEmbed_mon π (-m) m
  refine
    { hom:=
        { f0:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h)).mp x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f1:= { toFun:= fun x=>⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h=>h) x.2⟩,
                  map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.u ^ m * x.1.val);ring)) }
          f2:= { toFun:= fun x=>⟨⟨π.v ^ m * x.1.val⟩, hf2_fwd x.2⟩,
                  map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.v ^ m * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.v ^ m * x.1.val);ring)) }
          f01:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h.1)).mp x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f02:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h.1)).mp x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f12:= { toFun:= fun x=>⟨⟨π.u ^ m * x.1.val⟩, hf1_fwd (fun _ h=>h.1) x.2⟩,
                   map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.u ^ m * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.u ^ m * x.1.val);ring)) }
          f012:= { toFun:= fun x=>⟨x.1, x.2.imp id fun h D' h0 h1 h2=>by
                      rw[Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero]
                      exact h D' h0 h1 h2⟩,
                    map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          comm0_01:= fun _=>rfl
          comm1_01:= fun x=>Subtype.ext (KOver.ext (by
            change laurEmbed π ((uUnit01 (C:= C) ^ m: (A01 C)ˣ).1: Laur2 C) * x.1.val= π.u ^ m * x.1.val
            rw[uUnit01_zpow_val, laurEmbed_mon, zpow_zero, mul_one]))
          comm0_02:= fun _=>rfl
          comm2_02:= fun x=>Subtype.ext (KOver.ext (by
            change laurEmbed π ((vUnit02 (C:= C) ^ m: (A02 C)ˣ).1: Laur2 C) * x.1.val= π.v ^ m * x.1.val
            rw[vUnit02_zpow_val, laurEmbed_mon, zpow_zero, one_mul]))
          comm1_12:= fun _=>rfl
          comm2_12:= fun x=>Subtype.ext (KOver.ext (by
            change π.u ^ m * (laurEmbed π ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ).1: Laur2 C) * x.1.val)= π.v ^ m * x.1.val
            rw[vuUnit12_zpow_val, huv_eq, ←mul_assoc, ←mul_assoc, ←zpow_add₀ π.u_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012:= fun _=>rfl
          comm02_012:= fun _=>rfl
          comm12_012:= fun x=>Subtype.ext (KOver.ext (by
            change laurEmbed π ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) * x.1.val= π.u ^ m * x.1.val
            rw[uUnit012_zpow_val, laurEmbed_mon, zpow_zero, mul_one])) }
      inv:=
        { f0:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h)).mpr x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f1:= { toFun:= fun x=>⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h=>h) x.2⟩,
                  map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.u ^ (-m) * x.1.val);ring)) }
          f2:= { toFun:= fun x=>⟨⟨π.v ^ (-m) * x.1.val⟩, hf2_bwd x.2⟩,
                  map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                  map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.v ^ (-m) * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.v ^ (-m) * x.1.val);ring)) }
          f01:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h.1)).mpr x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f02:= { toFun:= fun x=>⟨x.1, (hf0 (fun _ h=>h.1)).mpr x.2⟩, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          f12:= { toFun:= fun x=>⟨⟨π.u ^ (-m) * x.1.val⟩, hf1_bwd (fun _ h=>h.1) x.2⟩,
                   map_add':= fun _ _=>Subtype.ext (KOver.ext (mul_add _ _ _)),
                   map_smul':= fun r x=>Subtype.ext (KOver.ext (by change π.u ^ (-m) * (laurEmbed π r.1 * x.1.val)= laurEmbed π r.1 * (π.u ^ (-m) * x.1.val);ring)) }
          f012:= { toFun:= fun x=>⟨x.1, x.2.imp id fun h D' h0 h1 h2=>by
                      have h1':= h D' h0 h1 h2
                      rwa[Finsupp.add_apply, Finsupp.smul_apply, hH0_0 D' h0, smul_zero, add_zero] at h1'⟩,
                    map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
          comm0_01:= fun _=>rfl
          comm1_01:= fun x=>Subtype.ext (KOver.ext (by
            change x.1.val= laurEmbed π ((uUnit01 (C:= C) ^ m: (A01 C)ˣ).1: Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw[uUnit01_zpow_val, laurEmbed_mon, zpow_zero, mul_one, hu_inv']))
          comm0_02:= fun _=>rfl
          comm2_02:= fun x=>Subtype.ext (KOver.ext (by
            change x.1.val= laurEmbed π ((vUnit02 (C:= C) ^ m: (A02 C)ˣ).1: Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw[vUnit02_zpow_val, laurEmbed_mon, zpow_zero, one_mul, hv_inv']))
          comm1_12:= fun _=>rfl
          comm2_12:= fun x=>Subtype.ext (KOver.ext (by
            change π.u ^ (-m) * x.1.val= laurEmbed π ((vuUnit12 (C:= C) ^ m: (A12 C)ˣ).1: Laur2 C) * (π.v ^ (-m) * x.1.val)
            rw[vuUnit12_zpow_val, huv_eq, mul_assoc (π.u ^ (-m)), ←mul_assoc (π.v ^ m),
              ←zpow_add₀ π.v_ne0, add_neg_cancel, zpow_zero, one_mul]))
          comm01_012:= fun _=>rfl
          comm02_012:= fun _=>rfl
          comm12_012:= fun x=>Subtype.ext (KOver.ext (by
            change x.1.val= laurEmbed π ((uUnit012 (C:= C) ^ m: (Laur2 C)ˣ): Laur2 C) * (π.u ^ (-m) * x.1.val)
            rw[uUnit012_zpow_val, laurEmbed_mon, zpow_zero, mul_one, hu_inv'])) }
      left0:= fun _=>rfl
      left1:= fun _=>Subtype.ext (KOver.ext (hu_inv _))
      left2:= fun _=>Subtype.ext (KOver.ext (hv_inv _))
      left01:= fun _=>rfl
      left02:= fun _=>rfl
      left12:= fun _=>Subtype.ext (KOver.ext (hu_inv _))
      left012:= fun _=>rfl
      right0:= fun _=>rfl
      right1:= fun _=>Subtype.ext (KOver.ext (hu_inv' _))
      right2:= fun _=>Subtype.ext (KOver.ext (hv_inv' _))
      right01:= fun _=>rfl
      right02:= fun _=>rfl
      right12:= fun _=>Subtype.ext (KOver.ext (hu_inv' _))
      right012:= fun _=>rfl }
def twistCoh_QSheaf_iso{S: SmoothProjSurface C K}(π: P2Projection S)
    (C₀: S.toProjModel.PrimeDiv)(D: S.Div)(m: ℤ):
    P2CohIso (twistCoh (QSheaf π C₀ D) m) (QSheaf π C₀ (D + m • π.hyperplaneDiv 0)):= by
  have heq: D - Finsupp.single C₀ 1 + m • π.hyperplaneDiv 0 =
      D + m • π.hyperplaneDiv 0 - Finsupp.single C₀ 1:= by abel
  let eG:= twistCoh_OSheaf_iso π D m
  let eF:= twistCoh_OSheaf_iso π (D - Finsupp.single C₀ 1) m
  have h1: P2CohIso (twistCoh (QSheaf π C₀ D) m) (cokerCoh (twistHom (incDivHom π D C₀) m)):=
    twistCoh_cokerCoh_iso (incDivHom π D C₀) m
  have h2: P2CohIso (cokerCoh (twistHom (incDivHom π D C₀) m))
      (QSheaf π C₀ (D + m • π.hyperplaneDiv 0)):=
    cokerIsoOfIso (twistHom (incDivHom π D C₀) m) (incDivHom π (D + m • π.hyperplaneDiv 0) C₀) eG
      (fun x=>⟨⟨(eF.hom.f0 x).1, by rw[←heq];exact(eF.hom.f0 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f1 x).1, by rw[←heq];exact(eF.hom.f1 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f2 x).1, by rw[←heq];exact(eF.hom.f2 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f01 x).1, by rw[←heq];exact(eF.hom.f01 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f02 x).1, by rw[←heq];exact(eF.hom.f02 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f12 x).1, by rw[←heq];exact(eF.hom.f12 x).2⟩, rfl⟩)
      (fun x=>⟨⟨(eF.hom.f012 x).1, by rw[←heq];exact(eF.hom.f012 x).2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f0 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f1 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f2 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f01 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f02 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f12 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
      (fun x=>⟨eF.inv.f012 ⟨x.1, by rw[heq];exact x.2⟩, rfl⟩)
  exact h1.trans h2
theorem exists_serre_vanishing_OSheaf{S: SmoothProjSurface C K}(π: P2Projection S)(D: S.Div):
    ∃m₀: ℕ, ∀m: ℕ, m₀≤ m →
      Subsingleton (P2Coh.H1 (OSheaf π (D + (m: ℤ) • π.hyperplaneDiv 0))) ∧
      Subsingleton (P2Coh.H2 (OSheaf π (D + (m: ℤ) • π.hyperplaneDiv 0))):= by
  obtain⟨m₁, hm₁⟩:= exists_serre_vanishing_H1 (OSheaf π D)
  obtain⟨m₂, hm₂⟩:= exists_serre_vanishing_H2 (OSheaf π D)
  refine⟨(max m₁ m₂).toNat, fun m hm=> ?_⟩
  have hmZ1: m₁≤ (m: ℤ):= le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2: m₂≤ (m: ℤ):= le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e:= twistCoh_OSheaf_iso π D (m: ℤ)
  exact⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m: ℤ) hmZ1),
    e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m: ℤ) hmZ2)⟩
theorem exists_serre_vanishing_QSheaf{S: SmoothProjSurface C K}(π: P2Projection S)
    (C₀: S.toProjModel.PrimeDiv)(D: S.Div):
    ∃m₀: ℕ, ∀m: ℕ, m₀≤ m →
      Subsingleton (P2Coh.H1 (QSheaf π C₀ (D + (m: ℤ) • π.hyperplaneDiv 0))) ∧
      Subsingleton (P2Coh.H2 (QSheaf π C₀ (D + (m: ℤ) • π.hyperplaneDiv 0))):= by
  obtain⟨m₁, hm₁⟩:= exists_serre_vanishing_H1 (QSheaf π C₀ D)
  obtain⟨m₂, hm₂⟩:= exists_serre_vanishing_H2 (QSheaf π C₀ D)
  refine⟨(max m₁ m₂).toNat, fun m hm=> ?_⟩
  have hmZ1: m₁≤ (m: ℤ):= le_trans (le_max_left m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  have hmZ2: m₂≤ (m: ℤ):= le_trans (le_max_right m₁ m₂) (le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hm))
  let e:= twistCoh_QSheaf_iso π C₀ D (m: ℤ)
  exact⟨e.H1_equiv.toEquiv.subsingleton_congr.mp (hm₁ (m: ℤ) hmZ1),
    e.H2_equiv.toEquiv.subsingleton_congr.mp (hm₂ (m: ℤ) hmZ2)⟩
theorem exists_global_gen_divSpace{S: SmoothProjSurface C K}(π: P2Projection S)(D: S.Div):
    ∃k₀: ℕ, ∀m: ℕ, k₀≤ m →
      ∃(N: ℕ) (t: Fin N→ divSpace S (D + (m: ℤ) • π.hyperplaneDiv 0)),
        ∀(a: Fin 3) (x: K), chartSectPred π a (D + (m: ℤ) • π.hyperplaneDiv 0) x →
          ∃c: Fin N→ π.P a, x= ∑i, (c i).1 * (t i).1:= by
  obtain⟨k₀, hk₀⟩:= exists_global_gen_charts (OSheaf π D)
  refine⟨k₀, fun m hm=> ?_⟩
  obtain⟨N, s, hspan0, hspan1, hspan2⟩:= hk₀ m hm
  let E:= D + (m: ℤ) • π.hyperplaneDiv 0
  let e:= twistCoh_OSheaf_iso π D (m: ℤ)
  let sE: Fin N→ P2Coh.H0 (OSheaf π E):= fun i=>e.H0_equiv (s i)
  let t: Fin N→ divSpace S E:= fun i=>H0_OSheaf_equiv_divSpace π E (sE i)
  have ht_chart0:∀i, ((sE i).1.1).1.val= (t i).1:= fun _=>rfl
  have ht_chart1:∀i, ((sE i).1.2.1).1.val= (t i).1:= fun i=>by
    have hker:= LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z: (OSheaf π E).M01=>z.1.val) (congr_arg Prod.fst hker))
  have ht_chart2:∀i, ((sE i).1.2.2).1.val= (t i).1:= fun i=>by
    have hker:= LinearMap.mem_ker.mp (sE i).2
    exact sub_eq_zero.mp (congr_arg (fun z: (OSheaf π E).M02=>z.1.val) (congr_arg (fun p=>p.2.1) hker))
  refine⟨N, t, fun a x hx=> ?_⟩
  fin_cases a
  · let y: (OSheaf π E).M0:= ⟨⟨x⟩, hx⟩
    have hy_mem: e.inv.f0 y∈ Submodule.span (A0 C) (Set.range fun i=>(s i).1.1):= by rw[hspan0];trivial
    rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain⟨c, hc⟩:= hy_mem
    refine⟨fun i=>equivP0 π (c i), ?_⟩
    have hEq:= congr_arg (fun z: (OSheaf π E).M0=>z.1.val) (by
      calc y= e.hom.f0 (e.inv.f0 y):= (e.right0 y).symm
        _= e.hom.f0 (∑i: Fin N, c i • (s i).1.1):= by
            rw[←hc, Finsupp.sum_fintype c (fun i a=>a • (s i).1.1) (fun _=>zero_smul _ _)]
        _= ∑i: Fin N, c i • (sE i).1.1:= by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
    change x= _ at hEq
    rw[hEq]
    have hval_sum:∀T: Finset (Fin N),
        ((∑i∈ T, c i • (sE i).1.1: (OSheaf π E).M0)).1.val =
          ∑i∈ T, (equivP0 π (c i)).1 * (t i).1:= fun T=>by
      induction T using Finset.induction_on with
      | empty=>simp;rfl
      | insert i T hi ih=>
        rw[Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.1).1.val + (∑j∈ T, c j • (sE j).1.1: (OSheaf π E).M0).1.val= _
        rw[ih];congr 1
    exact hval_sum Finset.univ
  · let y: (OSheaf π E).M1:= ⟨⟨x⟩, hx⟩
    have hy_mem: e.inv.f1 y∈ Submodule.span (A1 C) (Set.range fun i=>(s i).1.2.1):= by rw[hspan1];trivial
    rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain⟨c, hc⟩:= hy_mem
    refine⟨fun i=>equivP1 π (c i), ?_⟩
    have hEq:= congr_arg (fun z: (OSheaf π E).M1=>z.1.val) (by
      calc y= e.hom.f1 (e.inv.f1 y):= (e.right1 y).symm
        _= e.hom.f1 (∑i: Fin N, c i • (s i).1.2.1):= by
            rw[←hc, Finsupp.sum_fintype c (fun i a=>a • (s i).1.2.1) (fun _=>zero_smul _ _)]
        _= ∑i: Fin N, c i • (sE i).1.2.1:= by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
    change x= _ at hEq
    rw[hEq]
    have hval_sum:∀T: Finset (Fin N),
        ((∑i∈ T, c i • (sE i).1.2.1: (OSheaf π E).M1)).1.val =
          ∑i∈ T, (equivP1 π (c i)).1 * (t i).1:= fun T=>by
      induction T using Finset.induction_on with
      | empty=>simp;rfl
      | insert i T hi ih=>
        rw[Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.1).1.val + (∑j∈ T, c j • (sE j).1.2.1: (OSheaf π E).M1).1.val= _
        rw[ih];congr 1
        change laurEmbed π (c i).1 * ((sE i).1.2.1).1.val= (equivP1 π (c i)).1 * (t i).1
        rw[ht_chart1];rfl
    exact hval_sum Finset.univ
  · let y: (OSheaf π E).M2:= ⟨⟨x⟩, hx⟩
    have hy_mem: e.inv.f2 y∈ Submodule.span (A2 C) (Set.range fun i=>(s i).1.2.2):= by rw[hspan2];trivial
    rw[Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
    obtain⟨c, hc⟩:= hy_mem
    refine⟨fun i=>equivP2 π (c i), ?_⟩
    have hEq:= congr_arg (fun z: (OSheaf π E).M2=>z.1.val) (by
      calc y= e.hom.f2 (e.inv.f2 y):= (e.right2 y).symm
        _= e.hom.f2 (∑i: Fin N, c i • (s i).1.2.2):= by
            rw[←hc, Finsupp.sum_fintype c (fun i a=>a • (s i).1.2.2) (fun _=>zero_smul _ _)]
        _= ∑i: Fin N, c i • (sE i).1.2.2:= by rw[map_sum];exact Finset.sum_congr rfl fun i _=>map_smul _ _ _)
    change x= _ at hEq
    rw[hEq]
    have hval_sum:∀T: Finset (Fin N),
        ((∑i∈ T, c i • (sE i).1.2.2: (OSheaf π E).M2)).1.val =
          ∑i∈ T, (equivP2 π (c i)).1 * (t i).1:= fun T=>by
      induction T using Finset.induction_on with
      | empty=>simp;rfl
      | insert i T hi ih=>
        rw[Finset.sum_insert hi, Finset.sum_insert hi]
        change (c i • (sE i).1.2.2).1.val + (∑j∈ T, c j • (sE j).1.2.2: (OSheaf π E).M2).1.val= _
        rw[ih];congr 1
        change laurEmbed π (c i).1 * ((sE i).1.2.2).1.val= (equivP2 π (c i)).1 * (t i).1
        rw[ht_chart2];rfl
    exact hval_sum Finset.univ
end SurfaceSheafTwist
section SmoothCurveQSheaf
variable{C K: Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
def restrictDiv(S: SmoothProjSurface C K)(E: S.toProjModel.PrimeDiv)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (D: S.Div): CurveRR7000.Divisor C (IsLocalRing.ResidueField E.1):=
  ∑D'∈ D.support,
    if h: D'= E then 0
    else ∑P∈ (finite_common_closedPt S h).toFinset.attach,
      Finsupp.single (e ⟨P.1, ((finite_common_closedPt S h).mem_toFinset.mp P.2).2⟩)
        (D D' * (localInter S P.1 D' E: ℤ))
lemma restrictDiv_apply(S: SmoothProjSurface C K)(E: S.toProjModel.PrimeDiv)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    {D: S.Div}(hnotE: E ∉ D.support)(P: { P: S.toProjModel.ClosedPt // P.onDiv E }):
    restrictDiv S E e D (e P)= ∑D'∈ D.support, D D' * (localInter S P.1 D' E: ℤ):= by
  unfold restrictDiv
  change (Finsupp.applyAddHom (e P)) _= _
  rw[map_sum]
  refine Finset.sum_congr rfl fun D' hD'=> ?_
  have hne: D'≠ E:= fun hEq=>hnotE (hEq ▸ hD')
  rw[dite_eq_right hne, map_sum]
  by_cases hPD': P.1.onDiv D'
  · have hPmem: P.1∈ (finite_common_closedPt S hne).toFinset:=
      (finite_common_closedPt S hne).mem_toFinset.mpr ⟨hPD', P.2⟩
    rw[Finset.sum_eq_single ⟨P.1, hPmem⟩
      (fun Q _ hQne=>by
        change Finsupp.single (e ⟨Q.1, _⟩) _ (e P)= 0
        rw[Finsupp.single_eq_of_ne]
        intro hEq
        have hQeq: Q.1= P.1:= congr_arg (fun z: { x: S.toProjModel.ClosedPt // x.onDiv E }=>z.1) (e.injective hEq).symm
        exact hQne (Subtype.ext hQeq))
      (fun h=>absurd (Finset.mem_attach _ _) h)]
    change Finsupp.single (e P) (D D' * (localInter S P.1 D' E: ℤ)) (e P)= _
    rw[Finsupp.single_eq_same]
  · rw[localInter_eq_zero_of_not_onDiv_left S P.1 hPD' E, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun Q _=> ?_
    change Finsupp.single (e ⟨Q.1, _⟩) _ (e P)= 0
    rw[Finsupp.single_eq_of_ne]
    intro hEq
    have hQeq: Q.1= P.1:= congr_arg Subtype.val (e.injective hEq).symm
    exact hPD' (hQeq ▸ ((finite_common_closedPt S hne).mem_toFinset.mp Q.2).1)
private lemma deg_finset_sum(F L: Type*)[Field F][Field L]
    [Algebra (RatFunc F) L][Algebra F L][IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
    {ι: Type*}(s: Finset ι)(f: ι→ CurveRR7000.Divisor F L):
    CurveRR7000.Divisor.deg F L (∑i∈ s, f i)= ∑i∈ s, CurveRR7000.Divisor.deg F L (f i):= by
  induction s using Finset.induction_on with
  | empty=>
    rw[Finset.sum_empty, Finset.sum_empty]
    exact CurveRR7000.Divisor.deg_zero F L
  | insert a s ha ih=>
    rw[Finset.sum_insert ha, Finset.sum_insert ha, CurveRR7000.Divisor.deg_add, ih]
private lemma place_ord_zpow(F L: Type*)[Field F][Field L]
    [Algebra (RatFunc F) L][Algebra F L][IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L][IsScalarTower F[X] (RatFunc F) L][IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L][Algebra.IsSeparable (RatFunc F) L]
    (v: CurveRR7000.Place F L){x: L}(hx: x≠ 0)(k: ℤ):
    CurveRR7000.Place.ord F L v (x ^ k)= k * CurveRR7000.Place.ord F L v x:= by
  have hnat:∀n: ℕ, CurveRR7000.Place.ord F L v (x ^ n)= (n: ℤ) * CurveRR7000.Place.ord F L v x:= fun n=>by
    induction n with
    | zero=>rw[pow_zero, CurveRR7000.Place.ord_one];simp
    | succ m ih=>
      rw[pow_succ, CurveRR7000.Place.ord_mul F L v (pow_ne_zero m hx) hx, ih]
      push_cast;ring
  cases k with
  | ofNat n=>
    change CurveRR7000.Place.ord F L v (x ^ (n: ℤ))= (n: ℤ) * CurveRR7000.Place.ord F L v x
    rw[zpow_natCast, hnat n]
  | negSucc n=>
    rw[zpow_negSucc, CurveRR7000.Place.ord_inv F L v (pow_ne_zero (n + 1) hx), hnat (n + 1)]
    change -(((n + 1: ℕ): ℤ) * CurveRR7000.Place.ord F L v x)= -(↑(n + 1): ℤ) * CurveRR7000.Place.ord F L v x;ring
lemma deg_restrictDiv(S: SmoothProjSurface C K)(E: S.toProjModel.PrimeDiv)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    {D: S.Div}(hnotE: E ∉ D.support):
    CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D) =
      inter S D (Finsupp.single E 1):= by
  unfold restrictDiv
  rw[deg_finset_sum C (IsLocalRing.ResidueField E.1)]
  have hRHS: inter S D (Finsupp.single E 1)= ∑D'∈ D.support, D D' * (primeInterDistinct S D' E: ℤ):= by
    conv_lhs=>rw[←Finsupp.sum_single D]
    rw[Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun D' hD'=> ?_
    have hne: D'≠ E:= fun hEq=>hnotE (hEq ▸ hD')
    rw[show Finsupp.single D' (D D')= D D' • Finsupp.single D' (1: ℤ) from by
      rw[Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_single_single S D' E, primeInter_of_ne S hne];ring
  rw[hRHS]
  refine Finset.sum_congr rfl fun D' hD'=> ?_
  have hne: D'≠ E:= fun hEq=>hnotE (hEq ▸ hD')
  rw[dite_eq_right hne, deg_finset_sum C (IsLocalRing.ResidueField E.1)]
  have hsum_att: (∑P∈ (finite_common_closedPt S hne).toFinset.attach,
      CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (Finsupp.single (e ⟨P.1, ((finite_common_closedPt S hne).mem_toFinset.mp P.2).2⟩)
          (D D' * (localInter S P.1 D' E: ℤ)))) =
      ∑P∈ (finite_common_closedPt S hne).toFinset, D D' * (localInter S P D' E: ℤ):= by
    rw[←Finset.sum_attach (finite_common_closedPt S hne).toFinset]
    refine Finset.sum_congr rfl fun P _=> ?_
    rw[CurveRR7000.Divisor.deg_single,
      CurveRR7000.Place.deg_eq_one_of_isAlgClosed C (IsLocalRing.ResidueField E.1), Nat.cast_one, mul_one]
  rw[hsum_att, ←Finset.mul_sum, ←Nat.cast_sum]
  congr 1;unfold primeInterDistinct;rw[dite_eq_right hne]
omit [IsAlgClosed C] in
private lemma ordVal_pos_iff_res_zero(S: SmoothProjSurface C K)(E: S.toProjModel.PrimeDiv)
    {x: K}(hx: x≠ 0):
    0 < S.ordVal E x↔ ∃h: x∈ E.1, IsLocalRing.residue E.1 ⟨x, h⟩= 0:= by
  constructor
  · intro hpos
    have h:= (dvrOrd_pos_iff E.1 hx).mp hpos
    exact⟨h.1, Ideal.Quotient.eq_zero_iff_mem.mpr h.2⟩
  · rintro ⟨hm, hres⟩
    exact(dvrOrd_pos_iff E.1 hx).mpr ⟨hm, Ideal.Quotient.eq_zero_iff_mem.mp hres⟩
private lemma smooth_localDivEq_unit_ord(S: SmoothProjSurface C K)(E: S.toProjModel.PrimeDiv)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len:∀(P: { P: S.toProjModel.ClosedPt // P.onDiv E })(a: P.1.1),
      a≠ 0→ S.ordVal E a.1= 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E): ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D: S.Div}(hnotE: E ∉ D.support)
    (P: { P: S.toProjModel.ClosedPt // P.onDiv E }):
    ∃hmem: localDivEq S P.1 D∈ E.1,
      IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩≠ 0 ∧
      CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
        (IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩)= -restrictDiv S E e D (e P):= by
  have hDE0: D E= 0:= Finsupp.notMem_support_iff.mp hnotE
  have hld0:= localDivEq_ne_zero S P.1 D
  have hordE0: S.ordVal E (localDivEq S P.1 D)= 0:= by rw[ordVal_localDivEq S P.1 D E P.2, hDE0, neg_zero]
  have hmem: localDivEq S P.1 D∈ E.1:= (ordVal_nonneg_iff S E hld0).mp hordE0.ge
  have hne: IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hmem⟩≠ 0:= fun h0=>by
    have hpos: 0 < S.ordVal E (localDivEq S P.1 D):=
      (ordVal_pos_iff_res_zero S E hld0).mpr ⟨hmem, h0⟩
    omega
  refine⟨hmem, hne, ?_⟩
  rw[restrictDiv_apply S E e hnotE P]
  have hprod_ord:∀T: Finset S.toProjModel.PrimeDiv, E ∉ T →
      ∃(hm: (∏D'∈ T, (localEq S P.1 D').1 ^ (-D D'))∈ E.1),
        IsLocalRing.residue E.1 ⟨∏D'∈ T, (localEq S P.1 D').1 ^ (-D D'), hm⟩≠ 0 ∧
        CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨∏D'∈ T, (localEq S P.1 D').1 ^ (-D D'), hm⟩) =
          ∑D'∈ T, (-D D') * (localInter S P.1 D' E: ℤ):= fun T=>by
    induction T using Finset.induction_on with
    | empty=>
      intro _
      refine⟨E.1.one_mem, by change IsLocalRing.residue E.1 1≠ 0;rw[map_one];exact one_ne_zero, ?_⟩
      simp only[Finset.prod_empty, Finset.sum_empty]
      exact CurveRR7000.Place.ord_one C (IsLocalRing.ResidueField E.1) (e P)
    | insert D' T hD'T ih=>
      intro hEn
      have hD'E: D'≠ E:= fun hEq=>hEn (hEq ▸ Finset.mem_insert_self _ _)
      obtain⟨hmT, hresT, hordT⟩:= ih (fun h=>hEn (Finset.mem_insert_of_mem h))
      have hloc_ord0: S.ordVal E (localEq S P.1 D').1= 0:= ordVal_localEq_ne S P.1 P.2 hD'E
      have hloc_ne0:= localEq_val_ne_zero S P.1 D'
      have hpow_ne0: (localEq S P.1 D').1 ^ (-D D')≠ 0:= zpow_ne_zero _ hloc_ne0
      have hpow_ord0: S.ordVal E ((localEq S P.1 D').1 ^ (-D D'))= 0:= by
        rw[ordVal_zpow_S S E hloc_ne0 (-D D'), hloc_ord0, mul_zero]
      have hmPow: (localEq S P.1 D').1 ^ (-D D')∈ E.1:= (ordVal_nonneg_iff S E hpow_ne0).mp hpow_ord0.ge
      have hresLoc_ne0: IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩≠ 0:= fun h0=>by
        have hpos:= (ordVal_pos_iff_res_zero S E hloc_ne0).mpr ⟨P.2 (localEq S P.1 D').2, h0⟩
        omega
      have hresPow_gen:∀(k: ℤ) (hk: (localEq S P.1 D').1 ^ k∈ E.1),
          IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ k, hk⟩ =
            (IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ k:= fun k=>by
        cases k with
        | ofNat n=>
          intro hk
          have heq: (⟨(localEq S P.1 D').1 ^ (Int.ofNat n), hk⟩: E.1) =
              ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩ ^ n:=
            Subtype.ext (by change (localEq S P.1 D').1 ^ (n: ℤ)= _;rw[zpow_natCast, Subalgebra.coe_pow])
          rw[heq, map_pow]
          exact(zpow_natCast _ n).symm
        | negSucc n=>
          intro hk
          rw[show(IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ Int.negSucc n =
              ((IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩) ^ (n + 1))⁻¹ from
            zpow_negSucc _ n]
          apply mul_right_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0)
          rw[inv_mul_cancel₀ (pow_ne_zero (n + 1) hresLoc_ne0), ←map_pow, ←map_mul]
          have h1: (⟨(localEq S P.1 D').1 ^ Int.negSucc n, hk⟩: E.1) *
              ⟨(localEq S P.1 D').1, P.2 (localEq S P.1 D').2⟩ ^ (n + 1)= 1:= by
            apply Subtype.ext;change (localEq S P.1 D').1 ^ Int.negSucc n * (localEq S P.1 D').1 ^ (n + 1)= 1
            rw[zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hloc_ne0)]
          rw[h1, map_one]
      have hresPow_eq:= hresPow_gen (-D D') hmPow
      have hresPow_ne0: IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ (-D D'), hmPow⟩≠ 0:= by
        rw[hresPow_eq];exact zpow_ne_zero _ hresLoc_ne0
      have hmIns: (∏x∈ insert D' T, (localEq S P.1 x).1 ^ (-D x))∈ E.1:= by
        rw[Finset.prod_insert hD'T];exact E.1.mul_mem hmPow hmT
      have hresIns: IsLocalRing.residue E.1 ⟨∏x∈ insert D' T, (localEq S P.1 x).1 ^ (-D x), hmIns⟩ =
          IsLocalRing.residue E.1 ⟨(localEq S P.1 D').1 ^ (-D D'), hmPow⟩ *
          IsLocalRing.residue E.1 ⟨∏x∈ T, (localEq S P.1 x).1 ^ (-D x), hmT⟩:= by
        rw[←map_mul];congr 1;apply Subtype.ext;exact Finset.prod_insert hD'T
      refine⟨hmIns, by rw[hresIns];exact mul_ne_zero hresPow_ne0 hresT, ?_⟩
      rw[hresIns, CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hresPow_ne0 hresT,
        hordT, hresPow_eq, place_ord_zpow C (IsLocalRing.ResidueField E.1) (e P) hresLoc_ne0 (-D D'),
        ←he_len P (localEq S P.1 D') (localEq_ne_zero S P.1 D') hloc_ord0, Finset.sum_insert hD'T]
      rfl
  obtain⟨hm, _, hord⟩:= hprod_ord D.support hnotE
  have hEq: (⟨localDivEq S P.1 D, hmem⟩: E.1)= ⟨∏D'∈ D.support, (localEq S P.1 D').1 ^ (-D D'), hm⟩:= rfl
  rw[hEq, hord, ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun D' _=>by ring
private lemma smooth_pt_lift_of_ord_nonneg(S: SmoothProjSurface C K)
    (E: S.toProjModel.PrimeDiv)(hsmooth: IsSmoothCurve S E)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len:∀(P: { P: S.toProjModel.ClosedPt // P.onDiv E })(a: P.1.1),
      a≠ 0→ S.ordVal E a.1= 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E): ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    (P: { P: S.toProjModel.ClosedPt // P.onDiv E })(g: IsLocalRing.ResidueField E.1)
    (hg: g= 0∨ 0≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g):
    ∃r: P.1.1, IsLocalRing.residue E.1 ⟨r.1, P.2 r.2⟩= g:= by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact⟨0, map_zero _⟩
  · have hord_nn: 0≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P) g:= hg.resolve_left hg0
    obtain⟨hdom, hdvr, φ, hφ_inj, hφ_mk, hfrac, _⟩:= smooth_local_dvr S E P.1 P.2 (hsmooth P.1 P.2)
    let I_P: Ideal P.1.1:= Ideal.span ({localEq S P.1 E}: Set P.1.1)
    let A_P:= P.1.1 ⧸ I_P
    let: Algebra A_P (IsLocalRing.ResidueField E.1):= φ.toRingHom.toAlgebra
    have: IsFractionRing A_P (IsLocalRing.ResidueField E.1):= hfrac
    obtain⟨a, b, hb_nzd, hgab⟩:= IsFractionRing.div_surjective (A:= A_P) g
    have hb0: b≠ 0:= nonZeroDivisors.ne_zero hb_nzd
    have ha0: a≠ 0:= fun h0=>hg0 (by rw[←hgab, h0, map_zero, zero_div])
    have hba_or: b∣ a∨ a∣ b:= by
      obtain⟨ϖ, hϖ⟩:= IsDiscreteValuationRing.exists_irreducible A_P
      obtain⟨na, ua, rfl⟩:= IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
      obtain⟨nb, ub, rfl⟩:= IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      by_cases hle: nb≤ na
      · left;refine⟨(ua: A_P) * (ub⁻¹: A_Pˣ) * ϖ ^ (na - nb), ?_⟩
        have: (ub: A_P) * ϖ ^ nb * ((ua: A_P) * (ub⁻¹: A_Pˣ) * ϖ ^ (na - nb)) =
            ((ub: A_P) * (ub⁻¹: A_Pˣ)) * (ua: A_P) * (ϖ ^ nb * ϖ ^ (na - nb)):= by ring
        rw[this, Units.mul_inv, one_mul, ←pow_add, Nat.add_sub_of_le hle]
      · right;refine⟨(ub: A_P) * (ua⁻¹: A_Pˣ) * ϖ ^ (nb - na), ?_⟩
        have: (ua: A_P) * ϖ ^ na * ((ub: A_P) * (ua⁻¹: A_Pˣ) * ϖ ^ (nb - na)) =
            ((ua: A_P) * (ua⁻¹: A_Pˣ)) * (ub: A_P) * (ϖ ^ na * ϖ ^ (nb - na)):= by ring
        rw[this, Units.mul_inv, one_mul, ←pow_add, Nat.add_sub_of_le (by omega)]
    rcases hba_or with ⟨c, rfl⟩ | ⟨t, rfl⟩
    · obtain⟨r, rfl⟩:= Ideal.Quotient.mk_surjective c
      refine⟨r, ?_⟩
      rw[←hφ_mk r, ←hgab, map_mul]
      have hφb0: algebraMap A_P (IsLocalRing.ResidueField E.1) b≠ 0:= (map_ne_zero_iff φ hφ_inj).mpr hb0
      exact(mul_div_cancel_left₀ _ hφb0).symm
    · by_cases ht_u: IsUnit t
      · obtain⟨u, rfl⟩:= ht_u
        obtain⟨r, hr⟩:= Ideal.Quotient.mk_surjective (u⁻¹: A_Pˣ).1
        refine⟨r, ?_⟩
        rw[←hφ_mk r, hr, ←hgab, map_mul]
        have hφa0: φ a≠ 0:= (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφu0: φ (u: A_P)≠ 0:= (map_ne_zero_iff φ hφ_inj).mpr u.ne_zero
        change φ (u⁻¹: A_Pˣ).1= φ a / (φ a * φ (u: A_P))
        rw[div_mul_eq_div_div, div_self hφa0, one_div]
        apply mul_right_cancel₀ hφu0
        rw[←map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hφu0]
      · exfalso
        obtain⟨rt, rfl⟩:= Ideal.Quotient.mk_surjective t
        have ht0: Ideal.Quotient.mk I_P rt≠ 0:= fun h0=>hb0 (by rw[h0, mul_zero])
        have hrt_ordE0: S.ordVal E rt.1= 0:= by
          have hrt_notI: rt ∉ I_P:= fun h=>ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
          have hrt0: rt.1≠ 0:= fun h0=>hrt_notI (by rw[show rt= 0 from Subtype.ext h0];exact I_P.zero_mem)
          have hnn:= (ordVal_nonneg_iff S E hrt0).mpr (P.2 rt.2)
          have hnotpos:¬ (0 < S.ordVal E rt.1):= fun hpos=>hrt_notI (by
            dsimp only[I_P]
            rw[←localEq_span_of_onDiv S P.1 E P.2];exact((dvrOrd_pos_iff E.1 hrt0).mp hpos).2)
          omega
        have hrt_ne0: rt≠ 0:= fun h0=>ht0 (by rw[h0, map_zero])
        have hrt_m: rt∈ maximalIdeal P.1.1:= by
          rw[IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu;exact ht_u (hu.map (Ideal.Quotient.mk I_P))
        have hlen_pos: 1≤ LocalSurface2D7000.localInterLength P.1.1 rt (localEq S P.1 E):= by
          have hspan_le: Ideal.span ({rt, localEq S P.1 E}: Set P.1.1)≤ maximalIdeal P.1.1:= by
            rw[Ideal.span_le];rintro z (rfl | rfl)
            · exact hrt_m
            · exact IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P.1 E P.2 ▸
                (primeDiv_comap_height_one S P.1 E P.2).1).ne_top (Ideal.subset_span rfl)
          have hnt: Nontrivial (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E}: Set P.1.1)):=
            Ideal.Quotient.nontrivial_iff.mpr fun htop=>
              (IsLocalRing.maximalIdeal.isMaximal P.1.1).ne_top (eq_top_iff.mpr (htop ▸ hspan_le))
          have hfin: Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E}: Set P.1.1))≠ ⊤ :=
            LocalSurface2D7000.length_quotient_span_pair_ne_top hrt_ne0 (by
              intro p hp hp_ht ⟨hrt_p, hu_p⟩
              have hI_le: I_P≤ p:= (Ideal.span_singleton_le_iff_mem _).mpr hu_p
              let qE: Ideal P.1.1:= (maximalIdeal E.1).comap (Subalgebra.inclusion P.2).toRingHom
              have hqE_info:= primeDiv_comap_height_one S P.1 E P.2
              have: qE.IsPrime:= hqE_info.1
              have hqE_eq_I: qE= I_P:= localEq_span_of_onDiv S P.1 E P.2
              have hp_lt: p < maximalIdeal P.1.1:=
                lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top)
                  ((IsSmoothLocal2D.height_eq_one_iff p).mp hp_ht).2
              have hq_eq: qE= p:= IsSmoothLocal2D.eq_of_prime_lt_prime hqE_info.2.1 hp_lt (hqE_eq_I ▸ hI_le)
              have hrt_I: rt∈ I_P:= hqE_eq_I ▸ hq_eq.symm ▸ hrt_p
              exact ht0 (Ideal.Quotient.eq_zero_iff_mem.mpr hrt_I))
          have hposE: 0 < Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E}: Set P.1.1)):=
            Module.length_pos_iff.mpr hnt
          by_contra h0;push Not at h0
          unfold LocalSurface2D7000.localInterLength at h0
          have hzero: Module.length P.1.1 (P.1.1 ⧸ Ideal.span ({rt, localEq S P.1 E}: Set P.1.1))= 0:= by
            rw[←ENat.natCast_toNat hfin, Nat.lt_one_iff.mp h0];rfl
          exact(ne_of_gt hposE) hzero
        have hφa0: algebraMap A_P (IsLocalRing.ResidueField E.1) a≠ 0:= (map_ne_zero_iff φ hφ_inj).mpr ha0
        have hφt0: algebraMap A_P (IsLocalRing.ResidueField E.1) (Ideal.Quotient.mk I_P rt)≠ 0:=
          (map_ne_zero_iff φ hφ_inj).mpr ht0
        have hg_inv: g= (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩)⁻¹:= by
          rw[←hgab, map_mul, div_mul_eq_div_div, div_self hφa0, one_div, ←hφ_mk rt];rfl
        have hord_t: 1≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨rt.1, P.2 rt.2⟩):= by
          rw[←he_len P rt hrt_ne0 hrt_ordE0];exact_mod_cast hlen_pos
        rw[hg_inv, CurveRR7000.Place.ord_inv C (IsLocalRing.ResidueField E.1) (e P)
          (by rw[←hφ_mk rt];exact hφt0)] at hord_nn
        omega
private lemma smooth_chart_lift_of_rrSpace{S: SmoothProjSurface C K}(π: P2Projection S)
    (E: S.toProjModel.PrimeDiv)(hsmooth: IsSmoothCurve S E)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len:∀(P: { P: S.toProjModel.ClosedPt // P.onDiv E })(a: P.1.1),
      a≠ 0→ S.ordVal E a.1= 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E): ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D: S.Div}(hnotE: E ∉ D.support)
    (f: CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D))
    (a: Fin 3)(hBa: π.B a≤ E.1):
    ∃(x: K) (_: chartSectPred π a D x) (hxE: x∈ E.1),
      IsLocalRing.residue E.1 ⟨x, hxE⟩= f.1:= by
  have hDE0: D E= 0:= Finsupp.notMem_support_iff.mp hnotE
  have hmemE:∀x: K, chartSectPred π a D x→ x∈ E.1:= fun x hx=>by
    by_cases hx0: x= 0
    · rw[hx0];exact E.1.zero_mem
    · exact(ordVal_nonneg_iff S E hx0).mp (by have:= hx.resolve_left hx0 E hBa;rwa[hDE0, neg_zero] at this)
  let I_a: Ideal (π.B a):=
    { carrier:= {b: π.B a | ∃(x: K)(hx: chartSectPred π a D x),
        IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩= IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩ * f.1}
      add_mem':= by
        rintro b₁ b₂ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
        refine⟨x₁ + x₂, chartSectPred_add π a D hx₁ hx₂, ?_⟩
        have hadd1: IsLocalRing.residue E.1 ⟨x₁ + x₂, hmemE (x₁ + x₂) (chartSectPred_add π a D hx₁ hx₂)⟩ =
            IsLocalRing.residue E.1 ⟨x₁, hmemE x₁ hx₁⟩ + IsLocalRing.residue E.1 ⟨x₂, hmemE x₂ hx₂⟩:= by
          change IsLocalRing.residue E.1 ((⟨x₁, hmemE x₁ hx₁⟩: E.1) + ⟨x₂, hmemE x₂ hx₂⟩)= _
          exact map_add (IsLocalRing.residue E.1) _ _
        have hadd2: IsLocalRing.residue E.1 ⟨(b₁ + b₂).1, hBa (b₁ + b₂).2⟩ =
            IsLocalRing.residue E.1 ⟨b₁.1, hBa b₁.2⟩ + IsLocalRing.residue E.1 ⟨b₂.1, hBa b₂.2⟩:= by
          change IsLocalRing.residue E.1 ((⟨b₁.1, hBa b₁.2⟩: E.1) + ⟨b₂.1, hBa b₂.2⟩)= _
          exact map_add (IsLocalRing.residue E.1) _ _
        rw[hadd1, h₁, h₂, hadd2, add_mul]
      zero_mem':= ⟨0, Or.inl rfl, by
        change IsLocalRing.residue E.1 0= IsLocalRing.residue E.1 0 * f.1;simp⟩
      smul_mem':= by
        rintro r b ⟨x, hx, h⟩
        refine⟨r.1 * x, chartSectPred_mul_B π a D r hx, ?_⟩
        have hm1: IsLocalRing.residue E.1 ⟨r.1 * x, hmemE (r.1 * x) (chartSectPred_mul_B π a D r hx)⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨x, hmemE x hx⟩:= by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩: E.1) * ⟨x, hmemE x hx⟩)= _
          exact map_mul (IsLocalRing.residue E.1) _ _
        have hm2: IsLocalRing.residue E.1 ⟨(r * b).1, hBa (r * b).2⟩ =
            IsLocalRing.residue E.1 ⟨r.1, hBa r.2⟩ * IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩:= by
          change IsLocalRing.residue E.1 ((⟨r.1, hBa r.2⟩: E.1) * ⟨b.1, hBa b.2⟩)= _
          exact map_mul (IsLocalRing.residue E.1) _ _
        rw[hm1, h, smul_eq_mul, hm2, mul_assoc] }
  have hIa_top: I_a= ⊤ := by
    by_contra hne_top
    obtain⟨m, hm_max, hI_le⟩:= Ideal.exists_le_maximal I_a hne_top
    obtain⟨P, hP_loc⟩:= π.closedPt_of_maximal_B a m hm_max
    have hBaP: π.B a≤ P.1:= hP_loc.symm ▸ fun z hz=>le_locSubalgebra _ m hz
    have hm_eq: m= (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom:= by
      apply hm_max.eq_of_le (locSubalgebra_B_eq_closedPt π a P hBaP).1.ne_top
      intro z hz
      change (⟨z.1, hBaP z.2⟩: P.1)∈ maximalIdeal P.1
      rw[IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hnu:= (mem_prime_iff_not_isUnit_locSubalgebra (π.B a) m z).mp hz
      apply hnu;obtain⟨u, hu'⟩:= hu
      exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹: (P.1)ˣ).1.1, hP_loc ▸ (u⁻¹: (P.1)ˣ).1.2⟩, Subtype.ext (by
        have h1:= congr_arg Subtype.val u.mul_inv
        have h2: u.1.1= z.1:= congr_arg Subtype.val hu'
        change z.1 * (u⁻¹: (P.1)ˣ).1.1= 1;rw[←h2];exact h1)⟩
    let q_E: Ideal (π.B a):= (maximalIdeal E.1).comap (Subalgebra.inclusion hBa).toRingHom
    have hqE_le_I: q_E≤ I_a:= fun b hb=>⟨0, Or.inl rfl, by
      have hb0: IsLocalRing.residue E.1 ⟨b.1, hBa b.2⟩= 0:= Ideal.Quotient.eq_zero_iff_mem.mpr hb
      rw[hb0, zero_mul];exact map_zero _⟩
    have hqE_le: q_E≤ m:= le_trans hqE_le_I hI_le
    have hPE: P.onDiv E:= by
      obtain⟨_, _, hEloc⟩:= locSubalgebra_B_eq_primeDiv π a E hBa
      change P.1≤ E.1;rw[hP_loc, hEloc]
      rintro z ⟨r, s, hs, rfl⟩;exact⟨r, s, fun hq=>hs (hqE_le hq), rfl⟩
    let P': { P: S.toProjModel.ClosedPt // P.onDiv E }:= ⟨P, hPE⟩
    obtain⟨hld_E, hld_res_ne0, hld_ord⟩:= smooth_localDivEq_unit_ord S E e he_len hnotE P'
    let g: IsLocalRing.ResidueField E.1:= f.1 / IsLocalRing.residue E.1 ⟨localDivEq S P D, hld_E⟩
    have hg_ord: g= 0∨ 0≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P') g:= by
      by_cases hf0: f.1= 0
      · exact Or.inl (by simp[g, hf0])
      · right
        have hle:= (CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P') hf0 _).mp (f.2 (e P'))
        dsimp only[g]
        rw[CurveRR7000.Place.ord_div C (IsLocalRing.ResidueField E.1) (e P') hf0 hld_res_ne0, hld_ord];omega
    obtain⟨r, hr_res⟩:= smooth_pt_lift_of_ord_nonneg S E hsmooth e he_len P' g hg_ord
    let y: K:= r.1 * localDivEq S P D
    have hy_P: y= 0∨ ∀D', P.onDiv D'→ -D D'≤ S.ordVal D' y:= by
      by_cases hy0: y= 0
      · exact Or.inl hy0
      · right;intro D' hPD'
        have hr0: r.1≠ 0:= left_ne_zero_of_mul hy0
        rw[ordVal_mul S D' hr0 (localDivEq_ne_zero S P D), ordVal_localDivEq S P D D' hPD']
        have hnn:= (ordVal_nonneg_iff S D' hr0).mpr (hPD' r.2);omega
    obtain⟨u, hu_notm, hu_sect⟩:= exists_clear_outside_pt π a P hBaP D y hy_P
    have hu_Ia: u∈ I_a:= by
      refine⟨u.1 * y, hu_sect, ?_⟩
      have heq: (⟨u.1 * y, hmemE (u.1 * y) hu_sect⟩: E.1) =
          ⟨u.1, hBa u.2⟩ * (⟨r.1, hPE r.2⟩ * ⟨localDivEq S P D, hld_E⟩):= Subtype.ext rfl
      rw[heq, map_mul, map_mul, hr_res, div_mul_cancel₀ _ hld_res_ne0]
    exact hu_notm (show u∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hBaP).toRingHom from hm_eq ▸ hI_le hu_Ia)
  have h1_Ia: (1: π.B a)∈ I_a:= hIa_top ▸ Submodule.mem_top
  obtain⟨x, hx, hres⟩:= h1_Ia
  refine⟨x, hx, hmemE x hx, ?_⟩
  rw[hres];change IsLocalRing.residue E.1 1 * f.1= f.1;rw[map_one, one_mul]
lemma H0_QSheaf_equiv_rrSpace{S: SmoothProjSurface C K}(π: P2Projection S)
    (E: S.toProjModel.PrimeDiv)(hsmooth: IsSmoothCurve S E)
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
    (e: { P: S.toProjModel.ClosedPt // P.onDiv E } ≃ CurveRR7000.Place C (IsLocalRing.ResidueField E.1))
    (he_len:∀(P: { P: S.toProjModel.ClosedPt // P.onDiv E })(a: P.1.1),
      a≠ 0→ S.ordVal E a.1= 0 →
        (LocalSurface2D7000.localInterLength P.1.1 a (localEq S P.1 E): ℤ) =
          CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
            (IsLocalRing.residue E.1 ⟨a.1, P.2 a.2⟩))
    {D: S.Div}(hnotE: E ∉ D.support):
    ∃Φ: P2Coh.H0 (QSheaf π E D) ≃ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D),
      ∀(g: divSpace S D),
        (Φ (P2Coh.H0_map (cokerProj (incDivHom π D E)) ((H0_OSheaf_equiv_divSpace π D).symm g))).1 =
          IsLocalRing.residue E.1 ⟨g.1, by
            by_cases hg0: g.1= 0
            · rw[hg0];exact E.1.zero_mem
            · exact(ordVal_nonneg_iff S E hg0).mp (by
                have h:= (mem_divSpace_iff.mp g.2).resolve_left hg0 E
                rwa[Finsupp.notMem_support_iff.mp hnotE, neg_zero] at h)⟩:= by
  have hDE0: D E= 0:= Finsupp.notMem_support_iff.mp hnotE
  have hmemE:∀(a: Fin 3) (hBa: π.B a≤ E.1) (x: K), chartSectPred π a D x→ x∈ E.1:= fun a hBa x hx=>by
    by_cases hx0: x= 0
    · rw[hx0];exact E.1.zero_mem
    · exact(ordVal_nonneg_iff S E hx0).mp (by have:= hx.resolve_left hx0 E hBa;rwa[hDE0, neg_zero] at this)
  have hres0_iff:∀(a: Fin 3) (hBa: π.B a≤ E.1) (x: K) (hx: chartSectPred π a D x),
      IsLocalRing.residue E.1 ⟨x, hmemE a hBa x hx⟩= 0↔
        chartSectPred π a (D - Finsupp.single E 1) x:= fun a hBa x hx=>by
    constructor
    · intro h0
      by_cases hx0: x= 0
      · exact Or.inl hx0
      · right;intro D' hBa'
        by_cases hEq: D'= E
        · subst hEq
          have hpos: 0 < S.ordVal D' x:= (ordVal_pos_iff_res_zero S D' hx0).mpr ⟨hmemE a hBa x hx, h0⟩
          rw[Finsupp.sub_apply, Finsupp.single_eq_same, hDE0];omega
        · rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hEq, sub_zero]
          exact hx.resolve_left hx0 D' hBa'
    · intro hx'
      by_cases hx0: x= 0
      · have: (⟨x, hmemE a hBa x hx⟩: E.1)= 0:= Subtype.ext hx0;rw[this, map_zero]
      · have h1:= hx'.resolve_left hx0 E hBa
        rw[Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at h1
        exact((ordVal_pos_iff_res_zero S E hx0).mp (by omega)).2
  have hres_smul:∀(c: C) (x: K) (hx: x∈ E.1) (hcx: algebraMap C K c * x∈ E.1),
      IsLocalRing.residue E.1 ⟨algebraMap C K c * x, hcx⟩= c • IsLocalRing.residue E.1 ⟨x, hx⟩:= fun c x hx hcx=>by
    have hmul: (⟨algebraMap C K c * x, hcx⟩: E.1)= algebraMap C E.1 c * ⟨x, hx⟩:= Subtype.ext rfl
    rw[hmul, map_mul, Algebra.smul_def];rfl
  let mkRes0 (hBa: π.B 0≤ E.1): (QSheaf π E D).M0 →ₗ[C] IsLocalRing.ResidueField E.1:=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f0).restrictScalars C)
      { toFun:= fun x=>IsLocalRing.residue E.1 ⟨x.1.val, hmemE 0 hBa x.1.val x.2⟩
        map_add':= fun _ _=>by rw[←map_add];rfl
        map_smul':= fun c x=>hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 0 hBa y.1.val ((incDivHom π D E).f0 y).2).mpr y.2)
  let mkRes1 (hBa: π.B 1≤ E.1): (QSheaf π E D).M1 →ₗ[C] IsLocalRing.ResidueField E.1:=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f1).restrictScalars C)
      { toFun:= fun x=>IsLocalRing.residue E.1 ⟨x.1.val, hmemE 1 hBa x.1.val x.2⟩
        map_add':= fun _ _=>by rw[←map_add];rfl
        map_smul':= fun c x=>hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 1 hBa y.1.val ((incDivHom π D E).f1 y).2).mpr y.2)
  let mkRes2 (hBa: π.B 2≤ E.1): (QSheaf π E D).M2 →ₗ[C] IsLocalRing.ResidueField E.1:=
    Submodule.liftQ ((LinearMap.range (incDivHom π D E).f2).restrictScalars C)
      { toFun:= fun x=>IsLocalRing.residue E.1 ⟨x.1.val, hmemE 2 hBa x.1.val x.2⟩
        map_add':= fun _ _=>by rw[←map_add];rfl
        map_smul':= fun c x=>hres_smul c x.1.val _ _ }
      (by rintro _ ⟨y, rfl⟩;rw[LinearMap.mem_ker];exact(hres0_iff 2 hBa y.1.val ((incDivHom π D E).f2 y).2).mpr y.2)
  have hagree_aux:∀(x y: K) (hx: x∈ E.1) (hy: y∈ E.1)
      (hd: x - y= 0∨ -(D - Finsupp.single E (1: ℤ)) E≤ S.ordVal E (x - y)),
      IsLocalRing.residue E.1 ⟨y, hy⟩= IsLocalRing.residue E.1 ⟨x, hx⟩:= fun x y hx hy hd=>by
    have hsub0: IsLocalRing.residue E.1 ⟨x - y, E.1.sub_mem hx hy⟩= 0:= by
      rcases hd with h0 | hord
      · have: (⟨x - y, E.1.sub_mem hx hy⟩: E.1)= 0:= Subtype.ext h0;rw[this, map_zero]
      · by_cases hxy0: x - y= 0
        · have: (⟨x - y, E.1.sub_mem hx hy⟩: E.1)= 0:= Subtype.ext hxy0;rw[this, map_zero]
        · rw[Finsupp.sub_apply, Finsupp.single_eq_same, hDE0] at hord
          exact((ordVal_pos_iff_res_zero S E hxy0).mp (by omega)).2
    have hsub_map: IsLocalRing.residue E.1 ⟨x, hx⟩ - IsLocalRing.residue E.1 ⟨y, hy⟩= 0:= by
      rw[←map_sub];exact hsub0
    exact(sub_eq_zero.mp hsub_map).symm
  have hagree01:∀(h0: π.B 0≤ E.1) (h1: π.B 1≤ E.1) (s: P2Coh.H0 (QSheaf π E D)),
      mkRes0 h0 s.1.1= mkRes1 h1 s.1.2.1:= fun h0 h1 s=>by
    obtain⟨x0, hx0⟩:= Submodule.Quotient.mk_surjective _ s.1.1
    obtain⟨x1, hx1⟩:= Submodule.Quotient.mk_surjective _ s.1.2.1
    have hker:= sub_eq_zero.mp (congr_arg Prod.fst (LinearMap.mem_ker.mp s.2))
    rw[←hx0, ←hx1] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r1_01 x1)= Submodule.Quotient.mk ((OSheaf π D).r0_01 x0) at hker
    rw[Submodule.Quotient.eq] at hker
    obtain⟨y, hy⟩:= hker
    have hdiff: x1.1.val - x0.1.val= y.1.val:= (congr_arg (fun z: (OSheaf π D).M01=>z.1.val) hy).symm
    exact hagree_aux x1.1.val x0.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h0, h1⟩))
  have hagree02:∀(h0: π.B 0≤ E.1) (h2: π.B 2≤ E.1) (s: P2Coh.H0 (QSheaf π E D)),
      mkRes0 h0 s.1.1= mkRes2 h2 s.1.2.2:= fun h0 h2 s=>by
    obtain⟨x0, hx0⟩:= Submodule.Quotient.mk_surjective _ s.1.1
    obtain⟨x2, hx2⟩:= Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker:= sub_eq_zero.mp (congr_arg (fun p=>p.2.1) (LinearMap.mem_ker.mp s.2))
    rw[←hx0, ←hx2] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r2_02 x2)= Submodule.Quotient.mk ((OSheaf π D).r0_02 x0) at hker
    rw[Submodule.Quotient.eq] at hker
    obtain⟨y, hy⟩:= hker
    have hdiff: x2.1.val - x0.1.val= y.1.val:= (congr_arg (fun z: (OSheaf π D).M02=>z.1.val) hy).symm
    exact hagree_aux x2.1.val x0.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h0, h2⟩))
  have hagree12:∀(h1: π.B 1≤ E.1) (h2: π.B 2≤ E.1) (s: P2Coh.H0 (QSheaf π E D)),
      mkRes1 h1 s.1.2.1= mkRes2 h2 s.1.2.2:= fun h1 h2 s=>by
    obtain⟨x1, hx1⟩:= Submodule.Quotient.mk_surjective _ s.1.2.1
    obtain⟨x2, hx2⟩:= Submodule.Quotient.mk_surjective _ s.1.2.2
    have hker:= sub_eq_zero.mp (congr_arg (fun p=>p.2.2) (LinearMap.mem_ker.mp s.2))
    rw[←hx1, ←hx2] at hker ⊢
    change Submodule.Quotient.mk ((OSheaf π D).r2_12 x2)= Submodule.Quotient.mk ((OSheaf π D).r1_12 x1) at hker
    rw[Submodule.Quotient.eq] at hker
    obtain⟨y, hy⟩:= hker
    have hdiff: x2.1.val - x1.1.val= y.1.val:= (congr_arg (fun z: (OSheaf π D).M12=>z.1.val) hy).symm
    exact hagree_aux x2.1.val x1.1.val _ _ (y.2.imp (fun h=>hdiff.trans h) (fun h=>hdiff ▸ h E ⟨h1, h2⟩))
  have hcovE: π.B 0≤ E.1∨ π.B 1≤ E.1∨ π.B 2≤ E.1:= by
    obtain⟨a, ha⟩:= π.cover_primeDiv E
    match a, ha with
    | 0, ha=>exact Or.inl ha
    | 1, ha=>exact Or.inr (Or.inl ha)
    | 2, ha=>exact Or.inr (Or.inr ha)
  let proj0: P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M0:=
    { toFun:= fun s=>s.1.1, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
  let proj1: P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M1:=
    { toFun:= fun s=>s.1.2.1, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
  let proj2: P2Coh.H0 (QSheaf π E D) →ₗ[C] (QSheaf π E D).M2:=
    { toFun:= fun s=>s.1.2.2, map_add':= fun _ _=>rfl, map_smul':= fun _ _=>rfl }
  let toL: P2Coh.H0 (QSheaf π E D) →ₗ[C] IsLocalRing.ResidueField E.1:=
    if h0: π.B 0≤ E.1 then (mkRes0 h0).comp proj0
    else if h1: π.B 1≤ E.1 then (mkRes1 h1).comp proj1
    else (mkRes2 ((hcovE.resolve_left h0).resolve_left h1)).comp proj2
  have htoL0:∀(h0: π.B 0≤ E.1) (s: P2Coh.H0 (QSheaf π E D)), toL s= mkRes0 h0 s.1.1:= fun h0 s=>by
    dsimp only[toL];rw[dite_eq_left h0];rfl
  have htoL1:∀(h1: π.B 1≤ E.1) (s: P2Coh.H0 (QSheaf π E D)), toL s= mkRes1 h1 s.1.2.1:= fun h1 s=>by
    dsimp only[toL];split_ifs with h0
    · exact hagree01 h0 h1 s
    · rfl
  have htoL2:∀(h2: π.B 2≤ E.1) (s: P2Coh.H0 (QSheaf π E D)), toL s= mkRes2 h2 s.1.2.2:= fun h2 s=>by
    dsimp only[toL];split_ifs with h0 h1
    · exact hagree02 h0 h2 s
    · exact hagree12 h1 h2 s
    · rfl
  have htoL_mem:∀s: P2Coh.H0 (QSheaf π E D),
      toL s∈ CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D):= by
    intro s v
    let P:= e.symm v
    have heP: e P= v:= e.apply_symm_apply v
    rw[←heP]
    by_cases hf0: toL s= 0
    · rw[hf0, map_zero];exact zero_le
    · rw[CurveRR7000.Place.val_le_exp_iff C (IsLocalRing.ResidueField E.1) (e P) hf0]
      obtain⟨a, hBaP⟩:= π.cover_closedPt P.1
      have hBaE: π.B a≤ E.1:= le_trans hBaP P.2
      have hex_x:∃(x: K) (hx: chartSectPred π a D x),
          toL s= IsLocalRing.residue E.1 ⟨x, hmemE a hBaE x hx⟩:= by
        fin_cases a
        · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.1
          exact⟨x.1.val, x.2, by rw[htoL0 hBaE s, ←hx];rfl⟩
        · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.2.1
          exact⟨x.1.val, x.2, by rw[htoL1 hBaE s, ←hx];rfl⟩
        · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.2.2
          exact⟨x.1.val, x.2, by rw[htoL2 hBaE s, ←hx];rfl⟩
      obtain⟨x, hx, hres_x⟩:= hex_x
      have hq_memP: x / localDivEq S P.1 D∈ P.1.1:= div_localDivEq_mem π a P.1 hBaP D hx
      let qP: P.1.1:= ⟨x / localDivEq S P.1 D, hq_memP⟩
      obtain⟨hld_E, hld_res_ne0, hld_ord⟩:= smooth_localDivEq_unit_ord S E e he_len hnotE P
      have hx_eq_mul: (⟨x, hmemE a hBaE x hx⟩: E.1)= ⟨qP.1, P.2 qP.2⟩ * ⟨localDivEq S P.1 D, hld_E⟩:=
        Subtype.ext (div_mul_cancel₀ x (localDivEq_ne_zero S P.1 D)).symm
      have hres_mul: toL s= IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩ *
          IsLocalRing.residue E.1 ⟨localDivEq S P.1 D, hld_E⟩:= by
        rw[hres_x, hx_eq_mul, map_mul]
      have hq_res_ne0: IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩≠ 0:= fun h0=>
        hf0 (by rw[hres_mul, h0, zero_mul])
      have hq_ne0: qP≠ 0:= fun h0=>hq_res_ne0 (by
        have: (⟨qP.1, P.2 qP.2⟩: E.1)= 0:= Subtype.ext (congr_arg (fun z: P.1.1=>z.1) h0)
        rw[this, map_zero])
      have hq_ordE0: S.ordVal E qP.1= 0:= by
        have hq0: qP.1≠ 0:= fun h0=>hq_ne0 (Subtype.ext h0)
        have hnn:= (ordVal_nonneg_iff S E hq0).mpr (P.2 qP.2)
        have hnotpos:¬ (0 < S.ordVal E qP.1):= fun hpos=>
          hq_res_ne0 ((ordVal_pos_iff_res_zero S E hq0).mp hpos).2
        omega
      have hq_ord_nn: 0≤ CurveRR7000.Place.ord C (IsLocalRing.ResidueField E.1) (e P)
          (IsLocalRing.residue E.1 ⟨qP.1, P.2 qP.2⟩):= by
        rw[←he_len P qP hq_ne0 hq_ordE0];exact Nat.cast_nonneg _
      rw[hres_mul, CurveRR7000.Place.ord_mul C (IsLocalRing.ResidueField E.1) (e P) hq_res_ne0 hld_res_ne0, hld_ord]
      omega
  let toRR: P2Coh.H0 (QSheaf π E D) →ₗ[C] CurveRR7000.rrSpace C (IsLocalRing.ResidueField E.1) (restrictDiv S E e D):=
    { toFun:= fun s=>⟨toL s, htoL_mem s⟩
      map_add':= fun _ _=>Subtype.ext (map_add toL _ _)
      map_smul':= fun _ _=>Subtype.ext (map_smul toL _ _) }
  have htoRR_inj: Function.Injective toRR:= by
    rw[injective_iff_map_eq_zero]
    intro s hs
    have hsL: toL s= 0:= congr_arg Subtype.val hs
    have hkill:∀(a: Fin 3) (x: K), ¬ π.B a≤ E.1→ chartSectPred π a D x →
        chartSectPred π a (D - Finsupp.single E 1) x:= fun a x hnot hx=>
      hx.imp id fun h D' hBa'=>by
        have hne: D'≠ E:= fun hEq=>hnot (hEq ▸ hBa')
        rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]
        exact h D' hBa'
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.1
      rw[←hx];change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
      by_cases h0: π.B 0≤ E.1
      · have h0':= htoL0 h0 s;rw[hsL, ←hx] at h0'
        exact⟨⟨x.1, (hres0_iff 0 h0 x.1.val x.2).mp h0'.symm⟩, rfl⟩
      · exact⟨⟨x.1, hkill 0 x.1.val h0 x.2⟩, rfl⟩
    · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.2.1
      rw[←hx];change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
      by_cases h1: π.B 1≤ E.1
      · have h1':= htoL1 h1 s;rw[hsL, ←hx] at h1'
        exact⟨⟨x.1, (hres0_iff 1 h1 x.1.val x.2).mp h1'.symm⟩, rfl⟩
      · exact⟨⟨x.1, hkill 1 x.1.val h1 x.2⟩, rfl⟩
    · obtain⟨x, hx⟩:= Submodule.Quotient.mk_surjective _ s.1.2.2
      rw[←hx];change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
      by_cases h2: π.B 2≤ E.1
      · have h2':= htoL2 h2 s;rw[hsL, ←hx] at h2'
        exact⟨⟨x.1, (hres0_iff 2 h2 x.1.val x.2).mp h2'.symm⟩, rfl⟩
      · exact⟨⟨x.1, hkill 2 x.1.val h2 x.2⟩, rfl⟩
  have htoRR_surj: Function.Surjective toRR:= by
    intro f
    have hchart_lift:= fun a hBa=>smooth_chart_lift_of_rrSpace π E hsmooth e he_len hnotE f a hBa
    have hdiff_mem:∀{a b: Fin 3} (ha: π.B a≤ E.1) (hb: π.B b≤ E.1)
        (xa xb: K)(hxa: chartSectPred π a D xa)(hxb: chartSectPred π b D xb)
        (hra: IsLocalRing.residue E.1 ⟨xa, hmemE a ha xa hxa⟩= f.1)
        (hrb: IsLocalRing.residue E.1 ⟨xb, hmemE b hb xb hxb⟩= f.1),
        xb - xa= 0∨ ∀D', (π.B a≤ D'.1∧ π.B b≤ D'.1)→ -(D - Finsupp.single E (1: ℤ)) D'≤ S.ordVal D' (xb - xa):=
      fun ha hb xa xb hxa hxb hra hrb=>by
        by_cases hd0: xb - xa= 0
        · exact Or.inl hd0
        · right;intro D' ⟨hDa, hDb⟩
          by_cases hDE: D'= E
          · subst hDE
            have hres_sub: IsLocalRing.residue D'.1 ⟨xb - xa, D'.1.sub_mem (hmemE _ hb xb hxb) (hmemE _ ha xa hxa)⟩= 0:= by
              have:= map_sub (IsLocalRing.residue D'.1) ⟨xb, hmemE _ hb xb hxb⟩ ⟨xa, hmemE _ ha xa hxa⟩
              rw[hrb, hra, sub_self] at this;exact this
            have hpos:= (ordVal_pos_iff_res_zero S D' hd0).mpr ⟨_, hres_sub⟩
            rw[Finsupp.sub_apply, Finsupp.single_eq_same, hDE0];omega
          · rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hDE, sub_zero]
            have hordb: xb= 0∨ -D D'≤ S.ordVal D' xb:= hxb.imp id fun h=>h D' hDb
            have horda: xa= 0∨ -D D'≤ S.ordVal D' xa:= hxa.imp id fun h=>h D' hDa
            by_cases hbz: xb= 0
            · rw[hbz, zero_sub, SurfaceCanonical7000.ordVal_neg];exact horda.resolve_left (by simpa[hbz] using hd0)
            · by_cases haz: xa= 0
              · rw[haz, sub_zero];exact hordb.resolve_left hbz
              · rw[sub_eq_add_neg]
                exact le_trans (le_min (hordb.resolve_left hbz) (by rw[SurfaceCanonical7000.ordVal_neg];exact horda.resolve_left haz))
                  (ordVal_add_ge_min S D' hbz (neg_ne_zero.mpr haz) (by rwa[←sub_eq_add_neg]))
    let q0: (QSheaf π E D).M0:=
      if h0: π.B 0≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 0 h0).choose⟩, (hchart_lift 0 h0).choose_spec.choose⟩ else 0
    let q1: (QSheaf π E D).M1:=
      if h1: π.B 1≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 1 h1).choose⟩, (hchart_lift 1 h1).choose_spec.choose⟩ else 0
    let q2: (QSheaf π E D).M2:=
      if h2: π.B 2≤ E.1 then Submodule.Quotient.mk ⟨⟨(hchart_lift 2 h2).choose⟩, (hchart_lift 2 h2).choose_spec.choose⟩ else 0
    have hglue: P2Coh.d0 (QSheaf π E D) (q0, q1, q2)= 0:= by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (QSheaf π E D).r1_01 q1 - (QSheaf π E D).r0_01 q0= 0;rw[sub_eq_zero]
        by_cases h0: π.B 0≤ E.1
        · by_cases h1: π.B 1≤ E.1
          · simp only[q0, q1, h0, h1, ↓reduceDIte]
            change Submodule.Quotient.mk _= Submodule.Quotient.mk _
            rw[Submodule.Quotient.eq]
            exact⟨⟨⟨(hchart_lift 1 h1).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h1 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 1 h1).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub01:∀q: (QSheaf π E D).M01, q= 0:= fun q=>by
              obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
              refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩=> ?_⟩, rfl⟩
              have hne: D'≠ E:= fun hEq=>h1 (hEq ▸ hD1)
              rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD0, hD1⟩
            exact(hsub01 _).trans (hsub01 _).symm
        · have hsub01:∀q: (QSheaf π E D).M01, q= 0:= fun q=>by
            obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
            refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD1⟩=> ?_⟩, rfl⟩
            have hne: D'≠ E:= fun hEq=>h0 (hEq ▸ hD0)
            rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD0, hD1⟩
          exact(hsub01 _).trans (hsub01 _).symm
      · change (QSheaf π E D).r2_02 q2 - (QSheaf π E D).r0_02 q0= 0;rw[sub_eq_zero]
        by_cases h0: π.B 0≤ E.1
        · by_cases h2: π.B 2≤ E.1
          · simp only[q0, q2, h0, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _= Submodule.Quotient.mk _
            rw[Submodule.Quotient.eq]
            exact⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 0 h0).choose⟩,
              hdiff_mem h0 h2 _ _ (hchart_lift 0 h0).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub02:∀q: (QSheaf π E D).M02, q= 0:= fun q=>by
              obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
              refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩=> ?_⟩, rfl⟩
              have hne: D'≠ E:= fun hEq=>h2 (hEq ▸ hD2)
              rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD0, hD2⟩
            exact(hsub02 _).trans (hsub02 _).symm
        · have hsub02:∀q: (QSheaf π E D).M02, q= 0:= fun q=>by
            obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
            refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD0, hD2⟩=> ?_⟩, rfl⟩
            have hne: D'≠ E:= fun hEq=>h0 (hEq ▸ hD0)
            rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD0, hD2⟩
          exact(hsub02 _).trans (hsub02 _).symm
      · change (QSheaf π E D).r2_12 q2 - (QSheaf π E D).r1_12 q1= 0;rw[sub_eq_zero]
        by_cases h1: π.B 1≤ E.1
        · by_cases h2: π.B 2≤ E.1
          · simp only[q1, q2, h1, h2, ↓reduceDIte]
            change Submodule.Quotient.mk _= Submodule.Quotient.mk _
            rw[Submodule.Quotient.eq]
            exact⟨⟨⟨(hchart_lift 2 h2).choose - (hchart_lift 1 h1).choose⟩,
              hdiff_mem h1 h2 _ _ (hchart_lift 1 h1).choose_spec.choose (hchart_lift 2 h2).choose_spec.choose
                (hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
                (hchart_lift 2 h2).choose_spec.choose_spec.choose_spec⟩, rfl⟩
          · have hsub12:∀q: (QSheaf π E D).M12, q= 0:= fun q=>by
              obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
              change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
              refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩=> ?_⟩, rfl⟩
              have hne: D'≠ E:= fun hEq=>h2 (hEq ▸ hD2)
              rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD1, hD2⟩
            exact(hsub12 _).trans (hsub12 _).symm
        · have hsub12:∀q: (QSheaf π E D).M12, q= 0:= fun q=>by
            obtain⟨x, rfl⟩:= Submodule.Quotient.mk_surjective _ q
            change Submodule.Quotient.mk x= 0;rw[Submodule.Quotient.mk_eq_zero]
            refine⟨⟨x.1, x.2.imp id fun h D' ⟨hD1, hD2⟩=> ?_⟩, rfl⟩
            have hne: D'≠ E:= fun hEq=>h1 (hEq ▸ hD1)
            rw[Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero];exact h D' ⟨hD1, hD2⟩
          exact(hsub12 _).trans (hsub12 _).symm
    refine⟨⟨(q0, q1, q2), LinearMap.mem_ker.mpr hglue⟩, Subtype.ext ?_⟩
    rcases hcovE with h0 | h1 | h2
    · change toL ⟨(q0, q1, q2), _⟩= f.1
      rw[htoL0 h0];simp only[q0, h0, ↓reduceDIte]
      exact(hchart_lift 0 h0).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩= f.1
      rw[htoL1 h1];simp only[q1, h1, ↓reduceDIte]
      exact(hchart_lift 1 h1).choose_spec.choose_spec.choose_spec
    · change toL ⟨(q0, q1, q2), _⟩= f.1
      rw[htoL2 h2];simp only[q2, h2, ↓reduceDIte]
      exact(hchart_lift 2 h2).choose_spec.choose_spec.choose_spec
  refine⟨LinearEquiv.ofBijective toRR ⟨htoRR_inj, htoRR_surj⟩, fun g=> ?_⟩
  rcases hcovE with h0 | h1 | h2
  · exact(htoL0 h0 _).trans rfl
  · exact(htoL1 h1 _).trans rfl
  · exact(htoL2 h2 _).trans rfl
theorem chi_QSheaf_zero_eq_one_sub_genus{S: SmoothProjSurface C K}(π: P2Projection S)
    (E: S.toProjModel.PrimeDiv)(hsmooth: IsSmoothCurve S E)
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
    P2Coh.chi (QSheaf π E 0)= 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1): ℤ):= by
  obtain⟨e, _, he_len⟩:= SmoothAdjunction7000.smooth_place_bijection S E hsmooth
  obtain⟨a, hBaE⟩:= π.cover_primeDiv E
  obtain⟨m₀, hm₀⟩:= exists_serre_vanishing_QSheaf π E 0
  let d: ℤ:= inter S (π.hyperplaneDiv 0) (Finsupp.single E 1)
  have hd_pos: 0 < d:= π.inter_hyperplaneDiv_primeDiv_pos E
  let m: ℕ:= max m₀ (2 * CurveRR7000.genus C (IsLocalRing.ResidueField E.1) + 1)
  have hm_ge: m₀≤ m:= le_max_left _ _
  obtain⟨hH1_0, hH2_0⟩:= hm₀ m hm_ge
  rw[zero_add] at hH1_0 hH2_0
  have hlin: (m: ℤ) • π.hyperplaneDiv a= (m: ℤ) • π.hyperplaneDiv 0 +
      S.principalDiv ((π.y a / π.y 0) ^ m):= by
    have h1:= π.hyperplaneDiv_eq_add_principalDiv 0 a
    have hpow: S.principalDiv ((π.y a / π.y 0) ^ m)= (m: ℤ) • S.principalDiv (π.y a / π.y 0):= by
      ext D'
      rw[S.principalDiv_apply (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0))),
        ordVal_pow S D' (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)) m,
        Finsupp.smul_apply, S.principalDiv_apply (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)), smul_eq_mul]
    rw[h1, smul_add, hpow]
  let eShift:= mulIsoQSheaf π E ((m: ℤ) • π.hyperplaneDiv 0) (pow_ne_zero m (div_ne_zero (π.y_ne0 a) (π.y_ne0 0)))
  have hH1_a: Subsingleton (P2Coh.H1 (QSheaf π E ((m: ℤ) • π.hyperplaneDiv a))):= by
    rw[hlin];exact eShift.H1_equiv.toEquiv.subsingleton_congr.mpr hH1_0
  have hH2_a: Subsingleton (P2Coh.H2 (QSheaf π E ((m: ℤ) • π.hyperplaneDiv a))):= by
    rw[hlin];exact eShift.H2_equiv.toEquiv.subsingleton_congr.mpr hH2_0
  have hnotE: E ∉ ((m: ℤ) • π.hyperplaneDiv a).support:= by
    rw[Finsupp.notMem_support_iff, Finsupp.smul_apply, (π.hyperplaneDiv_eq_zero_iff a E).mpr hBaE, smul_zero]
  obtain⟨Φ, _⟩:= H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
  let Δ:= restrictDiv S E e ((m: ℤ) • π.hyperplaneDiv a)
  have hdegΔ: CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ= (m: ℤ) * d:= by
    rw[deg_restrictDiv S E e hnotE, hlin, map_add, LinearMap.add_apply,
      inter_principalDiv_left S _, add_zero, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  have hrr:= CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
  have hKsub_neg: CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
      (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) < 0:= by
    rw[CurveRR7000.Divisor.deg_sub, CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1), hdegΔ]
    have hm_gt: (2 * CurveRR7000.genus C (IsLocalRing.ResidueField E.1) + 1: ℤ)≤ (m: ℤ):= by
      exact_mod_cast le_max_right m₀ _
    nlinarith
  have hrrK0: CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
      (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ)= 0:=
    CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
  have hfin0: (Module.finrank C (P2Coh.H0 (QSheaf π E ((m: ℤ) • π.hyperplaneDiv a))): ℤ) =
      (m: ℤ) * d + 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1): ℤ):= by
    rw[Φ.finrank_eq]
    change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ: ℤ)= _
    rw[hrrK0, hdegΔ] at hrr;omega
  have hchi_a: P2Coh.chi (QSheaf π E ((m: ℤ) • π.hyperplaneDiv a)) =
      (m: ℤ) * d + 1 - (CurveRR7000.genus C (IsLocalRing.ResidueField E.1): ℤ):= by
    unfold P2Coh.chi
    rw[Module.finrank_zero_of_subsingleton (M:= P2Coh.H1 _),
      Module.finrank_zero_of_subsingleton (M:= P2Coh.H2 _), hfin0];omega
  have hchi_step:= chi_QSheaf_add π E 0 ((m: ℤ) • π.hyperplaneDiv a)
  rw[zero_add, hlin, map_add, LinearMap.add_apply, inter_principalDiv_left S _, add_zero,
    map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hchi_step
  rw[←hlin] at hchi_step
  linarith
lemma subsingleton_H2_OSheaf_of_dual_inter_neg{S: SmoothProjSurface C K}(π: P2Projection S)
    {M D: S.Div}(hM:∀E: S.Div, Module.finrank C (P2Coh.H2 (OSheaf π E))≤ Module.finrank C (divSpace S (M - E)))
    (hneg: inter S (M - D) (π.hyperplaneDiv 0) < 0):
    Subsingleton (P2Coh.H2 (OSheaf π D)):= by
  have hbot: divSpace S (M - D)= ⊥ := by
    rw[Submodule.eq_bot_iff];intro f hf
    by_contra hf0
    have heff:∀D', 0≤ (M - D + S.principalDiv f) D':= fun D'=>by
      have hord:= (mem_divSpace_iff.mp hf).resolve_left hf0 D'
      rw[Finsupp.add_apply, S.principalDiv_apply hf0];omega
    have hnn:= effective_inter_hyperplane_nonneg π heff
    rw[map_add, LinearMap.add_apply, inter_principalDiv_left S f, add_zero] at hnn
    omega
  have hfin0: Module.finrank C (P2Coh.H2 (OSheaf π D))= 0:= by
    have hle:= hM D;rw[hbot, finrank_bot] at hle;omega
  have: FiniteDimensional C (P2Coh.H2 (OSheaf π D)):= P2CechCore7000.finiteDimensional_H2 _
  exact Module.finrank_zero_iff.mp hfin0
theorem castelnuovo_inductive_vanishing{S: SmoothProjSurface C K}(π: P2Projection S)
    (E: S.toProjModel.PrimeDiv)(hsmooth: IsSmoothCurve S E)
    (hE2: inter S (Finsupp.single E 1) (Finsupp.single E 1)= -1)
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
    (hg0: CurveRR7000.genus C (IsLocalRing.ResidueField E.1)= 0)
    (D: S.Div)(k: ℕ)(hk: inter S D (Finsupp.single E 1)= (k: ℤ))
    (hH1_base: Subsingleton (P2Coh.H1 (OSheaf π D)))
    (hH2_all:∀r: ℕ, r≤ k→ Subsingleton (P2Coh.H2 (OSheaf π (D + (r: ℤ) • Finsupp.single E 1)))):
    (∀r: ℕ, r≤ k→ Subsingleton (P2Coh.H1 (OSheaf π (D + (r: ℤ) • Finsupp.single E 1)))) ∧
    (∀r: ℕ, 1≤ r→ r≤ k →
      Function.Surjective (P2Coh.H0_map (cokerProj (incDivHom π (D + (r: ℤ) • Finsupp.single E 1) E)))):= by
  obtain⟨e, _, he_len⟩:= SmoothAdjunction7000.smooth_place_bijection S E hsmooth
  have hchi0: P2Coh.chi (QSheaf π E 0)= 1:= by
    rw[chi_QSheaf_zero_eq_one_sub_genus π E hsmooth, hg0];simp

  have hH1_Q:∀r: ℕ, r≤ k →
      Subsingleton (P2Coh.H1 (QSheaf π E (D + (r: ℤ) • Finsupp.single E 1))):= by
    intro r hr
    let Dr:= D + (r: ℤ) • Finsupp.single E 1
    let sesR:= sesOfInj (incDivHom π Dr E)
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M0=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M1=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M2=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M01=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M02=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M12=>w.1) h))
      (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M012=>w.1) h))
    have hH2_Q: Subsingleton (P2Coh.H2 (QSheaf π E Dr)):= ⟨fun q₁ q₂=>by
      obtain⟨a₁, rfl⟩:= P2Coh.H2_π_surj sesR q₁
      obtain⟨a₂, rfl⟩:= P2Coh.H2_π_surj sesR q₂
      rw[(hH2_all r hr).elim a₁ a₂]⟩

    obtain⟨ϖ, hϖ0, hϖ1⟩:= SurfaceInter7000.exists_ordVal_eq_one S E
    let g: K:= ϖ ^ (-Dr E)
    have hg_ne0: g≠ 0:= zpow_ne_zero _ hϖ0
    have hnotE: E ∉ (Dr + S.principalDiv g).support:= by
      rw[Finsupp.notMem_support_iff, Finsupp.add_apply, S.principalDiv_apply hg_ne0,
        ordVal_zpow_S S E hϖ0 (-Dr E), hϖ1];ring
    let eShift:= mulIsoQSheaf π E Dr hg_ne0
    obtain⟨Φ, _⟩:= H0_QSheaf_equiv_rrSpace π E hsmooth e he_len hnotE
    let Δ:= restrictDiv S E e (Dr + S.principalDiv g)
    have hdegΔ: CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1) Δ= (k: ℤ) - (r: ℤ):= by
      rw[deg_restrictDiv S E e hnotE, map_add, LinearMap.add_apply, inter_principalDiv_left S g, add_zero]
      dsimp only[Dr]
      rw[map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2];ring
    have hrr:= CurveRR7000.riemannRoch C (IsLocalRing.ResidueField E.1) Δ
    have hKsub_neg: CurveRR7000.Divisor.deg C (IsLocalRing.ResidueField E.1)
        (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ) < 0:= by
      rw[CurveRR7000.Divisor.deg_sub, CurveRR7000.deg_canonicalDiv C (IsLocalRing.ResidueField E.1), hg0, hdegΔ];omega
    have hrrK0: CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1)
        (CurveRR7000.canonicalDiv C (IsLocalRing.ResidueField E.1) - Δ)= 0:=
      CurveRR7000.rrDim_eq_zero_of_deg_lt_zero C (IsLocalRing.ResidueField E.1) hKsub_neg
    have hh0: (Module.finrank C (P2Coh.H0 (QSheaf π E Dr)): ℤ)= (k: ℤ) - (r: ℤ) + 1:= by
      rw[←eShift.H0_equiv.finrank_eq, Φ.finrank_eq]
      change (CurveRR7000.rrDim C (IsLocalRing.ResidueField E.1) Δ: ℤ)= _
      rw[hrrK0, hdegΔ, hg0] at hrr;omega
    have hchi_Dr: P2Coh.chi (QSheaf π E Dr)= (k: ℤ) - (r: ℤ) + 1:= by
      have hadd:= chi_QSheaf_add π E 0 Dr
      rw[zero_add, hchi0] at hadd
      have hinter: inter S Dr (Finsupp.single E 1)= (k: ℤ) - (r: ℤ):= by
        dsimp only[Dr]
        rw[map_add, LinearMap.add_apply, hk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hE2];ring
      linarith
    have hfin1: Module.finrank C (P2Coh.H1 (QSheaf π E Dr))= 0:= by
      unfold P2Coh.chi at hchi_Dr
      rw[Module.finrank_zero_of_subsingleton (M:= P2Coh.H2 (QSheaf π E Dr)), hh0] at hchi_Dr
      omega
    have: FiniteDimensional C (P2Coh.H1 (QSheaf π E Dr)):= P2CechCore7000.finiteDimensional_H1 _
    exact Module.finrank_zero_iff.mp hfin1

  have hH1_O:∀r: ℕ, r≤ k →
      Subsingleton (P2Coh.H1 (OSheaf π (D + (r: ℤ) • Finsupp.single E 1))):= by
    intro r;induction r with
    | zero=>intro _;simpa using hH1_base
    | succ m ih=>
      intro hmk
      have hm_le: m≤ k:= Nat.le_of_succ_le hmk
      have hprev:= ih hm_le
      have hQ:= hH1_Q (m + 1) hmk
      let Dsucc:= D + ((m + 1: ℕ): ℤ) • Finsupp.single E 1
      have hsub_eq: Dsucc - Finsupp.single E 1= D + (m: ℤ) • Finsupp.single E 1:= by
        dsimp only[Dsucc];push_cast;rw[add_smul, one_smul];abel
      let sesM:= sesOfInj (incDivHom π Dsucc E)
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M0=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M1=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M2=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M01=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M02=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M12=>w.1) h))
        (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dsucc).M012=>w.1) h))
      refine⟨fun q₁ q₂=> ?_⟩
      suffices h0:∀q: P2Coh.H1 (OSheaf π Dsucc), q= 0 by rw[h0 q₁, h0 q₂]
      intro q
      have hker: q∈ LinearMap.ker (P2Coh.H1_map sesM.π):= by
        rw[LinearMap.mem_ker];exact hQ.elim _ 0
      rw[P2Coh.exact_H1B sesM] at hker
      obtain⟨a, rfl⟩:= hker
      have hsub_prev: Subsingleton (P2Coh.H1 (OSheaf π (Dsucc - Finsupp.single E 1))):= by
        rw[hsub_eq];exact hprev
      rw[hsub_prev.elim a 0, map_zero]
  refine⟨hH1_O, fun r hr1 hrk=> ?_⟩
  let Dr:= D + (r: ℤ) • Finsupp.single E 1
  have hsub_eq: Dr - Finsupp.single E 1= D + ((r - 1: ℕ): ℤ) • Finsupp.single E 1:= by
    dsimp only[Dr]
    have h1: (r: ℤ)= ((r - 1: ℕ): ℤ) + 1:= by omega
    rw[h1, add_smul, one_smul];abel
  let sesR:= sesOfInj (incDivHom π Dr E)
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M0=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M1=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M2=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M01=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M02=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M12=>w.1) h))
    (fun _ _ h=>Subtype.ext (congr_arg (fun w: (OSheaf π Dr).M012=>w.1) h))
  have hprev_sub: Subsingleton (P2Coh.H1 (OSheaf π (Dr - Finsupp.single E 1))):= by
    rw[hsub_eq];exact hH1_O (r - 1) (by omega)
  intro z
  have hker: z∈ LinearMap.ker (P2Coh.delta0 sesR):= by
    rw[LinearMap.mem_ker];exact hprev_sub.elim _ 0
  rw[P2Coh.exact_H0D sesR] at hker
  exact hker
end SmoothCurveQSheaf
end
end SerreVanish7000

import ProximityPrize.SubmissionBinaryLower.EDSeven47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E

theorem Trial.native_certificateED47 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) (zeros : ZeroE45 J e f) :
    ∃ (mode : Branch) (jet : E), jet ≠ 0 ∧ H*spatialDegree jet ≤ Price mode Z Y ∧
      (∀ x : F, FifthJet.Local mode (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x jet) ∧ (1 ≤ (e.rootMultiplicity x : ℤ) → 0 ≤ ord x jet)) ∧
    ∃ (d : Trial) (w : E), w ≠ 0 ∧
      2*H*spatialDegree w ≤ d.price42 Z Y
        (H*(spatialDegree f - 4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
      (∀ x : F, Trial.HigherE45 d (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
        (d=.psi → (J.rootMultiplicity x : ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x w)) ∧
    (d=.psi → ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → ord x f=7 →
      rationalDerivative w ≠ 0 → 0 ≤ ord x (rationalDerivative w)) ∧
    ∃ (r : E), r ≠ 0 ∧ 4*H*spatialDegree r ≤ 3*(8*Z+Y) ∧
      (mode ≠ .z → d = .skip → ∀ x : F, Skip41 (J.rootMultiplicity x : ℤ) (ord x f)
        (ord x (f+1)) (ord x r)) := by
  obtain ⟨mode,jet,jetNZ,jetCap,jetLocal⟩ :=
    native_certificate39 J e hJ he ha cop f fn fd H Z Y hh hz hy cap
  have one : spatialDegree (1:E)=0 := by
    have := one_zero (infinity F)
    change -spatialDegree (1:E)=0 at this
    omega
  have trivialCap : 4*H*spatialDegree (1:E) ≤ 3*(8*Z+Y) := by rw [one,mul_zero,hz]; positivity
  obtain ⟨d,N⟩ := native_exists F
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 := hx _ ha
  have un : u ≠ 0 := div_ne_zero (hx J hJ) (hx e he)
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e (hx e he) ha
  obtain ⟨s,gs,vg,vp⟩ := zeros
  have hs : u/f=g s u := gs.symm
  have hG : tri45 s u = 0 := by
    by_contra ht
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero 21 hn) ht) (pow_ne_zero 3
      (show g s u≠0 by rw [←hs];exact div_ne_zero un fn))) vg
  have hP : rawP45 s u = 0 := by
    by_contra ht
    exact (div_ne_zero (mul_ne_zero (pow_ne_zero 15 hn) ht) (mul_ne_zero (pow_ne_zero 9 un)
      (pow_ne_zero 5 (show g s u≠0 by rw [←hs];exact div_ne_zero un fn)))) vp
  have hg : g s u ≠ 0 := by rw [← hs]; exact div_ne_zero un fn
  let P := (8*Z+Y)/(4*H)
  have hp : 2*(e.natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [hz]
    linarith
  have cap' (i : ℕ) : ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [mul_comm]
    exact cap i
  have cost : P*(4*H) ≤ 8*Z+Y :=
    (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mp (le_refl P)
  obtain ⟨q1,q2⟩ := N.global_jet39 (infinity F) rational_square_parity ip s J e
    (hx J hJ) (hx e he) hg P hp deg cap'
  have localcap (x : F) := N.finite_jet39 (finite x) rational_square_parity x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
    f fn f1 hs.symm
  have multi42 (x : F) := N.finite_multiple42 (finite x) rational_square_parity x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
    f fn f1 hs.symm
  have good (x : F) (hm : (finite x).ord (φ J) = 1) :
      (finite x).ord A=0 ∧ (finite x).ord u=1 ∧ (finite x).ord (φ e)=0 := by
    have ep0 : (finite x).ord (φ e)=0 := by rw [ep]; rw [ep] at hm; exact cop x hm
    obtain ⟨ao,us,_⟩ := (N.finite_jet_cap (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2 hm ep0
    exact ⟨ao,us,ep0⟩
  by_cases z : raw s u=0
  · by_cases az : alt s u=0
    · have skipInfo : 2*H*spatialDegree (1:E) ≤ Trial.price42 .skip Z Y (H*(spatialDegree f -
          4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by rw [one,mul_zero]; exact le_refl _
      have skipLocal : ∀ x : F, Trial.HigherE45 .skip (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
          (ord x (1:E)) ∧ (Trial.skip=Trial.psi → (J.rootMultiplicity x : ℤ)=0 →
            0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x (1:E)) := by
        intro x
        rw [← ep x J]
        exact ⟨⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,
          (fun h => by cases h),(fun h => by cases h),fun h => by cases h⟩,fun h => by cases h⟩
      by_cases null : g2 s u=0
      · have null3 : g3 s u=0 := by
          unfold raw at z
          rw [null,zero_mul,add_zero] at z
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
        have dd : determinant s u=0 := by unfold determinant; rw [null,null3,mul_zero,mul_zero,add_zero]
        refine ⟨.z,1,one_ne_zero,by rw [one,mul_zero];exact le_refl _,?_,
          .skip,1,one_ne_zero,skipInfo,skipLocal,(fun h => by cases h),1,one_ne_zero,trivialCap,fun h => False.elim (h rfl)⟩
        intro x
        have h1 : ord x (1:E)=0 := one_zero (finite x)
        refine ⟨⟨h1,?_⟩,fun _ => h1.ge⟩
        intro hm
        have hd : (nativeDerivative F).dx (φ X) = 1 := by
          change rationalDerivative (φ X) = 1
          rw [rationalDerivative_algebraMap,derivative_X,map_one]
        have heq : d.d1 f = rationalDerivative f :=
          N.d1_eq rational_square_parity (nativeDerivative F) hd f
        have pair : d.d1 (u*g s u)/(u*g s u) = rationalDerivative f/f := by
          have hh : u*g s u*f=u^2 := by rw[←hs]; field_simp
          have h := congrArg d.d1 hh
          rw [d.m1,d.sq1, heq] at h
          apply (div_eq_div_iff (mul_ne_zero un hg) fn).mpr
          linear_combination h - CharTwo.two_eq_zero (R:=E)*(u*g s u*rationalDerivative f)
        have hl := d.rules.normalized_log s u
        change d.d1 (u*g s u)/(u*g s u) = _ at hl
        rw [pair] at hl
        have hd' : g s u + u*g1 s u ≠ 0 := by
          intro h
          rw [h,zero_div,mul_zero] at hl
          exact div_ne_zero fd fn hl
        rw [hl]
        have unit := (N.finite_jet_cap (finite x) rational_square_parity x (ep x) s J e
          (hx J hJ) (hx e he) hn hg).2.2.2.2.2.2
        obtain ⟨_,us,ds⟩ := unit (by rw [ep];exact hm) (by rw [ep];exact cop x hm)
        exact zero_local (finite x) s u un du us ds hg dd hd'
      · have tw : t2 s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) null) hg
        refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,skipInfo,skipLocal,(fun h => by cases h),
          t2 s u A,tw,?_,?_⟩
        · have high : -3*P ≤ -spatialDegree (t2 s u A) :=
            (N.global_jet41 (infinity F) rational_square_parity ip s J e
              (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
          linarith only [mul_le_mul_of_nonneg_left high hh.le,cost]
        · intro _ _ x
          rw [←ep x J]
          exact N.finite_jet41 (finite x) rational_square_parity x (ep x)
            s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
            f fn f1 hs.symm az tw
    · have wn : auxV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
        (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
      have nn : g2 s u ≠ 0 := by
        intro null
        have null3 : g3 s u=0 := by
          unfold raw at z
          rw [null,zero_mul,add_zero] at z
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
        apply az
        rw [alt_eq,null,null3]
        ring
      have tw : t2 s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 3 hn) nn) hg
      refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.aux,auxV s u A*t2 s u A,mul_ne_zero wn tw,
        ?_,?_,(fun h => by cases h),1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
      · have high : -6*P ≤ -spatialDegree (auxV s u A) := q2.resolve_left wn
        have hi : -3*P ≤ -spatialDegree (t2 s u A) :=
          (N.global_jet41 (infinity F) rational_square_parity ip s J e
            (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
        change 2*H*spatialDegree (auxV s u A*t2 s u A) ≤ 36*Z+5*Y
        rw [spatialDegree_mul wn tw]
        linarith only [mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
      · intro x
        rw [← ep x J]
        have two := N.finite_two42 (finite x) rational_square_parity x (ep x)
          s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
          f fn f1 hs.symm tw
        refine ⟨⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
          (finite x).mul wn tw,(localcap x).2.1 z wn,?_,two⟩,
          (fun h => by cases h),(fun h => by cases h),?_⟩,fun h => by cases h⟩
        · intro hm _
          exact ((multi42 x hm).2.resolve_left wn)
        · intro _ hm hb hv
          obtain ⟨ao,us,_⟩ := good x hm
          have stronger := (improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).2 wn hv
          have gain : 3≤(finite x).ord (t2 s u A) := ((two.2.2 hm).2.2 hb).2 hv
          change 7≤(finite x).ord (auxV s u A*t2 s u A)
          rw [(finite x).mul wn tw]
          exact add_le_add stronger gain
  · have wn : psiV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
      (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
    have den := pow_ne_zero 6 (hx e he)
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A / (φ e)^6,div_ne_zero wn den,?_,?_,?_,1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
    · have high : -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
          ≤ -spatialDegree (psiV s u A) := q1.resolve_left wn
      have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
      have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
        unfold u
        rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
      rw [uf,us] at high
      change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
        ≤ -spatialDegree (psiV s u A) at high
      have sub : -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ) := by
        change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
        rw [(infinity F).div wn den,(infinity F).pow (hx e he),ip]
        norm_num
      simp only [Trial.price42]
      rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
      · rw [min_eq_left v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
      · rw [min_eq_right v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · intro x
      rw [←ep x J]
      rw [←ep x e]
      change Trial.HigherE45 .psi _ _ _ ((finite x).ord _) ∧ (_ → _ → _ → _ ≤ (finite x).ord _)
      rw [(finite x).div wn den,(finite x).pow (hx e he)]
      norm_num only [Nat.cast_ofNat]
      refine ⟨⟨⟨((localcap x).1 wn).1,?_⟩,?_,?_,fun h => by cases h⟩,
        fun _ => ((localcap x).1 wn).2⟩
      · intro hm _
        exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)
      · intro _ hm
        obtain ⟨ao,us,ev⟩ := good x hm
        rw [ev,mul_zero,sub_zero]
        exact ⟨fun hb => six45 (finite x) s u un us hg hn ao fn hs.symm hb hG hP wn,
          fun hb => three46 (finite x) s u un us hg hn ao fn hs.symm hb hP wn⟩
      · intro _ hm hb
        obtain ⟨ao,us,ev⟩ := good x hm
        rw [ev,mul_zero,sub_zero]
        exact (improved_simple45 (finite x) s u un us hg hn ao fn f1 hs.symm hb).1 wn

    · intro _ x hxJ hf nz
      rw [←ep x J] at hxJ
      obtain ⟨ao,us,ev⟩ := good x hxJ
      have du' : (finite x).lb ((nativeDerivative F).dx u) 0 := by
        change (finite x).lb (rationalDerivative (φ J / φ e)) 0
        rw [rationalDerivative_fraction J e (hx _ he)]
        right
        rw [(finite x).div hn (pow_ne_zero 2 (hx _ he)),(finite x).pow (hx _ he),ev,mul_zero,sub_zero]
        exact ao.ge
      exact (seven47 (finite x) s u (nativeDerivative F) un us hg (hx _ he) ao ev du' fn
        hs.symm hf hG).resolve_left nz

end ProximityPrize.SubmissionBinaryLower.FifthJet

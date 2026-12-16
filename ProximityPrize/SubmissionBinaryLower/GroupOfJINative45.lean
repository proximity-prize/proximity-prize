import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

-- Source unit JetPair41.lean
section UnitOfJetPair41
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E
theorem Trial.native_certificate41 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) :
    ∃ (mode : Branch) (jet : E), jet ≠ 0 ∧ H*spatialDegree jet ≤ Price mode Z Y ∧
      (∀ x : F, FifthJet.Local mode (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x jet) ∧ (1 ≤ (e.rootMultiplicity x : ℤ) → 0 ≤ ord x jet)) ∧
    ∃ (d : Trial) (w : E), w ≠ 0 ∧
      2*H*spatialDegree w ≤ d.price42 Z Y
        (H*(spatialDegree f - 4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
      (∀ x : F, Trial.Higher42 d (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
        (d=.psi → (J.rootMultiplicity x : ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x w)) ∧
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
  obtain ⟨s,hs⟩ := eighth_coordinates (move_coordinate rational_square_parity ns) (u/f)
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
  by_cases z : raw s u=0
  · by_cases az : alt s u=0
    · have skipInfo : 2*H*spatialDegree (1:E) ≤ Trial.price42 .skip Z Y (H*(spatialDegree f -
          4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by rw [one,mul_zero]; exact le_refl _
      have skipLocal : ∀ x : F, Trial.Higher42 .skip (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
          (ord x (1:E)) ∧ (Trial.skip=Trial.psi → (J.rootMultiplicity x : ℤ)=0 →
            0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x (1:E)) := by
        intro x
        rw [← ep x J]
        exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h => by cases h⟩
      by_cases null : g2 s u=0
      · have null3 : g3 s u=0 := by
          unfold raw at z
          rw [null,zero_mul,add_zero] at z
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 4 un))
        have dd : determinant s u=0 := by unfold determinant; rw [null,null3,mul_zero,mul_zero,add_zero]
        refine ⟨.z,1,one_ne_zero,by rw [one,mul_zero];exact le_refl _,?_,
          .skip,1,one_ne_zero,skipInfo,skipLocal,1,one_ne_zero,trivialCap,fun h => False.elim (h rfl)⟩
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
        refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.skip,1,one_ne_zero,skipInfo,skipLocal,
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
        ?_,?_,1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
      · have high : -6*P ≤ -spatialDegree (auxV s u A) := q2.resolve_left wn
        have hi : -3*P ≤ -spatialDegree (t2 s u A) :=
          (N.global_jet41 (infinity F) rational_square_parity ip s J e
            (hx J hJ) (hx e he) hg P hp deg cap').resolve_left tw
        change 2*H*spatialDegree (auxV s u A*t2 s u A) ≤ 36*Z+5*Y
        rw [spatialDegree_mul wn tw]
        linarith only [mul_le_mul_of_nonneg_left high hh.le,mul_le_mul_of_nonneg_left hi hh.le,cost,hy]
      · intro x
        rw [← ep x J]
        refine ⟨⟨(finite x).ord (auxV s u A),(finite x).ord (t2 s u A),
          (finite x).mul wn tw,(localcap x).2.1 z wn,?_,?_⟩,fun h => by cases h⟩
        · intro hm _
          exact ((multi42 x hm).2.resolve_left wn)
        · exact N.finite_two42 (finite x) rational_square_parity x (ep x)
            s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
            f fn f1 hs.symm tw
  · have wn : psiV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
      (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
    have den := pow_ne_zero 6 (hx e he)
    refine ⟨mode,jet,jetNZ,jetCap,jetLocal,.psi,psiV s u A / (φ e)^6,div_ne_zero wn den,?_,?_,1,one_ne_zero,trivialCap,fun _ h => by cases h⟩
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
        <;> ring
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
      change Trial.Higher42 .psi _ _ _ ((finite x).ord _) ∧ (_ → _ → _ → _ ≤ (finite x).ord _)
      rw [(finite x).div wn den,(finite x).pow (hx e he)]
      norm_num only [Nat.cast_ofNat]
      refine ⟨⟨((localcap x).1 wn).1,?_⟩,fun _ => ((localcap x).1 wn).2⟩
      intro hm _
      exact le_sub_iff_add_le.mpr ((multi42 x hm).1.resolve_left wn)

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetPair41

-- Source unit JDet45.lean
section UnitOfJDet45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)

/-- Relative coefficients from the lower four eighth-power coordinates. -/
def lower45 : Coeff F := ⟨s.a,s.b+1,s.c,s.d,0,0,0,0⟩
def y4 : F := g (lower45 s) u / u^4
def y5 : F := g1 (lower45 s) u / u^4
def y6 : F := g2 (lower45 s) u / u^4

theorem lower_ident : g (lower45 s) u = lowPart s u+u := by
  unfold g lower45 c0 c1 c2 c3 lowPart
  simp only [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
    zero_pow (by decide : 8≠0)]
  ring

theorem y4_eq (hu : u ≠ 0) : y4 s u = g4 s u + (g s u+u)/u^4 := by
  unfold y4
  rw [lower_ident,low_eq]
  field_simp
  ring

def tri45 : F :=
    g2 s u*y4 s u*y6 s u + g2 s u*(y5 s u)^2 + (g3 s u)^2*y6 s u + (y4 s u)^3
def jet45 : F := A^21 * tri45 s u / (g s u)^3

omit [CharP F 2] in
theorem reduced45 (hg : g s u ≠ 0) :
    jet45 s u A = A*t2 s u A*(A^7*y4 s u/g s u)*(A^10*y6 s u/g s u)+
      A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u)+
      (A^7*y4 s u/g s u)^3 := by
  unfold jet45 tri45 t2 t3
  field_simp


theorem fourth45 (hu : u ≠ 0) (hg : g s u ≠ 0) :
    A^7*y4 s u/g s u=t4 s u A + A^3*(A/u)^4*(1+u/g s u) := by
  rw [y4_eq s u hu]
  unfold t4
  field_simp


variable (d : Hasse F) (J e : F)

theorem clear45 (hu : u ≠ 0) (he : e*u=J) {t : F} (hc : Coordinate d t) :
    let a := e*d.d1 J+J*d.d1 e
    let B := num2 d J e
    let z := a^7*y4 s u
    a^8*y5 s u=e^2*d.d1 z ∧
    a^10*y6 s u=a*e^4*d.d2 z+e^4*d.d2 a*z+e^3*B*d.d1 z := by
  let a := e*d.d1 J+J*d.d1 e
  have da : d.d1 a = 0 := by
    have eq : a = d.d1 (e*J) := by unfold a; rw [d.m1,mul_comm (d.d1 e)]
    rw [eq,d.second_zero hc]
  have dp : d.d1 (a^7)=0 ∧ d.d2 (a^7)=a^6*d.d2 a := by
    rw [show a^7=a^4*a^2*a by ring]
    simp only [d.m1,d.m2,(d.pow4 a).1,(d.pow4 a).2.1,d.sq1,d.sq2,da,
      zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero]
    constructor <;> first | trivial | ring
  have der : d.d1 (y4 s u)*u^4=d.d1 (g (lower45 s) u) ∧
      d.d2 (y4 s u)*u^4=d.d2 (g (lower45 s) u) := by
    have hx : y4 s u * u^4=g (lower45 s) u := div_mul_cancel₀ _ (pow_ne_zero 4 hu)
    refine ⟨?_,?_⟩
    · rw [← hx,d.m1,(d.pow4 u).1,mul_zero,zero_add]
    · rw [← hx,d.m2,(d.pow4 u).1,(d.pow4 u).2.1,mul_zero,mul_zero,zero_add,zero_add]
  have a1 : a*y5 s u=e^2*d.d1 (y4 s u) := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hu)
    rw [mul_assoc,mul_assoc,y5,div_mul_cancel₀ _ (pow_ne_zero 4 hu),der.1]
    exact (first_chain (lower45 s) u d J e he).1
  have a2 : a^3*y6 s u=a*e^4*d.d2 (y4 s u)+e^3*num2 d J e*d.d1 (y4 s u) := by
    apply mul_right_cancel₀ (pow_ne_zero 4 hu)
    rw [add_mul,mul_assoc _ (y6 s u),mul_assoc _ (d.d2 (y4 s u)),mul_assoc _ (d.d1 (y4 s u)),y6,div_mul_cancel₀ _ (pow_ne_zero 4 hu),der.1,der.2]
    exact (first_chain (lower45 s) u d J e he).2.1
  change a^8*y5 s u=e^2*d.d1 (a^7*y4 s u) ∧
    a^10*y6 s u=a*e^4*d.d2 (a^7*y4 s u)+e^4*d.d2 a*(a^7*y4 s u)+e^3*num2 d J e*d.d1 (a^7*y4 s u)
  rw [d.m1,d.m2,dp.1,dp.2]
  constructor
  · linear_combination a^7*a1
  · linear_combination a^7*a2-CharTwo.two_eq_zero (R:=F)*(e^4*d.d2 a*a^7*y4 s u)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJDet45

-- Source unit JPoly45.lean
section UnitOfJPoly45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)

def Gpoly (x0 x1 x2 x3 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
private theorem gpoly_eq (x0 x1 x2 x3 x6 x7 : F) :
  (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
  (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=Gpoly x0 x1 x2 x3 x6 x7 := by
  unfold Gpoly
  linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)

theorem gpoly_expansion (hu : u ≠ 0) :
  u^12*tri45 s u = Gpoly (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) := by
  rw [← gpoly_eq]
  unfold tri45 y4 y5 y6 lower45 g g1 g2 g3 c0 c1 c2 c3
  simp only [zero_pow (by decide : 8 ≠ 0),mul_zero,add_zero]
  field_simp
  ring

omit [CharP F 2] in
private theorem many (p : Place F) {x0 x1 x2 x3 x6 x7 : F} {n0 n1 n2 n3 n6 n7 q : ℤ}
   (b0 : p.lb x0 n0) (b1 : p.lb x1 n1) (b2 : p.lb x2 n2) (b3 : p.lb x3 n3) (b6 : p.lb x6 n6) (b7 : p.lb x7 n7)
    (fees : q≤ n0+n0+n0 ∧
      q≤ n0+n0+n1 ∧
      q≤ n0+n0+n2 ∧
      q≤ n0+n0+n3 ∧
      q≤ n0+n1+n1 ∧
      q≤ n0+n2+n6 ∧
      q≤ n0+n2+n7 ∧
      q≤ n0+n3+n6 ∧
      q≤ n0+n3+n7 ∧
      q≤ n1+n1+n1 ∧
      q≤ n1+n1+n6 ∧
      q≤ n1+n1+n7 ∧
      q≤ n1+n2+n6 ∧
      q≤ n1+n2+n7 ∧
      q≤ n1+n3+n6 ∧
      q≤ n1+n3+n7 ∧
      q≤ n2+n2+n6 ∧
      q≤ n2+n2+n7 ∧
      q≤ n2+n7+n7 ∧
      q≤ n3+n7+n7) : p.lb (Gpoly x0 x1 x2 x3 x6 x7) q := by
  unfold Gpoly
  obtain ⟨v000,v001,v002,v003,v011,v026,v027,v036,v037,v111,v116,v117,v126,v127,v136,v137,v226,v227,v277,v377⟩ := fees
  exact ((((((((((((((((((((((b0.mul b0).mul b0).weaken v000).add
    (((b0.mul b0).mul b1).weaken v001)).add
    (((b0.mul b0).mul b2).weaken v002)).add
    (((b0.mul b0).mul b3).weaken v003)).add
    (((b0.mul b1).mul b1).weaken v011)).add
    (((b0.mul b2).mul b6).weaken v026)).add
    (((b0.mul b2).mul b7).weaken v027)).add
    (((b0.mul b3).mul b6).weaken v036)).add
    (((b0.mul b3).mul b7).weaken v037)).add
    (((b1.mul b1).mul b1).weaken v111)).add
    (((b1.mul b1).mul b6).weaken v116)).add
    (((b1.mul b1).mul b7).weaken v117)).add
    (((b1.mul b2).mul b6).weaken v126)).add
    (((b1.mul b2).mul b7).weaken v127)).add
    (((b1.mul b3).mul b6).weaken v136)).add
    (((b1.mul b3).mul b7).weaken v137)).add
    (((b2.mul b2).mul b6).weaken v226)).add
    (((b2.mul b2).mul b7).weaken v227)).add
    (((b2.mul b7).mul b7).weaken v277)).add
    (((b3.mul b7).mul b7).weaken v377))

variable (p : Place F)
def Floor45 (n q : ℤ) : Prop :=
  q ≤ (n+(0-n)%8)+(n+(0-n)%8)+(n+(0-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(0-n)%8)+(n+(1-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(0-n)%8)+(n+(2-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(0-n)%8)+(n+(3-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(0-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(1-n)%8)+(n+(1-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(1-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(1-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(3-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(1-n)%8)+(n+(3-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(2-n)%8)+(n+(2-n)%8)+(n+(6-n)%8) ∧
  q ≤ (n+(2-n)%8)+(n+(2-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(2-n)%8)+(n+(7-n)%8)+(n+(7-n)%8) ∧
  q ≤ (n+(3-n)%8)+(n+(7-n)%8)+(n+(7-n)%8)

theorem gpoly_lower (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u ≠ 0)
    (an : A≠0) (ao : p.ord A=0) (nn : jet45 s u A ≠ 0) {n q : ℤ}
    (gp : p.lb (g s u+u) n) (price : Floor45 n q) :
    q-12-3*p.ord (g s u) ≤ p.ord (jet45 s u A) := by
  rw [← shift_g] at gp
  obtain ⟨k0,k1,k2,k3,_,_,k6,k7⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) n gp
  simp only [plusOne,us,mul_one] at k0 k1 k2 k3 k6 k7
  have b0 : p.lb (s.a^8) (n+(0-n)%8) := by
    apply improve p k0
    omega
  have b1 : p.lb (u*(s.b+1)^8) (n+(1-n)%8) := by
    have q0 := improve p (b:=n-1+(1-n)%8) k1 (by omega)
    have pw := p.power_lb hu 1
    rw [us] at pw
    rw [pow_one] at pw
    exact (pw.mul q0).weaken (by omega)
  have b2 : p.lb (u^2*s.c^8) (n+(2-n)%8) := by
    have q0 := improve p (b:=n-2+(2-n)%8) k2 (by omega)
    have pw := p.power_lb hu 2
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  have b3 : p.lb (u^3*s.d^8) (n+(3-n)%8) := by
    have q0 := improve p (b:=n-3+(3-n)%8) k3 (by omega)
    have pw := p.power_lb hu 3
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  have b6 : p.lb (u^6*s.i^8) (n+(6-n)%8) := by
    have q0 := improve p (b:=n-6+(6-n)%8) k6 (by omega)
    have pw := p.power_lb hu 6
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  have b7 : p.lb (u^7*s.j^8) (n+(7-n)%8) := by
    have q0 := improve p (b:=n-7+(7-n)%8) k7 (by omega)
    have pw := p.power_lb hu 7
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  have bound := many p b0 b1 b2 b3 b6 b7 price
  rw [← gpoly_expansion s u hu] at bound
  unfold jet45 at nn ⊢
  have tn : tri45 s u ≠ 0 := by intro z; simp [z] at nn
  have h := bound.resolve_left (mul_ne_zero (pow_ne_zero 12 hu) tn)
  rw [p.mul (pow_ne_zero 12 hu) tn,p.pow hu,us] at h
  rw [p.div (mul_ne_zero (pow_ne_zero 21 an) tn) (pow_ne_zero 3 hg),p.mul (pow_ne_zero 21 an) tn,p.pow an,ao,p.pow hg]
  omega

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJPoly45

-- Source unit JSimple45.lean
section UnitOfJSimple45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)

variable (p : Place F)

def Simple45 (b ν T : ℤ) : Prop :=
  -12+3*min 0 b≤ T ∧
  (b=2 → -9≤ T) ∧ (b=3 → -6≤ T) ∧ (b=4 → -3≤ T) ∧ (b=5 → 0≤ T) ∧
  (b=6 → -4≤ T) ∧ (b=7 → -8≤ T) ∧
  (b=0 → (1≤ν → -5≤ T) ∧ (2≤ν → 2≤ T) ∧ (3≤ν → 9≤ T))

theorem simple45 (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u ≠ 0)
    (an : A≠0) (ao : p.ord A=0) (nn : jet45 s u A ≠ 0) {f : F}
    (fn : f≠0) (fp : f+1≠0) (hf : g s u=u/f) :
    Simple45 (p.ord f) (p.ord (f+1)) (p.ord (jet45 s u A)) := by
  have gp : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n q : ℤ} (lb : n≤1-p.ord f) (lu : n≤1) (price : Floor45 n q) :
      q-12-3*p.ord (g s u) ≤ p.ord (jet45 s u A) :=
    gpoly_lower s u A p hu us hg an ao nn
      (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) price
  have near {n q : ℤ} (b : p.ord f=0) (v : n≤1+p.ord (f+1)) (price : Floor45 n q) :
      q-12-3*p.ord (g s u) ≤ p.ord (jet45 s u A) := by
    refine gpoly_lower s u A p hu us hg an ao nn (Or.inr ?_) price
    rw [show g s u +u=u*(f+1)/f by rw [hf]; field_simp; ring,
      p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun b => ⟨?_,?_,?_⟩⟩
  · let n := min (1-p.ord f) 1
    have pr : Floor45 n (3*n) := by
      unfold Floor45
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    have h := pay (min_le_left _ _) (min_le_right _ _) pr
    unfold n at h
    omega
  · intro hb
    have h := pay (n:=-1) (q:=0) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hb
    have h := pay (n:=-2) (q:=0) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hb
    have h := pay (n:=-3) (q:=0) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hb
    have h := pay (n:=-4) (q:=0) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hb
    have h := pay (n:=-5) (q:=-7) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hb
    have h := pay (n:=-6) (q:=-14) (by omega) (by omega) (by unfold Floor45; decide)
    omega
  · intro hi
    have h := near (n:=2) (q:=10) b (by omega) (by unfold Floor45; decide)
    omega
  · intro hi
    have h := near (n:=3) (q:=17) b (by omega) (by unfold Floor45; decide)
    omega
  · intro hi
    have h := near (n:=4) (q:=24) b (by omega) (by unfold Floor45; decide)
    omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJSimple45

-- Source unit JIChain45.lean
section UnitOfJIChain45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
variable (s y : Coeff F) (u : F) (d : Hasse F)

def q4 (s : Coeff F) (u : F) := y4 (plusOne s) u
def q5 (s : Coeff F) (u : F) := y5 (plusOne s) u
def q6 (s : Coeff F) (u : F) := y6 (plusOne s) u

theorem shift_twice : plusOne (plusOne s) = s := by
  unfold plusOne
  simp only [add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem q4_eq (hu : u ≠ 0) : q4 s u = g4 s u + g s u / u^4 := by
  rw [q4,y4_eq _ _ hu,shift_g,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rfl

theorem q45chain (hu : u ≠ 0) :
    d.d1 (q4 s u)=d.d1 u*q5 s u ∧
    d.d2 (q4 s u)=d.d2 u*q5 s u+d.d1 u^2*q6 s u := by
  let l := lower45 (plusOne s)
  have ht := pow_ne_zero 4 hu
  have eq : q4 s u*u^4=g l u := div_mul_cancel₀ _ ht
  have v := congrArg d.d1 eq
  have w := congrArg d.d2 eq
  rw [d.m1,(d.pow4 u).1,mul_zero,zero_add,(d.chain l u).1] at v
  rw [d.m2,(d.pow4 u).1,(d.pow4 u).2.1,mul_zero,mul_zero,zero_add,zero_add,(d.chain l u).2.1] at w
  constructor
  · apply mul_right_cancel₀ ht
    rw [v,mul_assoc,q5,y5,div_mul_cancel₀ _ ht]
  · apply mul_right_cancel₀ ht
    rw [w,add_mul,mul_assoc _ (q5 s u),mul_assoc _ (q6 s u),q5,q6,y5,y6,div_mul_cancel₀ _ ht,div_mul_cancel₀ _ ht]

theorem lower45chain :
    d.d1 (g1 s u)=0 ∧ d.d2 (g1 s u)=d.d1 u^2*g3 s u ∧
    d.d1 (g2 s u)=d.d1 u*g3 s u ∧ d.d2 (g2 s u)=d.d2 u*g3 s u ∧
    d.d1 (g3 s u)=0 ∧ d.d2 (g3 s u)=0 := by
  have law (a b : F) :
      d.d1 (a^8+u^4*b^8) = 0 ∧ d.d2 (a^8+u^4*b^8) = 0 := by
    simp only [map_add,d.m1,d.m2,(d.pow8 a).1,(d.pow8 a).2.1,(d.pow8 b).1,
      (d.pow8 b).2.1,(d.pow4 u).1,(d.pow4 u).2.1,zero_mul,mul_zero,add_zero,and_self]
  have x : d.d1 (c1 s u)=0 ∧ d.d2 (c1 s u)=0 := law _ _
  have y0 : d.d1 (c2 s u)=0 ∧ d.d2 (c2 s u)=0 := law _ _
  have z : d.d1 (c3 s u)=0 ∧ d.d2 (c3 s u)=0 := law _ _
  simp only [g1,g2,g3,map_add,d.m1,d.m2,x.1,x.2,y0.1,y0.2,z.1,z.2,
    d.sq1,d.sq2,mul_zero,zero_mul,add_zero,zero_add,and_self]

theorem inverse_high45 (du : d.d1 u≠0) (inv : g s u*g y u=1) (hu : u≠0) :
    q5 s u*g y u+q4 s u*g1 y u+g3 s u*g2 y u+g2 s u*g3 y u+g1 s u*q4 y u+g s u*q5 y u=0 ∧
    q6 s u*g y u+q5 s u*g1 y u+q4 s u*g2 y u+g3 s u*g3 y u+g2 s u*q4 y u+g1 s u*q5 y u+g s u*q6 y u=0 := by
  obtain ⟨_,_,_,h⟩ := inv_jets s y u d du inv
  have h4 : q4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*q4 y u=0 := by
    rw [q4_eq _ _ hu,q4_eq _ _ hu]
    linear_combination h+CharTwo.two_eq_zero (R:=F)*(g s u*g y u/u^4)
  have a := congrArg d.d1 h4
  have b := congrArg d.d2 h4
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := lower45chain s u d
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := lower45chain y u d
  simp only [map_zero,map_add,d.m1,d.m2,s1,s2,s3,s4,s5,s6,r1,r2,r3,r4,r5,r6,
    (d.chain s u).1,(d.chain s u).2.1,(d.chain y u).1,(d.chain y u).2.1,
    (q45chain s u d hu).1,(q45chain s u d hu).2,
    (q45chain y u d hu).1,(q45chain y u d hu).2,zero_mul,mul_zero,add_zero,zero_add] at a b
  constructor
  · apply mul_left_cancel₀ du
    linear_combination a
  · apply mul_left_cancel₀ (pow_ne_zero 3 du)
    linear_combination d.d1 u*b-d.d2 u*a-CharTwo.two_eq_zero (R:=F)*(d.d1 u^3*g3 s u*g3 y u)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIChain45

-- Source unit JIAlg45.lean
section UnitOfJIAlg45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def inversePoly45 (P Q R S T U : F) : F :=
  Q*R^2*S+Q^3*U+P^2*S*U+Q*S*U+P^2*T^2+Q*T^2+R^4+R^2*U+Q^2*S^2+S^3

private theorem inverse_low45 (a b c d e f P Q R S T U : F)
    (a1 : a=P) (a2 : b=P^2+Q) (a3 : c=P^3+R)
    (a4 : d=P^4+P^2*Q+Q^2+S)
    (a5 : e+d*P+c*Q+b*R+a*S+T=0)
    (a6 : f+e*P+d*Q+c*R+b*S+a*T+U=0) :
    b*d*f+b*e^2+c^2*f+d^3=inversePoly45 P Q R S T U := by
  subst a b c d
  have a5' : e=P^5+P*Q^2+P^2*R+T := by
    linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P*Q^2+P^2*R+T+P^3*Q+P*S+Q*R)
  subst e
  have a6' : f=P^6+P^4*Q+Q^3+R^2+P^2*S+U := by
    linear_combination a6-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+Q^3+R^2+P^2*S+U+P^2*Q^2+P^3*R+P*T+Q*S)
  subst f
  unfold inversePoly45
  linear_combination CharTwo.two_eq_zero (R:=F)*(2*P^12+4*P^10*Q+6*P^8*Q^2+7*P^6*Q^3+3*P^8*S+5*P^6*Q*S+5*P^4*Q^4+6*P^4*Q^2*S+3*P^2*Q^5+Q^6+4*P^2*Q^3*S+2*Q^4*S+2*P^6*R^2+2*P^4*Q*R^2+P^2*Q^2*R^2+Q^3*R^2+P^2*R^2*S+2*P^4*S^2+2*P^2*Q*S^2+P^6*U+P^4*Q*U+P^2*Q^2*U+2*P^9*R+2*P^7*Q*R+P^7*T+P^5*Q*T+P^5*Q^2*R+2*P^3*Q^3*R+P^3*Q^2*T+P*Q^3*T+P^4*R*T+P^2*Q*R*T+P^3*R^3+P^5*R*S+P^3*R*U+Q^2*S^2)

variable (s y : Coeff F) (u : F) (d : Hasse F)

theorem inverse_norm45 (du : d.d1 u≠0) (inv : g s u*g y u=1)
    (hu : u≠0) (hs : g s u≠0) (hy : g y u≠0) :
    (g2 s u/g s u)*(q4 s u/g s u)*(q6 s u/g s u)+
      (g2 s u/g s u)*(q5 s u/g s u)^2+(g3 s u/g s u)^2*(q6 s u/g s u)+
        (q4 s u/g s u)^3 =
    inversePoly45 (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
      (q5 y u/g y u) (q6 y u/g y u) := by
  obtain ⟨a,b,c,e⟩ := inv_normal s y u d du inv hs hy
  obtain ⟨p,q⟩ := inverse_high45 s y u d du inv hu
  apply inverse_low45 (g1 s u/g s u) _ _ _ _ _ _ _ _ _ _ _ a b c
  · rw [q4_eq _ _ hu,q4_eq _ _ hu]
    rw [add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self hs,div_self hy]
    linear_combination e
  · field_simp
    linear_combination p
  · field_simp
    linear_combination q

theorem inverse45 (du : d.d1 u≠0) (inv : g (plusOne s) u*g y u=1)
    (hu : u≠0) (hs : g s u≠0) (hs' : g (plusOne s) u≠0) (hy : g y u≠0) (A : F) :
    jet45 s u A=(g (plusOne s) u/g s u)^3 *
      (A^21 * inversePoly45 (g1 y u/g y u) (g2 y u/g y u) (g3 y u/g y u) (q4 y u/g y u)
         (q5 y u/g y u) (q6 y u/g y u)) := by
  rw [← inverse_norm45 (plusOne s) y u d du inv hu hs' hy,q4,q5,q6,shift_twice]
  have h2 : g2 (plusOne s) u = g2 s u := rfl
  have h3 : g3 (plusOne s) u = g3 s u := rfl
  rw [h2,h3,jet45,tri45]
  field_simp

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIAlg45

-- Source unit JIReg45.lean
section UnitOfJIReg45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (p : Place F)
omit [CharP F 2] in
theorem inversePoly45_lb {A P Q R S T U : F} {l : ℤ} (hl : 0≤ l)
    (a : p.lb A 0)
    (hP : p.lb (A*P) (-l))
    (hQ : p.lb (A^3*Q) (-l))
    (hR : p.lb (A^4*R) (-l))
    (hS : p.lb (A^7*S) (-l))
    (hT : p.lb (A^8*T) (-l))
    (hU : p.lb (A^10*U) (-l)) :
    p.lb (A^21 * inversePoly45 P Q R S T U) (-4*l) := by
  have eq : A^21 * inversePoly45 P Q R S T U =
      A^3*(A^3*Q)*(A^4*R)^2*(A^7*S)+
      A^2*(A^3*Q)^3*(A^10*U)+
      A^2*(A*P)^2*(A^7*S)*(A^10*U)+
      A*(A^3*Q)*(A^7*S)*(A^10*U)+
      A^3*(A*P)^2*(A^8*T)^2+
      A^2*(A^3*Q)*(A^8*T)^2+
      A^5*(A^4*R)^4+
      A^3*(A^4*R)^2*(A^10*U)+
      A*(A^3*Q)^2*(A^7*S)^2+
      (A^7*S)^3 := by unfold inversePoly45; ring
  rw [eq]
  have t0 := ((((a.power 3 (by decide)).mul hQ).mul (hR.power 2 (by decide))).mul hS).weaken (m:= -4*l) (by omega)
  have t1 := (((a.power 2 (by decide)).mul (hQ.power 3 (by decide))).mul hU).weaken (m:= -4*l) (by omega)
  have t2 := ((((a.power 2 (by decide)).mul (hP.power 2 (by decide))).mul hS).mul hU).weaken (m:= -4*l) (by omega)
  have t3 := (((a.mul hQ).mul hS).mul hU).weaken (m:= -4*l) (by omega)
  have t4 := (((a.power 3 (by decide)).mul (hP.power 2 (by decide))).mul (hT.power 2 (by decide))).weaken (m:= -4*l) (by omega)
  have t5 := (((a.power 2 (by decide)).mul hQ).mul (hT.power 2 (by decide))).weaken (m:= -4*l) (by omega)
  have t6 := ((a.power 5 (by decide)).mul (hR.power 4 (by decide))).weaken (m:= -4*l) (by omega)
  have t7 := (((a.power 3 (by decide)).mul (hR.power 2 (by decide))).mul hU).weaken (m:= -4*l) (by omega)
  have t8 := ((a.mul (hQ.power 2 (by decide))).mul (hS.power 2 (by decide))).weaken (m:= -4*l) (by omega)
  have t9 := (hS.power 3 (by decide)).weaken (m:= -4*l) (by omega)
  exact (((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9)

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F)

theorem tail45_regular {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0) (b : p.lb (num2 d J e) 0) (den : p.lb e 0)
    (z : p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (A^8*y5 s u) 0 ∧ p.lb (A^10*y6 s u) 0 := by
  obtain ⟨r1,r2,_,_⟩ := p.regular_jets d hc ht htv _ z
  have a2 := (p.regular_jets d hc ht htv _ a).2.1
  obtain ⟨x,y⟩ := clear45 s u d J e un hu hc
  dsimp only
  rw [x,y]
  have z1 := ((den.power 2 (by decide)).mul r1).weaken (m:=0) (by decide)
  have z2 := ((a.mul (den.power 4 (by decide))).mul r2).weaken (m:=0) (by decide)
  have z3 := (((den.power 4 (by decide)).mul a2).mul z).weaken (m:=0) (by decide)
  have z4 := (((den.power 3 (by decide)).mul b).mul r1).weaken (m:=0) (by decide)
  exact ⟨z1,(z2.add z3).add z4⟩

omit [CharP F 2] in
theorem undo45 {x y : F} {l : ℤ} (hy : y≠0) (hv : p.ord y=l)
    (h : p.lb (x/y) (-l)) : p.lb x 0 := by
  have yh : p.lb y l := Or.inr hv.ge
  have h0 := h.mul yh
  rw [div_mul_cancel₀ _ hy] at h0
  exact h0.weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIReg45

-- Source unit JIOrd45.lean
section UnitOfJIOrd45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

omit [CharP F 2] in
theorem jet_lowers45 {A : F} (hg : g s u ≠ 0)
    {a b c r x y m : ℤ} (ha : p.lb A a)
    (hb : p.lb (t2 s u A) b) (hc : p.lb (t3 s u A) c)
    (hr : p.lb (A^7*y4 s u/g s u) r)
    (hx : p.lb (A^8*y5 s u/g s u) x)
    (hy : p.lb (A^10*y6 s u/g s u) y)
    (cap : m≤ a+b+r+y ∧ m≤2*a+b+2*x ∧ m≤3*a+2*c+y ∧ m≤3*r) :
    p.lb (jet45 s u A) m := by
  rw [reduced45 s u A hg]
  have z1 := (((ha.mul hb).mul hr).mul hy).weaken (m:=m) (by omega)
  have z2 := (((ha.power 2 (by decide)).mul hb).mul (hx.power 2 (by decide))).weaken (m:=m) (by omega)
  have z3 := (((ha.power 3 (by decide)).mul (hc.power 2 (by decide))).mul hy).weaken (m:=m) (by omega)
  exact ((z1.add z2).add z3).add ((hr.power 3 (by decide)).weaken (by omega))

theorem ordinary45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (du : d.d1 u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (us : p.ord u=0)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0) (b : p.lb (num2 d J e) 0)
    (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) (den : p.lb e 0)
    {k : ℤ} (go : p.ord (g s u)= -k) :
    p.lb (jet45 s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 3*k else -4*k) := by
  let A := e*d.d1 J+J*d.d1 e
  have v4 := p.pow un 4
  have a7 := (a.power 7 (by decide)).weaken (m:=0) (by decide)
  by_cases h : k≤0
  · rw [ite_eq_left h]
    have gv : p.lb (g s u) 0 := Or.inr (by omega)
    have uv : p.lb u 0 := Or.inr us.ge
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv _ gv
    obtain ⟨_,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a b c r den r1 r2 r3 r4
      (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
    have t4v : p.lb (A^7*g4 s u) 0 :=
      undo45 p hg go (l4.weaken (by omega))
    have Z : p.lb (A^7*y4 s u) 0 := by
      rw [y4_eq s u un,mul_add]
      exact t4v.add ((a7.mul ((gv.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
    obtain ⟨Y5,Y6⟩ := tail45_regular p s u d J e hc ht htv hu un a b den Z
    exact jet_lowers45 s u p hg a l2 l3 (Z.div hg) (Y5.div hg) (Y6.div hg) (by omega)
  rw [ite_eq_right h]
  obtain ⟨hs,gs⟩ := p.lt hg un (by omega)
  rw [←shift_g] at hs gs
  obtain ⟨y,iy⟩ := eighth_coordinates (move_coordinate hc.split ns) (g (plusOne s) u)⁻¹
  have yn : g y u≠0 := by rw [←iy]; exact inv_ne_zero hs
  have inv : g (plusOne s) u*g y u=1 := by rw [←iy,mul_inv_cancel₀ hs]
  have yo : p.ord (g y u)=k := by
    have := p.mul hs yn
    rw [inv,one_zero] at this
    omega
  have yh : p.lb (g y u) 0 := Or.inr (by omega)
  obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv _ yh
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers y u d J e p hu yn a b c r den r1 r2 r3 r4
    (j₁:= -k) (j₂:= -k) (j₃:= -k) (j₄:= -k) (by omega)
  have t4v : p.lb (A^7*g4 y u) 0 := undo45 p yn yo l4
  have Z : p.lb (A^7*y4 (plusOne y) u) 0 := by
    change p.lb (A^7*q4 y u) 0
    rw [q4_eq y u un,mul_add]
    exact t4v.add ((a7.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩ := tail45_regular p (plusOne y) u d J e hc ht htv hu un a b den Z
  have ratio : p.lb (g (plusOne s) u/g s u) 0 := Or.inr (by rw [p.div hs hg]; omega)
  rw [inverse45 s y u d du inv un hg hs yn]
  have x : p.lb (A^21 * inversePoly45 (g1 y u/g y u) (g2 y u/g y u)
      (g3 y u/g y u) (q4 y u/g y u) (q5 y u/g y u) (q6 y u/g y u)) (-4*k) := by
    apply inversePoly45_lb p (by omega) a
    · rw [←mul_div_assoc]; exact l1
    · rw [←mul_div_assoc]; exact l2
    · rw [←mul_div_assoc]; exact l3
    · rw [←mul_div_assoc]; exact (Z.div yn).weaken (by omega)
    · rw [←mul_div_assoc]; exact (Y5.div yn).weaken (by omega)
    · rw [←mul_div_assoc]; exact (Y6.div yn).weaken (by omega)
  exact ((ratio.power 3 (by decide)).mul x).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIOrd45

-- Source unit JIMultiple45.lean
section UnitOfJIMultiple45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem tail45 {t : F} (hc : Coordinate d t) (ht : t≠0)
    (htv : p.ord t=1 ∨ p.ord t= -1) (hu : e*u=J) (un : u≠0)
    (hg : g s u≠0) {a b k r x y : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (hb : p.lb (num2 d J e) b)
    (den : p.lb e k)
    (z : p.lb ((e*d.d1 J+J*d.d1 e)^7*y4 s u/g s u) r)
    (cap : x≤2*k+r-p.ord t ∧ y≤ a+4*k+r-2*p.ord t ∧ y≤3*k+b+r-p.ord t) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (A^8*y5 s u/g s u) x ∧ p.lb (A^10*y6 s u/g s u) y := by
  let A := e*d.d1 J+J*d.d1 e
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  have zg := z.mul gv
  rw [div_mul_cancel₀ _ hg] at zg
  obtain ⟨r1,r2,_,_⟩ := p.jet_bounds d hc ht htv _ _ zg
  have a2 := (p.jet_bounds d hc ht htv _ _ ha).2.1
  obtain ⟨xx,yy⟩ := clear45 s u d J e un hu hc
  dsimp only
  rw [xx,yy]
  have z1 := ((den.power 2 (by decide)).mul r1).div hg
  have z2 := ((ha.mul (den.power 4 (by decide))).mul r2).weaken (m:=y+p.ord (g s u)) (by omega)
  have z3 := (((den.power 4 (by decide)).mul a2).mul zg).weaken (m:=y+p.ord (g s u)) (by omega)
  have z4 := (((den.power 3 (by decide)).mul hb).mul r1).weaken (m:=y+p.ord (g s u)) (by omega)
  exact ⟨z1.weaken (by omega),(((z2.add z3).add z4).div hg).weaken (by omega)⟩

theorem multiple45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {f : F} (hf : u/g s u=f) (hp : f+1≠0)
    {m z : ℤ} (hm : 2≤ m) (hz : 0≤ z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jet45 s u A) (3*p.ord (f+1)-3) := by
  let A := e*d.d1 J+J*d.d1 e
  let w := plusOne s
  have ratio : g w u/g s u=f+1 := by rw [shift_g,add_div,div_self hg,hf,add_comm]
  have hw : g w u ≠ 0 := by
    intro hn
    rw [hn,zero_div] at ratio
    exact hp ratio.symm
  have ac : p.lb A (m-1) := Or.inr am
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g w u) (p.ord (g w u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨_,q2,q3,q4⟩ := jet_lowers w u d J e p hu hw ac b c r den a1 a2 a3 a4
    (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
  have hratio : p.lb (g w u/g s u) (p.ord (f+1)) := Or.inr (by rw [ratio])
  have t2s : p.lb (t2 s u A) (p.ord (f+1)-1) := by
    have eq : t2 s u A = t2 w u A*(g w u/g s u) := by
      unfold t2
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q2.mul hratio).weaken (by omega)
  have t3s : p.lb (t3 s u A) (p.ord (f+1)-2) := by
    have eq : t3 s u A = t3 w u A*(g w u/g s u) := by
      unfold t3
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q3.mul hratio).weaken (by omega)
  have z4 : p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1) := by
    rw [fourth45 _ _ _ un hg,hf,add_comm (1:F)]
    have eq : t4 s u A = t4 w u A*(g w u/g s u) := by
      unfold t4
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    have ro := congrArg p.ord ratio
    rw [eq,←ratio]
    exact ((q4.mul hratio).weaken (by omega)).add
      ((((ac.power 3 (by decide)).mul ((ac.div un).power 4 (by decide))).mul hratio).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
    (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
  exact jet_lowers45 s u p hg ac t2s t3s z4 y5 y6 (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIMultiple45

-- Source unit JIGlobal45.lean
section UnitOfJIGlobal45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem pole45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {z : ℤ} (hz : 1≤ z) (eo : p.ord e=z) (uo : p.ord u= -z)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0)
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jet45 s u A) (3*min 0 (p.ord (u/g s u))) := by
  let A := e*d.d1 J+J*d.d1 e
  let l := min 0 (p.ord (u/g s u))
  have hl : l≤0 := min_le_left _ _
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨_,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a b c r den a1 a2 a3 a4
    (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
  have one : p.lb (1:F) l := Or.inr (by rw [one_zero]; exact hl)
  have fv : p.lb (u/g s u) l := Or.inr (min_le_right _ _)
  have z4 : p.lb (A^7*y4 s u/g s u) l := by
    rw [fourth45 _ _ _ un hg]
    exact (q4.weaken hl).add ((((a.power 3 (by decide)).mul
      ((a.div un).power 4 (by decide))).mul (one.add fv)).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inl htv) hu un hg a b den z4
    (x:=l) (y:=l) (by omega)
  exact jet_lowers45 s u p hg a q2 q3 z4 y5 y6 (by omega)

theorem global45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤ P) (_z0 : 0≤ z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jet45 s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨_,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  let A := e*d.d1 J+J*d.d1 e
  let l := min 0 (p.ord (u/g s u)-4*p.ord u)
  have hl : l≤0 := min_le_left _ _
  have one : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have fv : p.lb (u/g s u) (p.ord (u/g s u)) := Or.inr (le_refl _)
  have z4 : p.lb (A^7*y4 s u/g s u) (-7*P+l) := by
    rw [fourth45 _ _ _ un hg]
    have v := (one.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (fv.weaken (by omega))
    exact (q4.weaken (by omega)).add ((((a.power 3 (by decide)).mul
      ((a.div un).power 4 (by decide))).mul v).weaken (by omega))
  obtain ⟨y5,y6⟩ := tail45 s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
    (x:= -8*P+l) (y:= -10*P+l) (by omega)
  exact jet_lowers45 s u p hg a q2 q3 z4 y5 y6 (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJIGlobal45

-- Source unit JIAdapter45.lean
section UnitOfJIAdapter45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
def Trial.Table45 (m z b ν T : ℤ) : Prop :=
  (m=0 → z=0 → (if b≤0 then 3*b else max (-4*b) (-12)) ≤ T) ∧
  (m=0 → 0< z → 3*min 0 b ≤ T) ∧
  (m=1 → Trial.Simple45 b ν T) ∧
  (2≤ m → 3*ν-3 ≤ T)

namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem global_jet45 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P) (deg : e.natDegree ≤ J.natDegree)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (jet45 s u A) (-21*P+3*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  have xn : φ (X : F[X]) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
  have xt : p.ord (φ X) = -1 := by rw [infty,natDegree_X]; norm_num
  have q (i : ℕ) : p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P) := by
    right
    rw [← map_mul,← map_mul,← map_add,infty]
    exact neg_le_neg (cap i)
  dsimp only
  rw [← N.Wronskian J e]
  have uo : p.ord (φ J / φ e) ≤0 := by rw [p.div hJ he,infty,infty]; omega
  apply global45 s (φ J / φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg uo hz (by omega)
  · exact Or.inr (infty e).ge
  · rw [N.map1,N.map1]
    exact q 1
  · rw [N.map2,N.map2]
    exact q 2
  · rw [N.map3,N.map3]
    exact q 3
  · rw [N.map4,N.map4]
    exact q 4


theorem finite_jet45 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    jet45 s u A ≠ 0 → Table45 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (jet45 s u A)) := by
  dsimp only
  intro hn
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    exact ⟨fun h => by omega,fun h => by omega,fun _ =>
      simple45 s (φ J / φ e) _ p (div_ne_zero hJ he) us hg ha av hn fn fp hf,fun h => by omega⟩
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  have mt := p.mul hJ he
  rw [← map_mul] at mt
  have hd := (p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
      (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw [N.map1,hasseDeriv_one] at hd
  have low := hd.resolve_left ha
  have z0 := regular e
  have am : p.ord (φ J)-1 ≤ p.ord (φ ((J*e).derivative)) := by omega
  have fh : φ J / φ e / g s (φ J / φ e)=f := by
    rw [hf]
    exact div_div_cancel₀ (div_ne_zero hJ he)
  rw [←N.Wronskian] at ha am
  have a0 := regular ((J*e).derivative)
  rw [←N.Wronskian] at a0
  rw [←N.Wronskian] at hn ⊢
  let u := φ J / φ e
  let A := φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
  have hc := N.translated_coordinate src x
  have heq : φ e*u=φ J := mul_div_cancel₀ _ he
  have un := div_ne_zero hJ he
  have av : p.lb A 0 := Or.inr a0
  have B := b.weaken (m:=0) (by decide)
  have C' := c.weaken (m:=0) (by decide)
  have D := r.weaken (m:=0) (by decide)
  have uo := p.div hJ he
  have go := p.div un hg
  rw [fh] at go
  refine ⟨?_,?_,fun h => False.elim (hm h),?_⟩
  · intro j0 e0
    have us : p.ord u=0 := by unfold u; omega
    have os : p.ord (g s u)= -p.ord f := by unfold u; omega
    have q := (ordinary45 s u d (φ J) (φ e) p hc xn xt heq un du hg ns us av B C' D den os).resolve_left hn
    by_cases h : p.ord f≤0
    · simpa only [ite_eq_left h] using q
    · rw [ite_eq_right h] at q ⊢
      apply max_le q
      have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
      obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc xn (Or.inl xt) _ _ gv
      obtain ⟨_,q2,q3,q4⟩ := jet_lowers s u d (φ J) (φ e) p heq hg av B C' D den a1 a2 a3 a4
        (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
      have fv : p.lb (u/g s u) 0 := Or.inr (by rw [fh]; omega)
      have one : p.lb (1:E) 0 := Or.inr (one_zero p).ge
      have z4 : p.lb (A^7*y4 s u/g s u) (-4) := by
        rw [fourth45 _ _ _ un hg]
        exact q4.add ((((av.power 3 (by decide)).mul
          ((av.div un).power 4 (by decide))).mul (one.add fv)).weaken (by omega))
      obtain ⟨y5,y6⟩ := tail45 s u d (φ J) (φ e) p hc xn (Or.inl xt) heq un hg av B den z4
        (x:= -5) (y:= -6) (by omega)
      exact (jet_lowers45 s u p hg av q2 q3 z4 y5 y6 (m:= -12) (by decide)).resolve_left hn
  · intro j0 ep
    have q := (pole45 s u d (φ J) (φ e) p hc xn xt heq un hg ep rfl
      (by unfold u; omega) av B C' D).resolve_left hn
    rw [fh] at q
    exact q
  · intro hm2
    exact (multiple45 s u d (φ J) (φ e) p hc xn xt heq un hg fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJIAdapter45

-- Source unit JINative45.lean
section UnitOfJINative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E

def Trial.Zero45 (J e : F[X]) (f : E) : Prop :=
  ∃ s : Coeff E, g s (φ J / φ e) = (φ J / φ e)/f ∧
    jet45 s (φ J / φ e) (φ ((J*e).derivative))=0

def Trial.Extra45 (J e : F[X]) (f : E) (H Z Y δ : ℤ) : Prop :=
  ∃ v : E, v≠0 ∧ 4*H*spatialDegree v ≤ 21*(8*Z+Y)+12*max 0 δ ∧
    ∀ x : F, Table45 (J.rootMultiplicity x : ℤ) (e.rootMultiplicity x : ℤ)
      (ord x f) (ord x (f+1)) (ord x v)

theorem Trial.native_certificate45 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) :
    Zero45 J e f ∨
    Extra45 J e f H Z Y (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by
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
  obtain ⟨s,hs⟩ := eighth_coordinates (move_coordinate rational_square_parity ns) (u/f)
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
  by_cases z : jet45 s u A=0
  · exact Or.inl ⟨s,hs.symm,z⟩
  refine Or.inr ⟨jet45 s u A,z,?_,?_⟩
  · have q1 := N.global_jet45 (infinity F) rational_square_parity ip s J e
      (hx J hJ) (hx e he) hg P hp deg cap'
    have high : -21*P+3*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
        ≤ -spatialDegree (jet45 s u A) := q1.resolve_left z
    have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
    have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
      unfold u
      rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
    rw [uf,us] at high
    change -21*P+3*min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
      ≤ -spatialDegree (jet45 s u A) at high
    rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
    · rw [min_eq_left v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · rw [min_eq_right v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  · intro x
    rw [←ep x J,←ep x e]
    exact N.finite_jet45 (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
      f fn f1 hs.symm z

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJINative45

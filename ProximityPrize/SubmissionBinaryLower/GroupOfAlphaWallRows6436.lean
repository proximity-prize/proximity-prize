import ProximityPrize.SubmissionBinaryLower.JetComplete
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407

-- Source unit JetNative.lean
section UnitOfJetNative
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section

variable {F : Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E

def finite (x : F) : Place E where
  ord := B6407NativePlace.ord x
  mul := fun hx hy => ord_mul x hx hy
  pow := fun hx n => ord_pow x hx n
  div := fun hx hy => ord_div x hx hy
  add := fun hx hy hs => min_le_ord_add x hx hy hs
  lt := fun hx hy h => ord_add_of_lt x hx hy h

def infinity (F : Type*) [Field F] : Place (FractionRing F[X]) where
  ord := fun x => -spatialDegree x
  mul := fun hx hy => by rw [spatialDegree_mul hx hy]; ring
  pow := fun hx n => by rw [spatialDegree_pow hx n]; ring
  div := fun hx hy => by rw [spatialDegree_div hx hy]; ring
  add := fun _ _ hs => by
    have := spatialDegree_add_le hs
    omega
  lt := by
    intro x y hx hy h
    obtain ⟨hn,he⟩ := spatialDegree_add_of_lt hy hx (by omega)
    rw [add_comm]
    exact ⟨hn,congrArg Neg.neg he⟩

variable [CharP F 2] [PerfectRing F 2]

def nativeDerivative (F : Type*) [Field F] [CharP F 2] [PerfectRing F 2] :
    Rules (FractionRing F[X]) where
  dx := rationalDerivative
  add := rationalDerivative_add
  mul := rationalDerivative_mul
  sq := rationalDerivative_square
  div := rationalDerivative_div

theorem native_certificate (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y) :
    ∃ (k : Branch) (w : E), w ≠ 0 ∧ H*spatialDegree w ≤ Price k Z Y ∧
      ∀ x : F, Local k (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x w) := by
  obtain ⟨d,N⟩ := native_exists F
  have hd : (nativeDerivative F).dx (φ X) = 1 := by
    change rationalDerivative (φ X) = 1
    rw [rationalDerivative_algebraMap,derivative_X,map_one]
  have heq : d.d1 f = rationalDerivative f :=
    N.d1_eq rational_square_parity (nativeDerivative F) hd f
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  obtain ⟨k,w,wn,deg,localBounds⟩ := N.certificate rational_square_parity
    (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
    (fun x => by rw [ep,ep]; exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
  refine ⟨k,w,wn,?_,?_⟩
  · change -(H * -spatialDegree w) ≤ _ at deg
    simpa only [mul_neg,neg_neg] using deg
  · intro x
    have L := localBounds x
    rw [ep,heq] at L
    exact L

theorem Local.forget {k : Branch} {m b ν L V : ℤ}
    (h : Local k m b ν L V) : Local k m b 0 L V := by
  cases k <;> simp only [Local] at h ⊢
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun p =>
      ⟨(h.2.2.2.2 p).1,(h.2.2.2.2 p).2.1,(h.2.2.2.2 p).2.2.1,
        fun _ h => by omega,fun _ h => by omega⟩⟩
  · exact h
  · exact h

end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetNative

-- Source unit JetTrial39.lean
section UnitOfJetTrial39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false

inductive Trial where
  | psi
  | aux
  | skip

def Trial.Local (d : Trial) (m b ν T : ℤ) : Prop :=
  match d with
  | .psi => min 0 b - 6 ≤ T ∧ (2 ≤ m → min 0 b - 2 ≤ T) ∧
      (m=0 → (b=0 → 0 ≤ T) ∧ (b= -1 → -2 ≤ T) ∧ (b=1 → -3 ≤ T)) ∧
      (m=1 → (b=3 → -4 ≤ T) ∧ (b=4 → -2 ≤ T) ∧ (b=5 → 0 ≤ T) ∧ (b=6 → -3 ≤ T) ∧
        (b=0 → (1 ≤ ν → -4 ≤ T) ∧ (2 ≤ ν → 0 ≤ T) ∧ (4 ≤ ν → 6 ≤ T)))
  | .aux => -4 ≤ T ∧ (2 ≤ m → -2 ≤ T) ∧
      (m=0 → (b=0 → 0 ≤ T) ∧ (b= -1 → -2 ≤ T) ∧ (b=1 → -2 ≤ T)) ∧
      (m=1 → (b=3 → 2 ≤ T) ∧ (b=4 → 4 ≤ T) ∧ (b=5 → -2 ≤ T) ∧ (b=0 → (1 ≤ ν → 0 ≤ T) ∧ (4 ≤ ν → 12 ≤ T)))
  | .skip => T=0 ∧ (m=1 → b≠6)

def Trial.price2 (d : Trial) (Z Y δ : ℤ) : ℤ :=
  match d with
  | .psi => 28*Z+5*Y+2*max 0 δ
  | .aux => 24*Z+3*Y
  | .skip => 0

theorem Trial.Local.forget {k : Trial} {m b ν T : ℤ}
    (h : Trial.Local k m b ν T) : Trial.Local k m b 0 T := by
  cases k <;> simp only [Trial.Local] at h ⊢
  · exact ⟨h.1,h.2.1,h.2.2.1,fun p => ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
      (h.2.2.2 p).2.2.1,(h.2.2.2 p).2.2.2.1,fun _ => by omega⟩⟩
  · exact ⟨h.1,h.2.1,h.2.2.1,fun p => ⟨(h.2.2.2 p).1,(h.2.2.2 p).2.1,
      (h.2.2.2 p).2.2.1,fun _ => by omega⟩⟩
  · exact h

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetTrial39

-- Source unit JetPole39.lean
section UnitOfJetPole39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
namespace Native
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem certificatePole
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (ip : Place E) (infty : ∀ a : F[X], ip.ord (φ a) = -(a.natDegree:ℤ))
    (fp : F → Place E)
    (place : ∀ (x : F) (a : F[X]), (fp x).ord (φ a) = (a.rootMultiplicity x : ℤ))
    (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0) (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (fp x).ord (φ J)=1 → (fp x).ord (φ e)=0)
    (f : E) (fn : f ≠ 0) (fd : d.d1 f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y) :
    ∃ (k : Branch) (w : E), w ≠ 0 ∧ -(H*ip.ord w) ≤ Price k Z Y ∧
      ∀ x : F, Local k ((fp x).ord (φ J)) ((fp x).ord f) ((fp x).ord (f+1))
        ((fp x).ord (d.d1 f / f)) ((fp x).ord w) ∧ (1 ≤ (fp x).ord (φ e) → 0 ≤ (fp x).ord w) := by
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr ha
  have un : u ≠ 0 := div_ne_zero hJ he
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e he ha
  obtain ⟨s,hs⟩ := quotient_coordinates src ns f
  change f = u*g s u at hs
  subst f
  have hg : g s u ≠ 0 := by intro h; apply fn; rw [h,mul_zero]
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
  obtain ⟨highE,highD⟩ := N.global_jet_cap ip src infty s J e he hg P hp cap'
  have localcap (x : F) := N.finite_jet_cap (fp x) src x (place x) s J e hJ he hn hg
  by_cases ee : detector s u = 0
  · by_cases dd : determinant s u = 0
    · have hperm (p : Place E) : p.ord 1 = 0 := by
        have h := p.mul (one_ne_zero : (1:E) ≠ 0) one_ne_zero
        rw [mul_one] at h
        omega
      refine ⟨.z,1,one_ne_zero,by rw [hperm,mul_zero,neg_zero]; exact le_refl _,?_⟩
      intro x
      refine ⟨?_,fun _ => le_of_eq (hperm _).symm⟩
      refine ⟨hperm _,?_⟩
      intro hm
      obtain ⟨_,us,ds⟩ := (localcap x).2.2.2.2.2.2 hm (cop x hm)
      have hd : g s u + u*g1 s u ≠ 0 := by
        intro h
        have h1 := d.rules.normalized_log s u
        rw [h,zero_div,mul_zero] at h1
        exact div_ne_zero fd fn h1
      have hl := d.rules.normalized_log s u
      change d.d1 (u*g s u)/(u*g s u) = _ at hl
      rw [hl]
      exact zero_local (fp x) s u un du us ds hg dd hd
    · let w := A^4 * determinant s u / (g s u)^2
      have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg)
      refine ⟨.d,w,wn,?_,?_⟩
      · have hd : -(4*P) ≤ ip.ord w := highD.resolve_left wn
        change -(H*ip.ord w) ≤ 8*Z+Y
        linarith only [mul_le_mul_of_nonneg_left hd hh.le,cost]
      intro x
      obtain ⟨_,low,_,pole,reg,_,unit⟩ := localcap x
      refine ⟨?_,fun h => (pole h).2.resolve_left wn⟩
      have ld : -3 ≤ (fp x).ord w := low.resolve_left wn
      obtain ⟨z,hz'⟩ := determinant_eighth_of_detector_zero s u ns ee
      have zn : z ≠ 0 := by intro h; rw [hz',h,zero_pow (by decide : 8 ≠ 0)] at dd; contradiction
      have even : (fp x).ord w % 2 = 0 := by
        unfold w
        rw [(fp x).div (mul_ne_zero (pow_ne_zero 4 hn) dd) (pow_ne_zero 2 hg),
          (fp x).mul (pow_ne_zero 4 hn) dd,(fp x).pow hn,(fp x).pow hg,hz',(fp x).pow zn]
        omega
      refine ⟨by omega,fun hm hb => (reg hm hb).2.resolve_left wn,?_⟩
      intro hm
      obtain ⟨au,us,_⟩ := unit hm (cop x hm)
      obtain ⟨u0,u1,_,u3⟩ := determinant_local (fp x) s u ns un hn us au hg ee dd ld
      exact ⟨u0,u1,u3⟩
  · let w := A^8 * detector s u / (g s u)^2
    have wn : w ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 8 hn) ee) (pow_ne_zero 2 hg)
    refine ⟨.e,w,wn,?_,?_⟩
    · have he' : -(8*P) ≤ ip.ord w := highE.resolve_left wn
      change -(H*ip.ord w) ≤ 16*Z+2*Y
      linarith only [mul_le_mul_of_nonneg_left he' hh.le,cost]
    intro x
    obtain ⟨low,_,mult,pole,reg,reg2,unit⟩ := localcap x
    refine ⟨?_,fun h => (pole h).1.resolve_left wn⟩
    refine ⟨low.resolve_left wn,fun hm => (mult hm).resolve_left wn,
      fun hm hb => (reg hm hb).1.resolve_left wn,fun hm hb hv => (reg2 hm hb hv).resolve_left wn,?_⟩
    intro hm
    obtain ⟨au,us,_⟩ := unit hm (cop x hm)
    obtain ⟨_,u1,u2,u3⟩ := detector_local (fp x) s u un hn us au hg ee
    exact ⟨u1,u2,u3,fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).1,
      fun hb => (near_detector_local (fp x) s u un hn us au hg ee hb).2⟩

end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section

variable {F : Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E

variable [CharP F 2] [PerfectRing F 2]

theorem native_certificate39 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y) :
    ∃ (k : Branch) (w : E), w ≠ 0 ∧ H*spatialDegree w ≤ Price k Z Y ∧
      ∀ x : F, Local k (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x w) ∧ (1 ≤ (e.rootMultiplicity x : ℤ) → 0 ≤ ord x w) := by
  obtain ⟨d,N⟩ := native_exists F
  have hd : (nativeDerivative F).dx (φ X) = 1 := by
    change rationalDerivative (φ X) = 1
    rw [rationalDerivative_algebraMap,derivative_X,map_one]
  have heq : d.d1 f = rationalDerivative f :=
    N.d1_eq rational_square_parity (nativeDerivative F) hd f
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  obtain ⟨k,w,wn,deg,localBounds⟩ := N.certificatePole rational_square_parity
    (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
    (fun x => by rw [ep,ep]; exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
  refine ⟨k,w,wn,?_,?_⟩
  · change -(H * -spatialDegree w) ≤ _ at deg
    simpa only [mul_neg,neg_neg] using deg
  · intro x
    have L := localBounds x
    rw [ep,heq,ep] at L
    exact L


end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetPole39

-- Source unit JetCore39.lean
section UnitOfJetCore39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F)

def raw : F := u^4*(g3 s u)^2 + g2 s u*(lowPart s u+u)
def alt : F := c0 s u*c2 s u+u^4*(c3 s u)^2
def psiV (A : F) : F := A^10*raw s u / (u^4*(g s u)^2)
def auxV (A : F) : F := A^6*alt s u / (u^2*(g s u)^2)

theorem low_eq : lowPart s u + u = (g s u+u) + u^4*g4 s u := by
  rw [g_split]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u)
theorem alt_eq : alt s u = (g s u+u*g1 s u)*(g2 s u+u*g3 s u)+u^2*(g2 s u)^2 := by
  unfold alt g g1 g2 g3
  rw [add_pow_char _ _ 2]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(
    u*(c1 s u*c2 s u+c0 s u*c3 s u)+
    u^2*(2*c1 s u*c3 s u+(c2 s u)^2)+2*u^3*c2 s u*c3 s u+2*u^4*(c3 s u)^2)

private theorem pair_zero {u a b : F} (ns : ∀ z : F, z^2 ≠ u) (h : a^2+u*b^2=0) : a = 0 := by
  by_cases z : b = 0
  · rw [z,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h
    exact (sq_eq_zero_iff).mp h
  exfalso
  apply ns (a/b)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 z)).mpr
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
private theorem four_zero {u a b c d : F} (ns : ∀ z : F, z^2 ≠ u)
    (h : a^4+u*b^4+u^2*c^4+u^3*d^4=0) : a=0 := by
  apply pair_zero (b:=c) ns
  apply pair_zero (b:=b^2+u*d^2) ns
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
  convert h using 1
  ring

private theorem fourth (x y : F) : (x+y)^4=x^4+y^4 := by
  simpa using add_pow_char_pow x y 2 2

theorem alt_reduced (ns : ∀ z : F, z^2≠u) (zero : raw s u=0) :
    alt s u=u^4*(s.e^8*c2 s u+s.d^8*c3 s u) := by
  let L := s.c^2+u*s.i^2
  let R := s.d^2+u*s.j^2
  have l4 : c2 s u=L^4 := by unfold L c2; rw [fourth]; ring
  have r4 : c3 s u=R^4 := by unfold R c3; rw [fourth]; ring
  have A := four_zero (a:=L*s.a^2+u*R*s.d^2+u*R^2)
    (b:=L*(s.b^2+1)+R*s.a^2)
    (c:=L*s.c^2+R*(s.b^2+1)) (d:=L*s.d^2+R*s.c^2) ns
  have h : L*s.a^2+u*R*s.d^2+u*R^2=0 := by
    apply A
    unfold raw g2 g3 lowPart at zero
    rw [l4,r4] at zero
    simp only [fourth,one_pow,mul_pow]
    convert zero using 1
    ring
  have h4 := congrArg (fun x : F => x^4) h
  simp only [fourth,zero_pow (by decide : 4≠0)] at h4
  unfold alt c0
  rw [l4,r4]
  linear_combination h4-CharTwo.two_eq_zero (R:=F)*(u^4*R^4*s.d^8)

end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetCore39

-- Source unit JetSimple39.lean
section UnitOfJetSimple39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)
omit [CharP F 2] in
theorem improve {x : F} {a b : ℤ} (h : p.lb (x^8) a)
    (test : ∀ n : ℤ, a ≤ n → n % 8 = 0 → b ≤ n) : p.lb (x^8) b := by
  by_cases z : x^8 = 0
  · exact Or.inl z
  exact Or.inr (test _ (h.resolve_left z) (p.eighth_divisible x z))
omit [CharP F 2] in
theorem one_zero : p.ord (1:F)=0 := by
  have a := p.mul (one_ne_zero : (1:F)≠0) one_ne_zero
  rw [mul_one] at a
  omega

theorem standard (hu : u≠0) (us : p.ord u=1) (n : ℤ)
    (h : p.lb (g s u) n) :
    p.lb (raw s u) (n-2+min n 1) ∧ p.lb (alt s u) (2*n-2) := by
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) n h
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have C : p.lb (c2 s u) (n-2) := (c.weaken (by omega)).add ((u4.mul i).weaken (by omega))
  have D : p.lb (c3 s u) (n-3) := (d.weaken (by omega)).add ((u4.mul j).weaken (by omega))
  have Z : p.lb (c0 s u) n := a.add ((u4.mul e).weaken (by omega))
  have L : p.lb (lowPart s u+u) (min n 1) := by
    unfold lowPart
    exact ((((a.weaken (by omega)).add ((u1.mul b).weaken (by omega))).add
      ((u2.mul c).weaken (by omega))).add ((u3.mul d).weaken (by omega))).add (u1.weaken (by omega))
  have N : p.lb (g2 s u) (n-2) := C.add ((u1.mul D).weaken (by omega))
  have J := u4.mul (D.power 2 (by decide))
  exact ⟨(J.weaken (by omega)).add (N.mul L),((Z.mul C).weaken (by omega)).add (J.weaken (by omega))⟩

theorem principal (hu : u≠0) (us : p.ord u=1) (n : ℤ)
    (h : p.lb (g s u) n) (n0 : -4 ≤ n) (n1 : n ≤ -2) :
    p.lb (raw s u) (-4) ∧
    (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) (if n= -4 then -8 else 0)) := by
  obtain ⟨a,b,c,d,e,_,i,j⟩ := p.weight_lower s u hu (Or.inl us) n h
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a0 := improve p (b:=0) a (by omega)
  have b0 := improve p (b:=0) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:=0) d (by omega)
  have i0 := improve p (b:= -8) i (by omega)
  have j0 := improve p (b:= -8) j (by omega)
  have C : p.lb (c2 s u) (-4) := (c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) (-4) := (d0.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
  have L : p.lb (lowPart s u+u) 0 :=
    (((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))).add (u1.weaken (by omega))
  have N : p.lb (g2 s u) (-4) := C.add ((u1.mul D).weaken (by omega))
  refine ⟨((u4.mul (D.power 2 (by decide))).weaken (by omega)).add ((N.mul L).weaken (by omega)),?_⟩
  intro z ns
  rw [alt_reduced s u ns z]
  split <;> rename_i eq
  · have e0 := improve p (b:= -8) e (by omega)
    exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)
  · have e0 := improve p (b:=0) e (by omega)
    exact (u4.mul ((e0.mul C).add ((d0.mul D).weaken (by omega)))).weaken (by omega)

theorem sixth (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0) (h : p.ord (g s u)= -5) :
    p.lb (raw s u) (-9) ∧ alt s u≠0 := by
  obtain ⟨a,b,c,d,e,t,i,j⟩ := p.weight_lower s u hu (Or.inl us) (-5) (Or.inr h.ge)
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a0 := improve p (b:=0) a (by omega)
  have b0 := improve p (b:=0) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:= -8) d (by omega)
  have i0 := improve p (b:= -8) i (by omega)
  have j0 := improve p (b:= -8) j (by omega)
  have A : p.lb (c0 s u) (-4) := (a0.weaken (by omega)).add
    ((u4.mul (improve p (b:= -8) e (by omega))).weaken (by omega))
  have B : p.lb (c1 s u) (-4) := (b0.weaken (by omega)).add
    ((u4.mul (improve p (b:= -8) t (by omega))).weaken (by omega))
  have C : p.lb (c2 s u) (-4) := (c0'.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) (-8) := d0.add ((u4.mul j0).weaken (by omega))
  have M : p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 0 :=
    ((a0.add ((u1.mul b0).weaken (by omega))).add ((u2.mul c0').weaken (by omega))).add
      (u1.weaken (by omega))
  have L : p.lb (lowPart s u+u) (-5) := by
    unfold lowPart
    rw [add_right_comm _ (u^3*s.d^8) u]
    exact (M.weaken (by omega)).add ((u3.mul d0).weaken (by omega))
  constructor
  · have id : raw s u = c2 s u*(lowPart s u+u) +
        u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u) + u^8*c3 s u*s.j^8 := by
      unfold raw g3 g2 lowPart c3
      linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
    rw [id]
    exact (((C.mul L).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
      ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
  · have nd : ¬ p.lb (c3 s u) (-7) := by
      intro hi
      have g0 : p.lb (g s u) (-4) :=
        ((A.add ((u1.mul B).weaken (by omega))).add ((u2.mul C).weaken (by omega))).add
          ((u3.mul hi).weaken (by omega))
      have := g0.resolve_left hg
      omega
    unfold Place.lb at nd
    push Not at nd
    have dn := nd.1
    have dc := D.resolve_left dn
    have z := mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
    have zp := p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 dn)
    rw [p.pow hu,p.pow dn] at zp
    rcases A.mul C with lo|lo
    · unfold alt; rw [lo,zero_add]; exact z
    by_cases x : c0 s u*c2 s u=0
    · unfold alt; rw [x,zero_add]; exact z
    exact (p.distinct x z (by omega)).1
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetSimple39

-- Source unit JetNear39.lean
section UnitOfJetNear39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (p : Place F) (s : Coeff F) (u : F)
def plusOne : Coeff F := {s with b:=s.b+1}

theorem shift_g : g (plusOne s) u = g s u +u := by
  unfold g plusOne c0 c1 c2 c3
  simp only [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring

theorem near (hu : u≠0) (us : p.ord u=1) (ν : ℤ)
    (h : p.lb (g s u+u) (1+ν)) (v : 1≤ν) :
    p.lb (raw s u) 2 ∧ (2≤ν → p.lb (raw s u) 6) ∧
    (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) 4) ∧
    (4≤ν → p.lb (raw s u) 12 ∧
      (raw s u=0 → (∀ z : F, z^2≠u) → p.lb (alt s u) 16)) := by
  rw [← shift_g] at h
  obtain ⟨a,b,c,d,e,_,i,j⟩ := p.weight_lower (plusOne s) u hu (Or.inl us) (1+ν) h
  simp only [plusOne] at a b c d e i j
  have u1 : p.lb u 1 := Or.inr us.ge
  have u2 := p.power_lb hu 2
  have u3 := p.power_lb hu 3
  have u4 := p.power_lb hu 4
  have a8 := improve p (b:=8) a (by omega)
  have b8 := improve p (b:=8) b (by omega)
  have c0' := improve p (b:=0) c (by omega)
  have d0 := improve p (b:=0) d (by omega)
  have i0 := improve p (b:=0) i (by omega)
  have j0 := improve p (b:=0) j (by omega)
  have C : p.lb (c2 s u) 0 := c0'.add ((u4.mul i0).weaken (by omega))
  have D : p.lb (c3 s u) 0 := d0.add ((u4.mul j0).weaken (by omega))
  have lp : lowPart s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8 := by
    unfold lowPart
    rw [show (s.b+1)^8 = s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
    ring
  have base : p.lb (s.a^8+u*(s.b+1)^8) 8 := a8.add ((u1.mul b8).weaken (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · unfold raw g2 g3
    rw [lp]
    have L := ((base.weaken (m:=2) (by omega)).add ((u2.mul c0').weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))
    exact ((u4.mul (D.power 2 (by decide))).weaken (by omega)).add
      (((C.add ((u1.mul D).weaken (by omega))).mul L).weaken (by omega))
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have L := ((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
      ((u3.mul d0).weaken (by omega))
    have M : p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8 := by
      rw [add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
        show u*s.b^8+u=u*(s.b+1)^8 by
          rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
          ring]
      exact base.add ((u2.mul c8).weaken (by omega))
    have L3 : p.lb (lowPart s u+u) 3 := by rw [lp]; exact L
    have id : raw s u = c2 s u*(lowPart s u+u) +
        u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u) + u^8*c3 s u*s.j^8 := by
      unfold raw g3 g2 lowPart c3
      linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
    rw [id]
    exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
      ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
  · intro z ns
    have e0 := improve p (b:=0) e (by omega)
    rw [alt_reduced s u ns z]
    exact (u4.mul ((e0.mul C).add (d0.mul D))).weaken (by omega)
  · intro hn
    have c8 := improve p (b:=8) c (by omega)
    have d8 := improve p (b:=8) d (by omega)
    have e8 := improve p (b:=8) e (by omega)
    have C4 : p.lb (c2 s u) 4 := (c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
    have D4 : p.lb (c3 s u) 4 := (d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
    have L := (base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
    refine ⟨?_,?_⟩
    · unfold raw g2 g3
      rw [lp]
      exact ((u4.mul (D4.power 2 (by decide))).weaken (by omega)).add
        (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
    intro z ns
    rw [alt_reduced s u ns z]
    exact (u4.mul ((e8.mul C4).add (d8.mul D4))).weaken (by omega)

theorem simple_all {A f : F} (hu : u≠0) (us : p.ord u=1) (hg : g s u≠0)
    (hn : A≠0) (az : p.ord A=0) (fn : f≠0) (fp : f+1≠0)
    (hf : g s u=u/f) (ns : ∀ z : F, z^2≠u) :
    (psiV s u A≠0 → Trial.Local .psi 1 (p.ord f) (p.ord (f+1)) (p.ord (psiV s u A))) ∧
    (raw s u=0 → auxV s u A≠0 → Trial.Local .aux 1 (p.ord f) (p.ord (f+1)) (p.ord (auxV s u A))) ∧
    (alt s u=0 → p.ord f≠6) := by
  have go : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have p1 (n : ℤ) (a : p.lb (raw s u) n) :
      p.lb (psiV s u A) (n-4-2*(1-p.ord f)) := by
    unfold psiV
    have x := ((p.power_lb hn 10).mul a).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))
    apply x.weaken
    rw [p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
    omega
  have p2 (n : ℤ) (a : p.lb (alt s u) n) :
      p.lb (auxV s u A) (n-2-2*(1-p.ord f)) := by
    unfold auxV
    have x := ((p.power_lb hn 6).mul a).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))
    apply x.weaken
    rw [p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg]
    omega
  have base := standard p s u hu us (1-p.ord f) (Or.inr go.ge)
  have princ (lo : 3≤ p.ord f) (hi : p.ord f≤5) :=
    principal p s u hu us (1-p.ord f) (Or.inr go.ge) (by omega) (by omega)
  have nr (h : p.ord f=0) (e : 1≤ p.ord (f+1)) :=
    near p s u hu us (p.ord (f+1)) (by
      have z : g s u+u = u*(f+1)/f := by rw [hf]; field_simp; ring
      rw [z]
      right
      rw [p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,h]; omega) e
  have s6 (h : p.ord f=6) := sixth p s u hu us hg (by omega)
  refine ⟨?_,?_,fun a b => (s6 b).2 a⟩
  · intro nz
    have v := (p1 _ base.1).resolve_left nz
    have pc (lo : 3≤ p.ord f) (hi : p.ord f≤5) :=
      (p1 _ (princ lo hi).1).resolve_left nz
    refine ⟨by omega,by omega,by omega,fun _ => ⟨?_,?_,?_,?_,?_⟩⟩
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := pc (by omega) (by omega); omega
    · intro h; have := (p1 _ (s6 h).1).resolve_left nz; omega
    · intro h
      refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
      · have := (p1 _ (nr h x).1).resolve_left nz; omega
      · have := (p1 _ ((nr h (by omega)).2.1 x)).resolve_left nz; omega
      · have := (p1 _ ((nr h (by omega)).2.2.2 x).1).resolve_left nz; omega
  · intro zero nz
    have v := (p2 _ base.2).resolve_left nz
    have pc (lo : 3≤ p.ord f) (hi : p.ord f≤5) :=
      (p2 _ ((princ lo hi).2 zero ns)).resolve_left nz
    refine ⟨by omega,by omega,by omega,fun _ => ⟨?_,?_,?_,?_⟩⟩
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h; have := pc (by omega) (by omega); split_ifs at this <;> omega
    · intro h
      constructor
      · intro x
        have := (p2 _ ((nr h x).2.2.1 zero ns)).resolve_left nz
        omega
      · intro x
        have := (p2 _ (((nr h (by omega)).2.2.2 x).2 zero ns)).resolve_left nz
        omega
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetNear39

-- Source unit JetClear39.lean
section UnitOfJetClear39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u A : F)
def t1 : F := A*g1 s u/g s u
def t2 : F := A^3*g2 s u/g s u
def t3 : F := A^4*g3 s u/g s u
def t4 : F := A^7*g4 s u/g s u

theorem cleared (hu : u ≠ 0) (hg : g s u ≠ 0) :
    psiV s u A = A^2*(t3 s u A)^2+t2 s u A*t4 s u A+
      t2 s u A*A^3*(A/u)^4*(1+u/g s u) ∧
    auxV s u A = A*(A/u+t1 s u A)*(A/u*t2 s u A+t3 s u A)+(t2 s u A)^2 := by
  unfold psiV auxV raw t1 t2 t3 t4
  rw [low_eq,alt_eq]
  constructor <;> field_simp <;> ring

variable (d : Hasse F) (J e : F)

theorem first_chain (he : e*u=J) :
    let A := e*d.d1 J+J*d.d1 e
    let B := num2 d J e
    let C := num3 d J e
    let f := g s u
    A*g1 s u=e^2*d.d1 f ∧
    A^3*g2 s u=A*e^4*d.d2 f+e^3*B*d.d1 f ∧
    A^4*g3 s u=A*e^6*d.d3 f+e^4*C*d.d1 f := by
  dsimp only
  obtain ⟨a,b,c,_⟩ := ratio_chain d J e u he
  obtain ⟨x,y,z,_⟩ := d.chain s u
  rw [←a,←b,←c,x,y,z]
  refine ⟨by ring,?_,?_⟩
  · linear_combination -CharTwo.two_eq_zero (R:=F)*(e^6*d.d1 u*d.d2 u*g1 s u)
  · linear_combination -CharTwo.two_eq_zero (R:=F)*(e^8*d.d1 u*d.d3 u*g1 s u)

variable (p : Place F)
theorem jet_lowers (h : e*u=J) (hg : g s u ≠ 0)
    {a b c r t n₁ n₂ n₃ n₄ j₁ j₂ j₃ j₄ : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (hb : p.lb (num2 d J e) b)
    (hc : p.lb (num3 d J e) c) (hr : p.lb (num4 d J e) r) (ht : p.lb e t)
    (h1 : p.lb (d.d1 (g s u)) n₁) (h2 : p.lb (d.d2 (g s u)) n₂)
    (h3 : p.lb (d.d3 (g s u)) n₃) (h4 : p.lb (d.d4 (g s u)) n₄)
    (cap :
      let n := p.ord (g s u)
      j₁+n ≤ 2*t+n₁ ∧ j₂+n ≤ a+4*t+n₂ ∧ j₂+n ≤ 3*t+b+n₁ ∧
      j₃+n ≤ a+6*t+n₃ ∧ j₃+n ≤ 4*t+c+n₁ ∧
      j₄+n ≤ 3*a+8*t+n₄ ∧ j₄+n ≤ 2*a+7*t+b+n₃ ∧ j₄+n ≤ a+6*t+2*b+n₂ ∧
      j₄+n ≤ 5*t+2*a+r+n₁ ∧ j₄+n ≤ 5*t+3*b+n₁ ∧ j₄+n ≤ 5*t+a+b+c+n₁) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (t1 s u A) j₁ ∧ p.lb (t2 s u A) j₂ ∧ p.lb (t3 s u A) j₃ ∧ p.lb (t4 s u A) j₄ := by
  dsimp only [t1,t2,t3,t4] at cap ⊢
  obtain ⟨x,y,z⟩ := first_chain s u d J e h
  rw [x,y,z]
  refine ⟨(((ht.power 2 (by decide)).mul h1).div hg).weaken (by omega),?_,?_,?_⟩
  · have a1 := (ha.mul (ht.power 4 (by decide))).mul h2
    have a2 := ((ht.power 3 (by decide)).mul hb).mul h1
    exact (((a1.weaken (m:=j₂+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
  · have a1 := (ha.mul (ht.power 6 (by decide))).mul h3
    have a2 := ((ht.power 4 (by decide)).mul hc).mul h1
    exact (((a1.weaken (m:=j₃+p.ord (g s u)) (by omega)).add (a2.weaken (by omega))).div hg).weaken (by omega)
  · exact ((p.fourth_lb d s J e u h ha hb hc hr ht h1 h2 h3 h4 (k:=j₄+p.ord (g s u))
      (by omega)).div hg).weaken (by omega)

theorem normalized_lowers (hu : u≠0) (hg : g s u≠0)
    {a l b j₁ j₂ j₃ j₄ v w : ℤ} (ha : p.lb A a) (hl : p.lb (A/u) l) (hf : p.lb (u/g s u) b)
    (h1 : p.lb (t1 s u A) j₁) (h2 : p.lb (t2 s u A) j₂) (h3 : p.lb (t3 s u A) j₃)
    (h4 : p.lb (t4 s u A) j₄)
    (cap :
      v ≤ 2*a+2*j₃ ∧ v ≤ j₂+j₄ ∧ v ≤ j₂+3*a+4*l+min 0 b ∧
      w ≤ a+min l j₁+min (l+j₂) j₃ ∧ w ≤ 2*j₂) :
    p.lb (psiV s u A) v ∧ p.lb (auxV s u A) w := by
  obtain ⟨x,y⟩ := cleared s u A hu hg
  rw [x,y]
  have z : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have f := (z.weaken (m:=min 0 b) (by omega)).add (hf.weaken (by omega))
  have P := (hl.weaken (m:=min l j₁) (by omega)).add (h1.weaken (by omega))
  have Q := ((hl.mul h2).weaken (m:=min (l+j₂) j₃) (by omega)).add (h3.weaken (by omega))
  exact ⟨(((((ha.power 2 (by decide)).mul (h3.power 2 (by decide))).weaken (by omega)).add
    ((h2.mul h4).weaken (by omega))).add
      ((((h2.mul (ha.power 3 (by decide))).mul (hl.power 4 (by decide))).mul f).weaken (by omega))),
    (((ha.mul P).mul Q).weaken (by omega)).add ((h2.power 2 (by decide)).weaken (by omega))⟩

theorem global39 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤ P) (z0 : 0≤ z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (psiV s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u)) ∧ p.lb (auxV s u A) (-6*P) := by
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  exact normalized_lowers s u _ p un hg a (a.div un) (b:=p.ord (u/g s u))
    (Or.inr (le_refl _)) q1 q2 q3 q4 (by omega)
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetClear39

-- Source unit JetInverse39.lean
section UnitOfJetInverse39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s y : Coeff F) (u : F) (d : Hasse F)

theorem inv_jets (du : d.d1 u≠0) (inv : g s u*g y u=1) :
    g1 s u*g y u+g s u*g1 y u=0 ∧
    g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0 ∧
    g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0 ∧
    g4 s u*g y u+g3 s u*g1 y u+g2 s u*g2 y u+g1 s u*g3 y u+g s u*g4 y u=0 := by
  obtain ⟨a,b,c,e⟩ := d.chain s u
  obtain ⟨f,g',h,i⟩ := d.chain y u
  obtain ⟨l,m,n,o⟩ := d.pow8 1
  rw [one_pow,←inv,d.m1,a,f] at l
  rw [one_pow,←inv,d.m2,a,b,f,g'] at m
  rw [one_pow,←inv,d.m3,a,b,c,f,g',h] at n
  rw [one_pow,←inv,d.m4,a,b,c,e,f,g',h,i] at o
  have v1 : g1 s u*g y u+g s u*g1 y u=0 := by
    apply mul_left_cancel₀ du
    linear_combination l
  have v2 : g2 s u*g y u+g1 s u*g1 y u+g s u*g2 y u=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 du)
    linear_combination m-d.d2 u*v1
  have v3 : g3 s u*g y u+g2 s u*g1 y u+g1 s u*g2 y u+g s u*g3 y u=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 du)
    linear_combination n-d.d3 u*v1-CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d2 u*g1 s u*g1 y u)
  refine ⟨v1,v2,v3,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 du)
  linear_combination o-d.d4 u*v1-d.d2 u^2*v2-d.d1 u^2*d.d2 u*v3-
    CharTwo.two_eq_zero (R:=F)*(d.d1 u*d.d3 u*g1 s u*g1 y u)

private theorem inv_terms (a b c d P Q R S : F)
    (l : a+P=0) (m : b+a*P+Q=0) (n : c+b*P+a*Q+R=0)
    (o : d+c*P+b*Q+a*R+S=0) :
    a=P ∧ b=P^2+Q ∧ c=P^3+R ∧ d=P^4+P^2*Q+Q^2+S := by
  have a1 : a=P := by linear_combination l-CharTwo.two_eq_zero (R:=F)*P
  subst a
  have b1 : b=P^2+Q := by linear_combination m-CharTwo.two_eq_zero (R:=F)*(P^2+Q)
  subst b
  have c1 : c=P^3+R := by linear_combination n-CharTwo.two_eq_zero (R:=F)*(P^3+P*Q+R)
  subst c
  exact ⟨rfl,rfl,rfl,by linear_combination o-CharTwo.two_eq_zero (R:=F)*(P^4+P^2*Q+Q^2+S+P*R)⟩

theorem inv_normal (du : d.d1 u≠0) (inv : g s u*g y u=1) (hs : g s u≠0) (hy : g y u≠0) :
    let a := g1 s u/g s u
    let b := g2 s u/g s u
    let c := g3 s u/g s u
    let e := g4 s u/g s u
    let P := g1 y u/g y u
    let Q := g2 y u/g y u
    let R := g3 y u/g y u
    let S := g4 y u/g y u
    a=P ∧ b=P^2+Q ∧ c=P^3+R ∧ e=P^4+P^2*Q+Q^2+S := by
  dsimp only
  obtain ⟨l,m,n,o⟩ := inv_jets s y u d du inv
  apply inv_terms
  · field_simp; linear_combination l
  · field_simp; linear_combination m
  · field_simp; linear_combination n
  · field_simp; linear_combination o

theorem inv_algebra (du : d.d1 u≠0) (inv : g s u*g y u=1) (hs : g s u≠0) (hy : g y u≠0)
    (un : u≠0) (A : F) :
    let P := g1 y u/g y u
    let Q := g2 y u/g y u
    let R := g3 y u/g y u
    let S := g4 y u/g y u
    psiV s u A=A^10*(R^2+Q^3+P^2*S+Q*S+(P^2+Q)*(1+u/g s u)/u^4) ∧
    auxV s u A=A^6*((P^2+Q)/u^2+(P*Q+R)/u+P*R+Q^2) := by
  dsimp only
  have p0 : psiV s u A = A^10*((g3 s u/g s u)^2+(g2 s u/g s u)*(g4 s u/g s u)+
      (g2 s u/g s u)*(1+u/g s u)/u^4) := by
    unfold psiV raw
    rw [low_eq]; field_simp; ring
  have a0 : auxV s u A = A^6*((1/u+g1 s u/g s u)*(g2 s u/g s u/u+g3 s u/g s u)+(g2 s u/g s u)^2) := by
    unfold auxV
    rw [alt_eq]; field_simp
  obtain ⟨l,m,n,o⟩ := inv_normal s y u d du inv hs hy
  rw [p0,a0,l,m,n,o,add_pow_char _ _ 2,add_pow_char _ _ 2]
  constructor
  · linear_combination CharTwo.two_eq_zero (R:=F)*(A^10*((g1 y u/g y u)^6+
      (g1 y u/g y u)^4*(g2 y u/g y u)+(g1 y u/g y u)^2*(g2 y u/g y u)^2))
  · linear_combination CharTwo.two_eq_zero (R:=F)*(A^6*((g1 y u/g y u)^3/u+(g1 y u/g y u)^4))
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetInverse39

-- Source unit JetFinite39.lean
section UnitOfJetFinite39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem inv_finite (du : d.d1 u≠0) (un : u≠0) (us : p.ord u=0)
    (hg : g s u ≠ 0) {A : F} (z : p.lb A 0)
    (y : Coeff F) (inv : g s u*g y u=1)
    (hy : g y u≠0) (l : p.ord (g y u)=1)
    (v : p.lb (u/g s u) 1) (a : p.lb (g1 y u) 0) (b : p.lb (g2 y u) 0)
    (c : p.lb (g3 y u) 0) (r : p.lb (g4 y u) 0) :
    p.lb (psiV s u A) (-3) ∧ p.lb (auxV s u A) (-2) := by
  obtain ⟨i,j⟩ := inv_algebra s y u d du inv hg hy un A
  rw [i,j]
  have P := (a.div hy).weaken (m:= -1) (by omega)
  have Q := (b.div hy).weaken (m:= -1) (by omega)
  have R := (c.div hy).weaken (m:= -1) (by omega)
  have S := (r.div hy).weaken (m:= -1) (by omega)
  have X := (P.power 2 (by decide)).weaken (m:= -2) (by decide)
  have B := X.add (Q.weaken (by decide))
  have Z : p.lb (1:F) 0 := Or.inr (one_zero p).ge
  have K := (B.mul (Z.add (v.weaken (by decide)))).div (pow_ne_zero 4 un)
  have v2 := p.pow un 2
  have v4 := p.pow un 4
  have low := ((((R.power 2 (by decide)).weaken (m:= -3) (by decide)).add
    ((Q.power 3 (by decide)).weaken (by decide))).add
      ((X.mul S).weaken (by decide))).add ((Q.mul S).weaken (by decide))
  have lo2 := (((B.div (pow_ne_zero 2 un)).weaken (m:= -2) (by omega)).add
    ((((P.mul Q).add (R.weaken (by decide))).div un).weaken (by omega))).add
      ((P.mul R).weaken (by decide))
  exact ⟨((z.power 10 (by decide)).mul (low.add (K.weaken (by omega)))).weaken (by decide),
    ((z.power 6 (by decide)).mul (lo2.add ((Q.power 2 (by decide)).weaken (by decide)))).weaken (by decide)⟩

theorem finite39 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (du : d.d1 u≠0) (hg : g s u≠0)
    {f : F} (hf : u/g s u=f) (ns : ∀ z : F, z^2≠u)
    (hn : e*d.d1 J+J*d.d1 e≠0) {m z : ℤ}
    (hm : 0≤ m) (hz : 0≤ z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (a : 0≤ p.ord (e*d.d1 J+J*d.d1 e)) (am : m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0)
    (mm : m≠1) (ν : ℤ) :
    let A := e*d.d1 J+J*d.d1 e
    (psiV s u A≠0 → Trial.Local .psi m (p.ord f) ν (p.ord (psiV s u A)-6*z) ∧
      (m=0 → 0< z → min 0 (p.ord f)≤ p.ord (psiV s u A)-6*z)) ∧
    (auxV s u A≠0 → Trial.Local .aux m (p.ord f) ν (p.ord (auxV s u A))) := by
  let A := e*d.d1 J+J*d.d1 e
  have ac : p.lb A (p.ord A) := Or.inr (le_refl _)
  have a0 : p.lb A 0 := Or.inr a
  change 0 ≤ p.ord A at a
  change m-1 ≤ p.ord A at am
  have den : p.lb e z := Or.inr eo.ge
  have fv : p.lb (u/g s u) (p.ord f) := Or.inr (by rw [hf])
  have go : p.ord (g s u)=m-z-p.ord f := by
    have := p.div un hg
    rw [hf] at this
    omega
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  have base : p.lb (psiV s u A) (min 0 (p.ord f)-6) ∧ p.lb (auxV s u A) (-4) := by
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
      (j₁:= -1) (j₂:= -2) (j₃:= -3) (j₄:= -4) (by omega)
    exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
  have strong (m1 : 1≤ p.ord A) :
      p.lb (psiV s u A) (min 0 (p.ord f)-2) ∧ p.lb (auxV s u A) (-2) := by
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
      (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
    exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
  have zerom (zero : m=0) :
      (p.ord f=0 → p.lb (psiV s u A) 0 ∧ p.lb (auxV s u A) 0) ∧
      (p.ord f= -1 → p.lb (psiV s u A) (-2) ∧ p.lb (auxV s u A) (-2)) ∧
      (p.ord f=1 → p.lb (psiV s u A) (-3) ∧ p.lb (auxV s u A) (-2)) := by
    by_cases hz1 : 1≤ z
    · obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
        (j₁:=1) (j₂:=2) (j₃:=3) (j₄:=4) (by omega)
      have pole (f0 : -1≤ p.ord f) : p.lb (psiV s u A) 0 ∧ p.lb (auxV s u A) 0 :=
        normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
      exact ⟨fun h => pole (by omega),fun h => ⟨(pole (by omega)).1.weaken (by decide),
        (pole (by omega)).2.weaken (by decide)⟩,
        fun h => ⟨(pole (by omega)).1.weaken (by decide),(pole (by omega)).2.weaken (by decide)⟩⟩
    have den0 : p.lb e 0 := den.weaken hz
    have unit : p.ord u=0 := by omega
    have reg (h0 : p.ord f≤0) :
        p.lb (psiV s u A) (2*p.ord f) ∧ p.lb (auxV s u A) (2*p.ord f) := by
      obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv (g s u) (gv.weaken (by omega))
      obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den0 r1 r2 r3 r4
        (j₁:=p.ord f) (j₂:=p.ord f) (j₃:=p.ord f) (j₄:=p.ord f) (by omega)
      exact normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4 (by omega)
    refine ⟨fun h => ⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,
      fun h => ⟨(reg (by omega)).1.weaken (by omega),(reg (by omega)).2.weaken (by omega)⟩,?_⟩
    intro so
    by_cases hp : 1≤ p.ord A
    · exact ⟨(strong hp).1.weaken (by omega),(strong hp).2⟩
    have az : p.ord A=0 := by omega
    obtain ⟨y,iy⟩ := eighth_coordinates (move_coordinate hc.split ns) (g s u)⁻¹
    have yn : g y u≠0 := by rw [←iy]; exact inv_ne_zero hg
    have inv : g s u*g y u=1 := by rw [←iy,mul_inv_cancel₀ hg]
    have yo : p.ord (g y u)=1 := by
      have := p.mul hg yn
      rw [inv,one_zero] at this
      omega
    obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv (g y u) (Or.inr (by omega))
    obtain ⟨l1,l2,l3,l4⟩ := jet_lowers y u d J e p hu yn ac b c r den0 r1 r2 r3 r4
      (j₁:= -1) (j₂:= -1) (j₃:= -1) (j₄:= -1) (by omega)
    have undo (t : F) (k : ℕ) (h : p.lb (A^k*t/g y u) (-1)) : p.lb t 0 := by
      by_cases zero : t=0
      · exact Or.inl zero
      have av := pow_ne_zero k hn
      have h' := h.resolve_left (div_ne_zero (mul_ne_zero av zero) yn)
      rw [p.div (mul_ne_zero av zero) yn,p.mul av zero,p.pow hn,az,yo] at h'
      right; omega
    apply inv_finite s u d p du un unit hg a0 y inv yn yo (fv.weaken so.ge)
    · apply undo _ 1
      rw [pow_one]
      exact l1
    · exact undo _ 3 l2
    · exact undo _ 4 l3
    · exact undo _ 7 l4
  refine ⟨?_,fun q => ⟨base.2.resolve_left q,fun h => (strong (by omega)).2.resolve_left q,
    fun x => ⟨fun y => ((zerom x).1 y).2.resolve_left q, fun y => ((zerom x).2.1 y).2.resolve_left q,
      fun y => ((zerom x).2.2 y).2.resolve_left q⟩, fun h => False.elim (mm h)⟩⟩
  intro q
  by_cases z0 : z=0
  · rw [z0,mul_zero,sub_zero]
    exact ⟨⟨base.1.resolve_left q,fun h => (strong (by omega)).1.resolve_left q,
      fun x => ⟨fun y => ((zerom x).1 y).1.resolve_left q, fun y => ((zerom x).2.1 y).1.resolve_left q,
        fun y => ((zerom x).2.2 y).1.resolve_left q⟩,fun h => False.elim (mm h)⟩,fun _ h => by omega⟩
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg ac b c r den a1 a2 a3 a4
    (j₁:=2*z-1) (j₂:=3*z-1) (j₃:=4*z-1) (j₄:=5*z-1) (by omega)
  have gen := (normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
    (v:=6*z+min 0 (p.ord f)-2) (w:=0) (by omega)).1.resolve_left q
  have pole (h : m=0) := (normalized_lowers s u A p un hg ac (ac.div un) fv l1 l2 l3 l4
    (v:=6*z+min 0 (p.ord f)) (w:=0) (by omega)).1.resolve_left q
  unfold A at gen pole
  exact ⟨⟨by omega,fun _ => by omega,fun x => by have := pole x; omega,
    fun h => False.elim (mm h)⟩,fun x _ => by have := pole x; omega⟩
end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetFinite39

-- Source unit JetAdapter39.lean
section UnitOfJetAdapter39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section
namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem global_jet39 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P) (deg : e.natDegree ≤ J.natDegree)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (psiV s u A) (-10*P+min 0 (p.ord (u/g s u)-4*p.ord u)) ∧ p.lb (auxV s u A) (-6*P) := by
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
  apply global39 s (φ J / φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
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


theorem finite_jet39 (p : Place E)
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
    (psiV s u A≠0 → Trial.Local .psi m (p.ord f) (p.ord (f+1)) (p.ord (psiV s u A)-6*p.ord (φ e)) ∧
      (m=0 → 0< p.ord (φ e) → min 0 (p.ord f)≤ p.ord (psiV s u A)-6*p.ord (φ e))) ∧
    (raw s u=0 → auxV s u A≠0 → Trial.Local .aux m (p.ord f) (p.ord (f+1)) (p.ord (auxV s u A))) ∧
    (alt s u=0 → m=1 → p.ord f≠6) := by
  dsimp only
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    have r := simple_all p s (φ J / φ e) (div_ne_zero hJ he) us hg ha av fn fp hf ns
    rw [hm,cop hm,mul_zero,sub_zero]
    exact ⟨fun hv => ⟨r.1 hv,fun h => by omega⟩,r.2.1,fun v _ => r.2.2 v⟩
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
  have m := finite39 s (φ J / φ e) d (φ J) (φ e) p (N.translated_coordinate src x) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) du hg fh ns ha (regular J) z0 rfl
    (p.div hJ he) a0 am (b.weaken (by decide)) (c.weaken (by decide)) (r.weaken (by decide)) hm (p.ord (f+1))
  rw [N.Wronskian] at m
  exact ⟨m.1,fun _ => m.2,fun _ h => False.elim (hm h)⟩
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJetAdapter39

-- Source unit Jet39.lean
section UnitOfJet39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E
theorem Trial.native_certificate (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) :
    ∃ (d : Trial) (w : E), w ≠ 0 ∧
      2*H*spatialDegree w ≤ d.price2 Z Y
        (H*(spatialDegree f - 4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
      ∀ x : F, Trial.Local d (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
        (d=.psi → (J.rootMultiplicity x : ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x w) := by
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
  by_cases z : raw s u=0
  · by_cases az : alt s u=0
    · refine ⟨.skip,1,one_ne_zero,?_,?_⟩
      · change 2*H*spatialDegree (1:E) ≤ 0
        have h1 : -spatialDegree (1:E)=0 := one_zero (infinity F)
        simp only [show spatialDegree (1:E)=0 by omega,mul_zero,le_refl]
      · intro x
        rw [← ep x J]
        exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h => by cases h⟩
    · have wn : auxV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
        (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
      refine ⟨.aux,auxV s u A,wn,?_,?_⟩
      · have high : -6*P ≤ -spatialDegree (auxV s u A) := q2.resolve_left wn
        change 2*H*spatialDegree (auxV s u A) ≤ 24*Z+3*Y
        linarith only [mul_le_mul_of_nonneg_left high hh.le,cost]
      · intro x
        rw [← ep x J]
        exact ⟨(localcap x).2.1 z wn,fun h => by cases h⟩
  · have wn : psiV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
      (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
    have den := pow_ne_zero 6 (hx e he)
    refine ⟨.psi,psiV s u A / (φ e)^6,div_ne_zero wn den,?_,?_⟩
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
      simp only [Trial.price2]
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
      change Trial.Local .psi _ _ _ ((finite x).ord _) ∧ (_ → _ → _ → _ ≤ (finite x).ord _)
      rw [(finite x).div wn den,(finite x).pow (hx e he)]
      norm_num only [Nat.cast_ofNat]
      exact ⟨((localcap x).1 wn).1,fun _ => ((localcap x).1 wn).2⟩

end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJet39

-- Source unit AlphaInterface39.lean
section UnitOfAlphaInterface39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
structure Weight where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  F : ℤ
  E : ℤ
  L : ℤ
  X : ℤ
  V : ℤ
  T : ℤ
  P : ℤ
  I : ℤ
  N : ℤ
  J : ℤ
  S : ℤ

def Weight.score (t : Weight) (K r w G e c Λ X V z v i b joint S : ℤ) : ℤ :=
  t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*Λ+t.X*X+t.V*V+
    t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint+t.S*S

inductive Window where
  | h16 | h32 | h64 | h128 | h512 | sp

def Window.bound (t : Window) (H : ℤ) : Prop :=
  match t with
  | .h16 => H=16
  | .h32 => H=32
  | .h64 => H=64
  | .h128 => H=128 ∨ H=256
  | .h512 => 512≤ H
  | .sp => H=512

inductive Method where
  | simple | psi0 | psi1 | aux | skip

def Method.uses (m : Method) (k : FifthJet.Trial) : Prop :=
  match m with
  | .simple => True
  | .psi0 => k = .psi
  | .psi1 => k = .psi
  | .aux => k = .aux
  | .skip => k = .skip

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfAlphaInterface39

-- Source unit AlphaTable39.lean
section UnitOfAlphaTable39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
namespace Point39

def table (t : Window) (d : FifthJet.Branch) (m : Method) : Weight :=
  match t,d,m with
  | .h16,.e,.simple => ⟨120,129,73,72,48,14,10,8,2,0,291,652,331,0,0⟩
  | .h16,.d,.simple => ⟨120,127,76,66,50,14,9,10,0,0,291,652,331,0,0⟩
  | .h32,.e,.simple => ⟨8790,8006,4960,4482,3413,717,424,738,143,0,19920,44136,22073,0,0⟩
  | .h32,.d,.simple => ⟨3018,1924,1363,1416,767,171,134,267,40,188,5858,12979,6494,0,0⟩
  | .h32,.e,.psi0 => ⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
  | .h32,.e,.psi1 => ⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
  | .h32,.e,.aux => ⟨7215,5148,2590,4419,2590,1067,306,534,0,729,14647,32468,16227,0,107⟩
  | .h32,.d,.psi0 => ⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
  | .h32,.d,.psi1 => ⟨11401,13313,7217,6776,6900,693,569,0,0,0,29294,64926,32455,0,752⟩
  | .h32,.d,.aux => ⟨7215,5148,2590,4419,2590,1067,306,534,0,729,14647,32468,16227,0,107⟩
  | .h64,.e,.psi0 => ⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
  | .h64,.e,.aux => ⟨72132,51377,24956,45128,26013,10556,3447,5189,0,7293,146471,324566,162279,0,1052⟩
  | .h64,.e,.skip => ⟨753,729,557,279,276,100,0,93,0,4,1747,3932,1971,0,0⟩
  | .h64,.e,.psi1 => ⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
  | .h64,.d,.psi0 => ⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
  | .h64,.d,.aux => ⟨72132,51377,24956,45128,26013,10556,3447,5189,0,7293,146471,324566,162279,0,1052⟩
  | .h64,.d,.skip => ⟨753,729,557,279,276,100,0,93,0,4,1747,3932,1971,0,0⟩
  | .h64,.d,.psi1 => ⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩
  | .h128,.e,.psi0 => ⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
  | .h128,.e,.psi1 => ⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
  | .h128,.e,.aux => ⟨13540,11162,4645,9351,6057,3033,725,782,0,1644,29294,64914,32455,0,274⟩
  | .h128,.e,.skip => ⟨19593,19680,14752,7391,7391,2531,29,2425,0,0,46303,104289,52153,0,0⟩
  | .h128,.d,.psi0 => ⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
  | .h128,.d,.psi1 => ⟨114205,132799,68403,71490,68115,4282,7225,0,0,0,292942,649120,324558,0,7099⟩
  | .h128,.d,.aux => ⟨13540,11162,4645,9351,6057,3033,725,782,0,1644,29294,64914,32455,0,274⟩
  | .h128,.d,.skip => ⟨19593,19680,14752,7391,7391,2531,29,2425,0,0,46303,104289,52153,0,0⟩
  | .h512,.e,.psi0 => ⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
  | .h512,.e,.psi1 => ⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
  | .h512,.e,.aux => ⟨108999,138009,36738,102699,247000,64413,6353,0,0,30918,292942,649124,324558,0,5153⟩
  | .h512,.e,.skip => ⟨746,736,555,276,1461,92,0,92,0,1,1747,3932,1971,0,0⟩
  | .h512,.d,.psi0 => ⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
  | .h512,.d,.psi1 => ⟨57518,65996,34317,35320,123500,1819,3466,0,0,0,146471,324572,162279,0,3578⟩
  | .h512,.d,.aux => ⟨108999,138009,36738,102699,247000,64413,6353,0,0,30918,292942,649124,324558,0,5153⟩
  | .h512,.d,.skip => ⟨746,736,555,276,1461,92,0,92,0,1,1747,3932,1971,0,0⟩
  | .sp,.e,.psi0 => ⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
  | .sp,.e,.psi1 => ⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
  | .sp,.e,.aux => ⟨109691,137315,36611,103378,247000,64537,6485,0,0,652015,292942,649122,324558,347357,5163⟩
  | .sp,.e,.skip => ⟨868,861,653,321,1729,114,0,107,0,0,2038,4588,2299,3458,0⟩
  | .sp,.d,.psi0 => ⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
  | .sp,.d,.psi1 => ⟨57623,65895,34357,35548,123500,2127,3555,0,0,378102,146471,324576,162279,192501,3557⟩
  | .sp,.d,.aux => ⟨109691,137315,36611,103378,247000,64537,6485,0,0,652015,292942,649122,324558,347357,5163⟩
  | .sp,.d,.skip => ⟨868,861,653,321,1729,114,0,107,0,0,2038,4588,2299,3458,0⟩
  | _,_,_ => ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

end Point39

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaTable39

-- Source unit AlphaWallRows6436.lean
section UnitOfAlphaWallRows6436
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Point39.Window.row (t : Point39.Window) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t with
  | .h16 =>
      (580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤
       240*degK+516*degU+292*degR+2608*nLow+0*256) ∨
      (568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤
       240*degK+508*degU+304*degR+2608*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h32 =>
      (55972*524288+41168*zDen+19387*degY+117176*nThree+129820*nOne ≤
       22802*degK+53252*degU+28868*degR+259704*nLow+0*256) ∨
      (55972*524288+17104*zDen+19387*degY+117176*nThree+129820*nOne ≤
       28818*degK+41220*degU+16836*degR+259704*nLow+0*256) ∨
      (28036*524288+13156*zDen+7689*degY+58588*nThree+64908*nOne ≤
       14430*degK+20592*degU+10360*degR+129872*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h64 =>
      (279916*524288+211148*zDen+97270*degY+585884*nThree+649116*nOne ≤
       115138*degK+263776*degU+138380*degR+1298280*nLow+0*256) ∨
      (279916*524288+93804*zDen+97270*degY+585884*nThree+649116*nOne ≤
       144474*degK+205104*degU+79708*degR+1298280*nLow+0*256) ∨
      (280336*524288+133764*zDen+77787*degY+585884*nThree+649116*nOne ≤
       144264*degK+205508*degU+99824*degR+1298264*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h128 =>
      (559572*524288+428860*zDen+197188*degY+1171768*nThree+1298232*nOne ≤
       228410*degK+531196*degU+273612*degR+2596480*nLow+0*256) ∨
      (559572*524288+201692*zDen+197188*degY+1171768*nThree+1298232*nOne ≤
       285202*degK+417612*degU+160028*degR+2596480*nLow+0*256) ∨
      (55984*524288+22252*zDen+17673*degY+117176*nThree+129820*nOne ≤
       27080*degK+44648*degU+18580*degR+259656*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h512 =>
      (278548*524288+214024*zDen+456401*degY+585884*nThree+649116*nOne ≤
       115036*degK+263984*degU+137268*degR+1298288*nLow+0*256) ∨
      (278548*524288+99528*zDen+456401*degY+585884*nThree+649116*nOne ≤
       143660*degK+206736*degU+80020*degR+1298288*nLow+0*256) ∨
      (557748*524288+11528*zDen+872057*degY+1171768*nThree+1298232*nOne ≤
       217998*degK+552036*degU+146952*degR+2596496*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+0*256)
  | .sp =>
      (279620*524288-1298208*zDen+456303*degY+585884*nThree+649116*nOne ≤
       115246*degK+263580*degU+137428*degR+1298304*nLow+770004*256) ∨
      (279620*524288-1412032*zDen+456303*degY+585884*nThree+649116*nOne ≤
       143702*degK+206668*degU+80516*degR+1298304*nLow+770004*256) ∨
      (559956*524288-2471468*zDen+871833*degY+1171768*nThree+1298232*nOne ≤
       219382*degK+549260*degU+146444*degR+2596488*nLow+1389428*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)

def Point39.Window.row40 (t : Point39.Window) (count : ℕ)
    (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  t.row degR zDen degK degU degY nLow nOne nThree


inductive Outcome43 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | low0 (b0 : 4*zDen+32 ≤ degY)
      (row : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | low1 (b0 : 4*zDen+32 ≤ degY)
      (row : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+64 ≤ degY)
      (row : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4316ZOpenm0 (b0 : 4*zDen+32 ≤ degY)
      (row : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432PsiMidm0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44265159168+64248*zDen+29145*degY+177096*nThree+194136*nOne ≤ 34632*degK+79044*degU+41280*degR+388380*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432PsiMidm1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44265159168+32280*zDen+29145*degY+177096*nThree+194136*nOne ≤ 42624*degK+63060*degU+25296*degR+388380*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432AuxMidm0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 44368573440+33384*zDen+26193*degY+177096*nThree+194136*nOne ≤ 41232*degK+66012*degU+26712*degR+388548*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432PsiBigm0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28422773888+41832*zDen+91715*degY+118064*nThree+129428*nOne ≤ 22672*degK+53508*degU+27460*degR+258904*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432PsiBigm1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28422773888+19976*zDen+91715*degY+118064*nThree+129428*nOne ≤ 28136*degK+42580*degU+16532*degR+258904*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4432AuxBigm0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 14170494592+14584*zDen+47234*degY+59032*nThree+64712*nOne ≤ 13928*degK+21572*degU+10576*degR+129452*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464PsiMidm0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 7808)
      (row : 44188893696+62544*zDen+28982*degY+177096*nThree+194136*nOne ≤ 34536*degK+79164*degU+42288*degR+388308*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464PsiMidm1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 7808)
      (row : 44188893696+27312*zDen+28982*degY+177096*nThree+194136*nOne ≤ 43344*degK+61548*degU+24672*degR+388308*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464AuxMidm0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 7808)
      (row : 44190860544+41772*zDen+23012*degY+177096*nThree+194136*nOne ≤ 43320*degK+61644*degU+31056*degR+388356*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464PsiBigm0 (b0 : 4*zDen+128 ≤ degY) (b1 : 7808 ≤ degY)
      (row : 144406550784+212624*zDen+457411*degY+590328*nThree+647140*nOne ≤ 114794*degK+264448*degU+134728*degR+1294312*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464PsiBigm1 (b0 : 4*zDen+128 ≤ degY) (b1 : 7808 ≤ degY)
      (row : 144406550784+100048*zDen+457411*degY+590328*nThree+647140*nOne ≤ 142938*degK+208160*degU+78440*degR+1294312*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P4464AuxBigm0 (b0 : 4*zDen+128 ≤ degY) (b1 : 7808 ≤ degY)
      (row : 28856987392+28136*zDen+94064*degY+118064*nThree+129428*nOne ≤ 28424*degK+41956*degU+20128*degR+258856*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128PsiMidm0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4096)
      (row : 20605493561600+29977200*zDen+13698220*degY+82646000*nThree+90599600*nOne ≤ 16108000*degK+36944400*degU+19093200*degR+181199200*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128PsiMidm1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4096)
      (row : 20605493561600+14054000*zDen+13698220*degY+82646000*nThree+90599600*nOne ≤ 20088800*degK+28982800*degU+11131600*degR+181199200*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128AuxMidm0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4096)
      (row : 14723647629600+7121200*zDen+10294852*degY+59032800*nThree+64714000*nOne ≤ 12621600*degK+24165200*degU+8452800*degR+129436000*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128PsiBigm0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4352 ≤ degY)
      (row : 145682551296+213372*zDen+456527*degY+590328*nThree+647140*nOne ≤ 115496*degK+263044*degU+134844*degR+1294312*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128PsiBigm1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4352 ≤ degY)
      (row : 145682551296+98940*zDen+456527*degY+590328*nThree+647140*nOne ≤ 144104*degK+205828*degU+77628*degR+1294312*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44128AuxBigm0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4352 ≤ degY)
      (row : 58198806016+57200*zDen+188180*degY+236132*nThree+258856*nOne ≤ 57116*degK+83372*degU+40312*degR+517712*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiOnem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 58796810304+85172*zDen+182145*degY+236132*nThree+258856*nOne ≤ 46192*degK+105220*degU+54612*degR+517712*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiOnem1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 58796810304+38708*zDen+182145*degY+236132*nThree+258856*nOne ≤ 57808*degK+81988*degU+31380*degR+517712*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxOnem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 205946047516+7200*zDen+609751*degY+826460*nThree+905996*nOne ≤ 152352*degK+386972*degU+102724*degR+1812064*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiTwom0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 58746619904+85172*zDen+182145*degY+236132*nThree+258856*nOne ≤ 46192*degK+105220*degU+54612*degR+517712*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiTwom1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 58746619904+38708*zDen+182145*degY+236132*nThree+258856*nOne ≤ 57808*degK+81988*degU+31380*degR+517712*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxTwom0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 205822115328+7200*zDen+609751*degY+826460*nThree+905996*nOne ≤ 152352*degK+386972*degU+102724*degR+1812064*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiThreem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 146629278976+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiThreem1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 146629278976+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxThreem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 29351207296+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiFourm0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 146483355776+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiFourm1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 146483355776+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxFourm0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29323938496+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiFivem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 146220694016+214724*zDen+456483*degY+590328*nThree+647140*nOne ≤ 114064*degK+265892*degU+136680*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiFivem1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 146220694016+101668*zDen+456483*degY+590328*nThree+647140*nOne ≤ 142328*degK+209364*degU+80152*degR+1294296*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxFivem0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29274854656+15836*zDen+90680*degY+118064*nThree+129428*nOne ≤ 25474*degK+47856*degU+17224*degR+258856*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiBigm0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58486872064+86012*zDen+182749*degY+236132*nThree+258856*nOne ≤ 45560*degK+106492*degU+54304*degR+517720*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256PsiBigm1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58486872064+40860*zDen+182749*degY+236132*nThree+258856*nOne ≤ 56848*degK+83916*degU+31728*degR+517720*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44256AuxBigm0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 58509908992+32624*zDen+181688*degY+236132*nThree+258856*nOne ≤ 50888*degK+95916*degU+34612*degR+517800*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiOnem0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 293641664804+429628*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 228968*degK+530124*degU+272156*degR+2588616*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiOnem1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 293641664804+202972*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 285632*degK+416796*degU+158828*degR+2588616*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512AuxOnem0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 881110833260+35624*zDen+2614849*degY+3541980*nThree+3882840*nOne ≤ 655128*degK+1653796*degU+432384*degR+7765728*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiTwom0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 293137777664+429628*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 228968*degK+530124*degU+272156*degR+2588616*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiTwom1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 293137777664+202972*zDen+912896*degY+1180660*nThree+1294280*nOne ≤ 285632*degK+416796*degU+158828*degR+2588616*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512AuxTwom0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 880058024960+35624*zDen+2614849*degY+3541980*nThree+3882840*nOne ≤ 655128*degK+1653796*degU+432384*degR+7765728*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiBigm0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 146124224512+214268*zDen+456371*degY+590328*nThree+647140*nOne ≤ 114432*degK+265196*degU+135972*degR+1294336*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512PsiBigm1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 146124224512+99484*zDen+456371*degY+590328*nThree+647140*nOne ≤ 143128*degK+207804*degU+78580*degR+1294336*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P44512AuxBigm0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 204606013440+124112*zDen+638498*degY+826460*nThree+905996*nOne ≤ 181360*degK+328924*degU+124152*degR+1812032*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P441024PsiOnem0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 205118956428+299824*zDen+638637*degY+826460*nThree+905996*nOne ≤ 160440*degK+370820*degU+190880*degR+1812088*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P441024PsiOnem1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 205118956428+139184*zDen+638637*degY+826460*nThree+905996*nOne ≤ 200600*degK+290500*degU+110560*degR+1812088*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree
  | P441024AuxOnem0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 293412639772+10432*zDen+871434*degY+1180660*nThree+1294280*nOne ≤ 217872*degK+552348*degU+144664*degR+2588648*nLow) : Outcome43 degR zDen degK degU degY nLow nOne nThree

def WallRows6436 (_count : ℕ) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  Outcome43 degR zDen degK degU degY nLow nOne nThree

def WallRows_x36 (count : ℕ) (x : ℕ → ℚ) : Prop :=
  WallRows6436 count (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallRows6436
